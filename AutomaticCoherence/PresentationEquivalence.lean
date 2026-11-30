module

public import Mathlib
public import AutomaticCoherence.FaceFaithfulness
public import AutomaticCoherence.DegeneracyFaithfulness
public import AutomaticCoherence.PresentationFullness

@[expose] public section

open CategoryTheory Limits
namespace SimplexCategoryGenRel

private theorem objects_eq_of_equal_dimensions {x y : SimplexCategoryGenRel} (h : x.len = y.len) :
    x=y := congrArg mk h

/-- Epi-mono factorizations with a common middle ordinal have literally equal
factors when their composites agree: ordinary simplex ordinals have no
nonidentity automorphisms. -/
private theorem same_mid_factors {x z y : SimplexCategory}
    (e e' : x ⟶ z) (m m' : z ⟶ y)
    [Epi e] [Epi e'] [Mono m] [Mono m'] (h : e≫m=e'≫m') :
    e=e' ∧ m=m' := by
  letI : StrongEpi e := strongEpi_of_epi e
  letI : StrongEpi e' := strongEpi_of_epi e'
  let φ := e ≫ m
  let i := image.isoStrongEpiMono e m (f:=φ) rfl
  let j := image.isoStrongEpiMono e' m' (f:=φ) h.symm
  have hij : i.hom ≫ j.inv = 𝟙 z := SimplexCategory.eq_id_of_isIso (i.trans j.symm).hom
  have hh : i.hom = j.hom := (cancel_mono j.inv).mp (hij.trans j.hom_inv_id.symm)
  have hm : m=m' := by
    calc
      m = i.hom ≫ image.ι φ := (image.isoStrongEpiMono_hom_comp_ι e m (f:=φ) rfl).symm
      _ = j.hom ≫ image.ι φ := by rw [hh]
      _ = m' := image.isoStrongEpiMono_hom_comp_ι e' m' (f:=φ) h.symm
  subst m'
  exact ⟨(cancel_mono m).mp h,rfl⟩

/-- The canonical comparison is faithful: after normalization to epi-mono
presentations, the ordinary image fixes the middle ordinal, and that
ordinal determines the two factors followed by the two pure word checks. -/
theorem ordinary_map_injective {x y : SimplexCategoryGenRel} (f g : x ⟶ y)
    (h : toSimplexCategory.map f = toSimplexCategory.map g) : f=g := by
  obtain ⟨z,e,m,hE,hM,rfl⟩ := exists_P_σ_P_δ_factorization f
  obtain ⟨w,e',m',hE',hM',rfl⟩ := exists_P_σ_P_δ_factorization g
  let F := toSimplexCategory
  letI : IsSplitEpi (F.map e) := isSplitEpi_toSimplexCategory_map_of_P_σ hE
  letI : IsSplitEpi (F.map e') := isSplitEpi_toSimplexCategory_map_of_P_σ hE'
  letI : IsSplitMono (F.map m) := isSplitMono_toSimplexCategory_map_of_P_δ hM
  letI : IsSplitMono (F.map m') := isSplitMono_toSimplexCategory_map_of_P_δ hM'
  change F.map (e ≫ m) = F.map (e' ≫ m') at h
  rw [Functor.map_comp,Functor.map_comp] at h
  have hz : image (F.map e ≫ F.map m) = F.obj z :=
    SimplexCategory.image_eq (e:=F.map e) (i:=F.map m) rfl
  have hw : image (F.map e ≫ F.map m) = F.obj w :=
    SimplexCategory.image_eq (e:=F.map e') (i:=F.map m') h.symm
  have hl : z.len = w.len := congrArg SimplexCategory.len (hz.symm.trans hw)
  have hzw := objects_eq_of_equal_dimensions hl
  subst w
  obtain ⟨he,hm⟩ := same_mid_factors (F.map e) (F.map e') (F.map m) (F.map m') h
  have ee := degeneracy_words_faithful z.len e e' hE hE' he
  have mm := face_words_faithful y.len m m' hM hM' hm
  rw [ee,mm]

/-- The presented simplex category is equivalent by the exact canonical
generator interpretation, not by an unrelated equivalence. -/
theorem canonical_isEquivalence : toSimplexCategory.IsEquivalence where
  full := ⟨fun {x y} h => ordinary_map_surjective x y h⟩
  faithful := ⟨fun {_ _} {_ _} h => ordinary_map_injective _ _ h⟩
  essSurj := ⟨fun θ => ⟨mk θ.len, ⟨eqToIso (SimplexCategory.ext _ _ rfl)⟩⟩⟩

end SimplexCategoryGenRel
