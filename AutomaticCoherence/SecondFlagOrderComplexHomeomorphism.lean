module

public import Mathlib
public import AutomaticCoherence.RegularFlagSecondSubcomplex
public import AutomaticCoherence.RealizationSubcomplexEmbedding

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

private theorem fatChartAt_regular_iff (X : SSet.{u}) (z : MonicCarrier (FirstFlagNerve X))
    (p : z.occurrence.unop.1.unop.toTopObj) (pos : ∀ i, 0<p.val i) :
    (FirstFlagNerve X).fatCharacteristicAt z.occurrence.unop.1.unop z.occurrence.unop.2 p ∈
      X.regularFlagFatSubspace ↔ X.IsRegularFlagCarrier z := by
  rcases z with ⟨⟨⟨a,x⟩⟩⟩
  obtain ⟨n,rfl⟩ : ∃ n, a=op (mk n) := ⟨a.unop.len,(congrArg op (mk_len a.unop)).symm⟩
  change (FirstFlagNerve X).fatCharacteristic x p ∈ X.regularFlagFatSubspace ↔
    StrictMono (fun i : Fin (n+1) => (x.obj i).dimension)
  exact (X.regularFlagFatSubspace_positiveChart_iff (n := n) x p pos).trans
    (monicFlag_nonDegenerate_iff_strict X x)

private theorem regularFlagRange_at_positive (X : SSet.{u}) {n : Nat}
    (F : (FullSecondFlagNerve X).nonDegenerate n) (t : (mk n).toTopObj) (pos : ∀ j, 0<t.val j) :
    (FullSecondFlagNerve X).characteristicMapAt (mk n) F.val t ∈
      Set.range (SSet.nnToTop.map (X.regularSecondFlagSubcomplex).ι) ↔
      F.val ∈ X.regularSecondFlagSubcomplex.obj (op (mk n)) := by
  let A := X.regularSecondFlagSubcomplex
  constructor
  · exact A.mem_of_characteristic_positive_in_range _ F.val t pos
  · intro h
    let y : A.toSSet.obj (op (mk n)) := ⟨F.val,h⟩
    exact ⟨A.toSSet.characteristicMapAt _ y t,characteristicMapAt_map A.ι _ y t⟩

/-- The fat chart comparison carries precisely the true regular flag
subcomplex onto the fat space restricted to regular terminal cells. -/
theorem regularSecondFlagRange_iff (X : SSet.{u})
    (p : SSet.nnToTop.obj (FullSecondFlagNerve X)) :
    p ∈ Set.range (SSet.nnToTop.map (X.regularSecondFlagSubcomplex).ι) ↔
      (FirstFlagNerve X).monicFlagFatHomeomorph p ∈ X.regularFlagFatSubspace := by
  let N := FirstFlagNerve X
  obtain ⟨k,F,t,rfl,pos⟩ := (FullSecondFlagNerve X).exists_positive_nondegenerate_characteristic_preimage p
  rw [regularFlagRange_at_positive X F t pos,X.regularSecondFlagSubcomplex_regularTerminal_iff F.val,
    monicFlagFatHomeomorph_apply,monicFlagToFat_characteristic]
  exact (fatChartAt_regular_iff X (F.val.obj (Fin.last k)) (monicFlagNestedCoordinates F.val t)
    (flagOccurrence_coordinate_positive F.val t pos)).symm

private noncomputable def regularSubcomplexToFat (X : SSet.{u}) :
    SSet.nnToTop.obj X.regularSecondFlagSubcomplex.toSSet ≃ₜ X.regularFlagFatSubspace := by
  let N := FirstFlagNerve X
  let A := X.regularSecondFlagSubcomplex
  let H := N.monicFlagFatHomeomorph
  let I := SSet.nnToTop.map A.ι
  let f : SSet.nnToTop.obj A.toSSet → N.fatRealization := H ∘ I
  let g : SSet.nnToTop.obj A.toSSet → X.regularFlagFatSubspace :=
    fun q => ⟨f q,(X.regularSecondFlagRange_iff (I q)).mp (Set.mem_range_self q)⟩
  have emb : Topology.IsEmbedding f := H.isEmbedding.comp A.realization_closedEmbedding.isEmbedding
  have bij : Function.Bijective g := by
    constructor
    · intro a b e
      exact emb.injective (congrArg Subtype.val e)
    · intro p
      have R : H (H.symm p.val) ∈ X.regularFlagFatSubspace :=
        (H.apply_symm_apply p.val).symm ▸ p.property
      obtain ⟨q,hq⟩ := (X.regularSecondFlagRange_iff (H.symm p.val)).mpr R
      exact ⟨q,Subtype.ext ((congrArg H hq).trans (H.apply_symm_apply _))⟩
  let E := Equiv.ofBijective g bij
  refine ⟨E,(H.continuous.comp I.hom.continuous).subtype_mk _,?_⟩
  apply emb.isInducing.continuous_iff.mpr
  convert continuous_subtype_val using 1
  funext p
  exact congrArg Subtype.val (E.apply_symm_apply p)

/-- The genuine *second abstract order complex* realizes exactly the
first monic flag space, hence the original fat realization. This is a
topological homeomorphism, not merely a set of ordered labels. -/
noncomputable def secondFlagOrderComplexHomeomorph (X : SSet.{u}) :
    SSet.nnToTop.obj (RegularSecondFlagNerve X) ≃ₜ X.fatRealization :=
  (TopCat.homeoOfIso (SSet.nnToTop.mapIso (X.regularSecondFlagNerveIso))).trans
    ((regularSubcomplexToFat X).trans
      ((X.regularFlagFatOrdinaryHomeomorph).trans (X.monicFlagFatHomeomorph)))

end SSet
