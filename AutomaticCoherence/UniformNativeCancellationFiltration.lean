module

public import Mathlib
public import AutomaticCoherence.UniformNativeCancellationFamilies

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.Uniform
open SimplexCategory
universe u
variable {n : Nat}
noncomputable local instance instUniformNativeCancellationFiltrationLocal1 : DecidableEq (V n) := Classical.decEq _
noncomputable local instance instUniformNativeCancellationFiltrationLocal2 : DecidableEq (Lower n) := Classical.decEq _

theorem Lower.upper_card (A : Lower n) : A.upper.card=A.val.card+1 :=
  Finset.card_insert_of_notMem A.missing

theorem Lower.lower_nonempty (A : Lower n) : A.val.Nonempty :=
  ⟨_,firstTop_mem A.new⟩

theorem chain_erase_label {d : Nat} (S : Finset (V n)) (c : Chain S) (e : S.card=d+1)
    (j : Fin (d+1)) :
    (Finset.univ.erase j).image (chainLabel S c e)=S.erase (chainLabel S c e j) := by
  ext x
  constructor
  · rintro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_erase.mp hk).1 (chainLabel_inj S c e eq),
      (chainLabel_range S c e _).mpr ⟨k,rfl⟩⟩
  · intro h
    obtain ⟨k,rfl⟩ := (chainLabel_range S c e x).mp (Finset.mem_erase.mp h).2
    exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr
      ⟨fun eq => (Finset.mem_erase.mp h).1 (congrArg (chainLabel S c e) eq),Finset.mem_univ _⟩,rfl⟩

theorem attach_one_pair {R : Finset (Lower n)} {A : Lower n}
    (ca : Closed R) (ma : A∈R) (min : Minimal R A) :
    ∃ (d : Nat) (i : Fin (d+2)) (f : Δ[d+1]⟶orderedNerve.{u} (V n)),
      (∀ a, Function.Injective (f.app a)) ∧
      (∀ a p, f.app a p∈(livingComplex.{u} (R.erase A) (closed_erase ca min)).obj a ↔
        p∈(SSet.horn (d+1) i).obj a) ∧
      livingComplex.{u} R ca=livingComplex (R.erase A) (closed_erase ca min) ⊔ SSet.Subcomplex.range f := by
  let d := A.val.card-1
  have hp := Finset.card_pos.mpr A.lower_nonempty
  have cr : A.upper.card=d+2 := by rw [A.upper_card]; dsimp [d]; omega
  let L : Fin (d+2) →o V n := chainLabel A.upper A.upper_chain cr
  have inj : Function.Injective L := chainLabel_inj A.upper A.upper_chain cr
  obtain ⟨i,ie⟩ := (chainLabel_range A.upper A.upper_chain cr (pivot A.val A.new)).mp
    (Finset.mem_insert_self _ _)
  change L i=pivot A.val A.new at ie
  have erase_eq (j : Fin (d+2)) : (Finset.univ.erase j).image L=A.upper.erase (L j) :=
    chain_erase_label A.upper A.upper_chain cr j
  have marked : (Finset.univ.erase i).image L=A.val := by
    rw [erase_eq,ie]
    exact Finset.erase_insert A.missing
  have other (j : Fin (d+2)) (ji : j≠i) :
      Good (R.erase A) ((Finset.univ.erase j).image L) := by
    rw [erase_eq]
    have inbig : Good R (A.upper.erase (L j)) :=
      ca (Finset.erase_subset _ _) ((good_upper A).mpr ma)
    by_contra ng
    rcases one_step_differences inbig ng with eql|equ
    · have h : pivot A.val A.new∈A.upper.erase (L j) := Finset.mem_erase.mpr
        ⟨fun eq => ji (inj (eq.symm.trans ie.symm)),Finset.mem_insert_self _ _⟩
      rw [eql] at h
      exact A.missing h
    · have h : L j∈A.upper := (chainLabel_range A.upper A.upper_chain cr _).mpr ⟨j,rfl⟩
      exact Finset.notMem_erase _ _ (equ.symm ▸ h)
  have no : ¬Good (R.erase A) ((Finset.univ.erase i).image L) := by
    rw [marked,good_lower]
    exact Finset.notMem_erase _ _
  refine ⟨d,i,ordinalChart L,ordinalChart_inj L inj,?_,?_⟩
  · intro a p
    exact relative_facet_exact L _ (closed_erase ca min) other no _ _
  · ext a p
    change Good R (vertices p) ↔ Good (R.erase A) (vertices p) ∨ p∈(SSet.Subcomplex.range (ordinalChart L)).obj a
    rw [ordinalChart_range L inj,good_overlap_step ca ma]
    exact or_congr_right (forall₂_congr fun y _ => chainLabel_range A.upper A.upper_chain cr y)

theorem living_filtration (R : Finset (Lower n)) (ca : Closed R) :
    NativeHornFiltration (nativeOld.{u} n) (livingComplex.{u} R ca) := by
  have steps (k : Nat) : ∀ (R : Finset (Lower n)) (ca : Closed R),
      R.card ≤ k → NativeHornFiltration (nativeOld.{u} n) (livingComplex.{u} R ca) := by
    induction k with
    | zero =>
      intro R ca bound
      have e : R=∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp bound)
      subst R
      rw [living_empty]
      exact .refl _
    | succ k ih =>
      intro R ca bound
      by_cases e : R=∅
      · subst R
        rw [living_empty]
        exact .refl _
      · obtain ⟨A,ma,min⟩ := Finset.exists_min_image R Lower.rank (Finset.nonempty_iff_ne_empty.mpr e)
        have cut : (R.erase A).card ≤ k := by
          rw [Finset.card_erase_of_mem ma]
          omega
        obtain ⟨d,i,f,inj,inter,telescope⟩ := attach_one_pair ca ma min
        rw [telescope]
        exact .extend (ih _ (closed_erase ca min) cut) i f inj inter
  exact steps R.card R ca le_rfl

theorem finite_vertices (n : Nat) : Finite (V n) := by
  let e : V n→Fin (OrderedCylinderCertificate.base n+n+1) :=
    fun x => ⟨(ordinalEncode x).val,(ordinalEncode x).property.2⟩
  apply Finite.of_injective e
  intro a b ab
  apply (cylinderOrdinalIso n).injective
  apply Subtype.ext
  exact congrArg Fin.val ab

/-- The exact oriented horn filtration of the literal barycentric
last-vertex cylinder, in EVERY dimension. It starts with precisely
the whole subdivided bottom and every proper original face cylinder. -/
theorem uniform_literal_cylinder_filtration (n : Nat) :
    NativeHornFiltration (nativeOld.{u} n) (⊤ : (orderedNerve.{u} (V n)).Subcomplex) := by
  letI : Finite (V n) := finite_vertices n
  letI : Fintype (V n) := Fintype.ofFinite _
  letI : Finite (Lower n) := Finite.of_injective Lower.val (fun _ _ e => Lower.ext e)
  letI : Fintype (Lower n) := Fintype.ofFinite _
  let R : Finset (Lower n) := Finset.univ
  have any (S : Finset (V n)) (c : Chain S) : Good R S := by
    by_cases old : Old S
    · exact Or.inl old
    · exact (good_owner c old).mpr (Finset.mem_univ _)
  have ca : Closed R := by
    intro S T st g
    by_cases old : Old T
    · exact Or.inl (old_down st old)
    · have ch := good_chain_new g old
      exact any S (fun {_ _} vx vy => ch (st vx) (st vy))
  have top : livingComplex.{u} R ca=⊤ := by
    ext a p
    change Good R (vertices p) ↔ True
    exact ⟨fun _ => trivial,fun _ => any _ (vertices_chain p)⟩
  rw [←top]
  exact living_filtration R ca

theorem extendLiteralCylinder_unbounded {n : Nat} {K : SSet.{u}} [SSet.KanComplex K]
    (f : (nativeOld.{u} n).toSSet⟶K) :
    ∃ g : orderedNerve.{u} (V n)⟶K, (nativeOld n).ι≫g=f := by
  let F := uniform_literal_cylinder_filtration.{u} n
  obtain ⟨g,e⟩ := F.extend_map f
  let inc : orderedNerve.{u} (V n)⟶(⊤ : (orderedNerve.{u} (V n)).Subcomplex).toSSet :=
    { app := fun _ => ↾fun p => ⟨p,trivial⟩, naturality := fun _ _ _ => rfl }
  refine ⟨inc≫g,?_⟩
  have eq : (nativeOld n).ι≫inc=inclusionOfLE F.le := rfl
  rw [←Category.assoc,eq,e]

end SSet.NativeSubdivisionCylinder.Uniform
