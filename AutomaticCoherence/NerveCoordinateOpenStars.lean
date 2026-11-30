module

public import Mathlib
public import AutomaticCoherence.CompactFatCarrierSupport
public import AutomaticCoherence.RealizationFullVertexNeighborhood

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal
namespace SSet
open SimplexCategory

private noncomputable def nerveIndicator (C : Type u) [Category.{v} C] (v : C) :
    (CategoryTheory.nerve C).obj (op (mk 0)) → Bool := by
  classical exact fun x => decide ((CategoryTheory.nerveEquiv C) x=v)

private theorem nerveIndicator_apply {C : Type u} [Category.{v} C] (v : C) {d : Nat}
    (F : ComposableArrows C d) (i : Fin (d+1)) :
    nerveIndicator C v (@originalVertexAt (CategoryTheory.nerve C) (mk d) F i)=true ↔ F.obj i=v := by
  classical
  unfold nerveIndicator
  exact decide_eq_true_iff

/-- Genuine open stars of vertex labels, expressed by the descended
barycentric mass and valid even for a non-locally-finite realization. -/
noncomputable def nerveCoordinateOpenStar (C : Type u) [Category.{v} C] (v : C) :
    Set (SSet.nnToTop.obj (CategoryTheory.nerve C)) :=
  {q | 0<(CategoryTheory.nerve C).realizationBadMass (nerveIndicator C v) q}

theorem nerveCoordinateOpenStar_isOpen (C : Type u) [Category.{v} C] (v : C) :
    IsOpen (nerveCoordinateOpenStar C v) :=
  isOpen_lt continuous_const ((CategoryTheory.nerve C).realizationBadMass (nerveIndicator C v)).continuous

theorem nerveCoordinateOpenStar_positiveChart_iff (C : Type u) [Category.{v} C]
    {d : Nat} (F : ComposableArrows C d) (p : (mk d).toTopObj) (pos : ∀ i, 0<p.val i)
    (v : C) :
    (CategoryTheory.nerve C).characteristicMapAt (mk d) F p ∈ nerveCoordinateOpenStar C v ↔
      ∃ i : Fin (d+1), F.obj i=v := by
  let N := CategoryTheory.nerve C
  change 0<N.realizationBadMass (nerveIndicator C v) (N.characteristicMapAt (mk d) F p) ↔ _
  rw [realizationBadMass_chart]
  constructor
  · intro h
    by_contra! H
    have Z : vertexBadMass p (nerveIndicator C v ∘ @originalVertexAt N (mk d) F)=0 := by
      unfold vertexBadMass weightMass
      apply Finset.sum_eq_zero
      intro i _
      have I : nerveIndicator C v (@originalVertexAt N (mk d) F i)=false :=
        Bool.eq_false_of_not_eq_true (fun K => H i ((nerveIndicator_apply v F i).mp K))
      simp [I]
    exact (ne_of_gt h) Z
  · rintro ⟨i,hi⟩
    unfold vertexBadMass weightMass
    apply Finset.sum_pos'
    · intro j _
      exact zero_le
    · refine ⟨i,Finset.mem_univ _,?_⟩
      change 0<p.val i*(if nerveIndicator C v (@originalVertexAt N (mk d) F i) then 1 else 0)
      rw [if_pos ((nerveIndicator_apply v F i).mpr hi),mul_one]
      exact pos i

theorem nerveCoordinateOpenStar_cover (C : Type u) [Category.{v} C]
    (q : SSet.nnToTop.obj (CategoryTheory.nerve C)) :
    ∃ v : C, q ∈ nerveCoordinateOpenStar C v := by
  obtain ⟨d,F,p,rfl,pos⟩ := (CategoryTheory.nerve C).exists_positive_nondegenerate_characteristic_preimage q
  exact ⟨F.val.obj 0,(nerveCoordinateOpenStar_positiveChart_iff C F.val p pos _).mpr ⟨0,rfl⟩⟩

/-- A common point of the selected stars is an actual common target
simplex in the second order complex. This eliminates the parallel
incidence ambiguity of the first occurrence nerve. -/
theorem regularSecondFlag_common_stars_actual_simplex (X : SSet.{u})
    (vertices : Set (RegularFlagFace X)) (z : SSet.nnToTop.obj (RegularSecondFlagNerve X))
    (H : ∀ v∈vertices, z ∈ nerveCoordinateOpenStar (RegularFlagFace X) v) :
    ∃ (d : Nat) (F : (RegularSecondFlagNerve X).nonDegenerate d),
      vertices ⊆ Set.range F.val.obj := by
  let N := RegularSecondFlagNerve X
  obtain ⟨d,F,p,rfl,pos⟩ := N.exists_positive_nondegenerate_characteristic_preimage z
  exact ⟨d,F,fun v hv => (nerveCoordinateOpenStar_positiveChart_iff (RegularFlagFace X) F.val p pos v).mp
    (H v hv)⟩

end SSet
