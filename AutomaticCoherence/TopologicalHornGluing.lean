module

public import AutomaticCoherence.TopologicalHornRetraction
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

namespace SimplexCategory

/-- Remove the zero coordinate of the chosen geometric coface. -/
noncomputable def removeZeroCoord {n : Nat} (i : Fin (n+2)) :
    C({x : (mk (n+1)).toTopObj // x.val i=0},(mk n).toTopObj) where
  toFun x := ⟨fun j => x.val.val (i.succAbove j), by
    have h : ∑ j : Fin (n+2), x.val.val j=1 := x.val.property
    rw [Fin.sum_univ_succAbove _ i, x.property, zero_add] at h
    exact h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_apply (i.succAbove j)).comp (continuous_subtype_val.comp continuous_subtype_val)

theorem removeZeroCoord_right {n : Nat} (i : Fin (n+2))
    (x : {x : (mk (n+1)).toTopObj // x.val i=0}) :
    toTopMap (δ i) (removeZeroCoord i x) = x.val := by
  apply toTopObj.ext
  funext j
  by_cases e : j=i
  · subst j
    rw [topFace_omitted, x.property]
  · obtain ⟨h,rfl⟩ := Fin.exists_succAbove_eq e
    rw [topFace_atImage]
    rfl

theorem removeZeroCoord_left {n : Nat} (i : Fin (n+2)) (x : (mk n).toTopObj) :
    removeZeroCoord i ⟨toTopMap (δ i) x, topFace_omitted i x⟩ = x := by
  apply toTopObj.ext
  funext j
  exact topFace_atImage i x j

/-- Agreement of a family of actual continuous face maps on all geometric
face intersections. -/
def FacesAgree {n : Nat} {X : Type*} [TopologicalSpace X] (k : Fin (n+2))
    (face : (i : {i : Fin (n+2) // i≠k}) → C((mk n).toTopObj,X)) : Prop :=
  ∀ i j x y, toTopMap (δ i.val) x = toTopMap (δ j.val) y → face i x = face j y

private noncomputable def boundaryEval {n : Nat} {X : Type*} [TopologicalSpace X] (k : Fin (n+2))
    (face : (i : {i : Fin (n+2) // i≠k}) → C((mk n).toTopObj,X))
    (z : geometricHorn k) : X :=
  let i := z.property.choose
  face ⟨i,z.property.choose_spec.1⟩ (removeZeroCoord i ⟨z.val,z.property.choose_spec.2⟩)

private theorem boundaryEval_facet {n : Nat} {X : Type*} [TopologicalSpace X]
    (k : Fin (n+2)) (face : (i : {i : Fin (n+2) // i≠k}) → C((mk n).toTopObj,X))
    (agree : FacesAgree k face) (i : {i : Fin (n+2) // i≠k})
    (z : geometricHorn k) (hz : z.val.val i.val=0) :
    boundaryEval k face z = face i (removeZeroCoord i.val ⟨z.val,hz⟩) := by
  unfold boundaryEval
  apply agree
  rw [removeZeroCoord_right, removeZeroCoord_right]

/-- Glue a compatible family across the finite closed geometric horn cover. -/
noncomputable def glueGeometricHorn {n : Nat} {X : Type*} [TopologicalSpace X]
    (k : Fin (n+2)) (face : (i : {i : Fin (n+2) // i≠k}) → C((mk n).toTopObj,X))
    (agree : FacesAgree k face) : C(geometricHorn k,X) where
  toFun := boundaryEval k face
  continuous_toFun := by
    let piece (i : {i : Fin (n+2) // i≠k}) : Set (geometricHorn k) :=
      {z | z.val.val i.val=0}
    have cov : (⋃ i, piece i) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
      obtain ⟨i,hi,hz⟩ := z.property
      exact ⟨⟨i,hi⟩,hz⟩
    apply (locallyFinite_of_finite piece).continuous cov
    · intro i
      exact isClosed_eq
        ((continuous_apply i.val).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · intro i
      apply continuousOn_iff_continuous_restrict.mpr
      have hh : (fun z : piece i => boundaryEval k face z.val) =
          fun z => face i (removeZeroCoord i.val ⟨z.val.val,z.property⟩) := by
        funext z
        exact boundaryEval_facet k face agree i z.val z.property
      change Continuous (fun z : piece i => boundaryEval k face z.val)
      rw [hh]
      exact (face i).continuous.comp ((removeZeroCoord i.val).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))

/-- Extend a compatible horn family continuously over the whole simplex
and recover each exact specified face. -/
noncomputable def extendGeometricHorn {n : Nat} {X : Type*} [TopologicalSpace X]
    (k : Fin (n+2)) (face : (i : {i : Fin (n+2) // i≠k}) → C((mk n).toTopObj,X))
    (agree : FacesAgree k face) : C((mk (n+1)).toTopObj,X) :=
  (glueGeometricHorn k face agree).comp (geometricHornProjection k)

theorem extendGeometricHorn_face {n : Nat} {X : Type*} [TopologicalSpace X]
    (k : Fin (n+2)) (face : (i : {i : Fin (n+2) // i≠k}) → C((mk n).toTopObj,X))
    (agree : FacesAgree k face) (i : {i : Fin (n+2) // i≠k}) (x : (mk n).toTopObj) :
    extendGeometricHorn k face agree (toTopMap (δ i.val) x) = face i x := by
  let y := toTopMap (δ i.val) x
  have hy : y ∈ geometricHorn k := ⟨i.val,i.property,topFace_omitted i.val x⟩
  have hh : geometricHornProjection k y = (⟨y,hy⟩ : geometricHorn k) := by
    apply Subtype.ext
    exact geometricHornRetract_fixes k y hy
  change boundaryEval k face (geometricHornProjection k y) = face i x
  rw [hh, boundaryEval_facet k face agree i ⟨y,hy⟩ (topFace_omitted i.val x), removeZeroCoord_left]

end SimplexCategory
