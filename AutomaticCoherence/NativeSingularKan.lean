module

public import Mathlib
public import AutomaticCoherence.NativeSingularCore

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory

private def hornMissing {X : Type} [TopologicalSpace X] {n k : Nat}
    (H : Horn (nativeSingularSimplicial X) n k) : Fin (n+2) :=
  ⟨k,by have := H.missing_le; omega⟩

private def hornGeometricFaces {X : Type} [TopologicalSpace X] {n k : Nat}
    (H : Horn (nativeSingularSimplicial X) n k) :
    (i : {i : Fin (n+2) // i ≠ hornMissing H}) → C((mk n).toTopObj,X) :=
  fun i => H.facet i.val.val (fun h => i.property (Fin.ext h))

private theorem hornGeometricFaces_agree {X : Type} [TopologicalSpace X] {n k : Nat}
    (H : Horn (nativeSingularSimplicial X) n k) :
    FacesAgree (hornMissing H) (hornGeometricFaces H) := by
  cases n with
  | zero => exact facesAgree_zero _ _
  | succ n =>
    apply facesAgree_of_pairs
    intro i j le hi hj z
    have hc : (∀ {i j : Nat} (_hi : i≤n+2) (_hj : j≤n+2)
      (hmi : i≠k) (hmj : j≠k), i<j →
      (nativeSingularSimplicial X).face n i (H.facet j hmj) =
      (nativeSingularSimplicial X).face n (j-1) (H.facet i hmi)) := @H.compatibility
    have hi' : i.val≠k := fun h => hi (Fin.ext h)
    have hj' : j.val+1≠k := fun h => hj (Fin.ext h)
    have hF := hc (i:=i.val) (j:=j.val+1) (by have := i.isLt; omega)
      (by have := j.isLt; omega) hi' hj' (by change i.val≤j.val at le; omega)
    rw [Nat.add_sub_cancel] at hF
    have hpoint := congrArg (fun f : C((mk n).toTopObj,X) => f z) hF
    change (show C((mk n).toTopObj,X) from
      (nativeSingularSimplicial X).face n i.val (H.facet (j.val+1) hj')) z =
      (show C((mk n).toTopObj,X) from
        (nativeSingularSimplicial X).face n j.val (H.facet i.val hi')) z at hpoint
    rw [nativeSingular_face_apply X n i, nativeSingular_face_apply X n j] at hpoint
    exact hpoint

/-- The native singular Kan complex of a topological space has actual
continuous simplices and the explicit geometric horn extension as its
chosen filler. In particular it does not assume any form of the
realization–singular comparison theorem. -/
noncomputable def nativeSingularKan (X : Type) [TopologicalSpace X] : KanComplex where
  toSimplicialSet := nativeSingularSimplicial X
  fill H := extendGeometricHorn (hornMissing H) (hornGeometricFaces H) (hornGeometricFaces_agree H)
  fill_spec := by
    intro n k H i hi hne
    let j : Fin (n+2) := ⟨i,by omega⟩
    have hne' : j≠hornMissing H := fun e => hne (congrArg Fin.val e)
    apply ContinuousMap.ext
    intro z
    change (show C((mk n).toTopObj,X) from
        (nativeSingularSimplicial X).face n j.val
          (extendGeometricHorn (hornMissing H) (hornGeometricFaces H) (hornGeometricFaces_agree H))) z =
      (hornGeometricFaces H ⟨j,hne'⟩) z
    rw [nativeSingular_face_apply X n j]
    exact extendGeometricHorn_face (hornMissing H) (hornGeometricFaces H) _ ⟨j,hne'⟩ z

end HigherLambdaModel.Lambda.ExtensionalKan
