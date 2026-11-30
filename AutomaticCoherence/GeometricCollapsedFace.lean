module

public import Mathlib
public import AutomaticCoherence.GeometricInterpolation

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

/-! Boundary-relative interpolation after a characteristic map collapses
a face. This is independent of a quotient presentation of that face. -/

open scoped unitInterval
open unitInterval

namespace AutomaticCoherence.Geometric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem interpolation_coordinate (n : SimplexCategory) (f g : C(X,n.toTopObj))
    (S : Set X) (agree : ∀ x ∈ S, f x = g x)
    (t : I) (x : X) (i : Fin (n.len+1)) :
    ((simplexHomotopyRel n f g S agree (t,x)).1) i =
      toNNReal (symm t) * (f x).1 i + toNNReal t * (g x).1 i :=
  rfl

/-- If every boundary discrepancy lies in a face on which the characteristic
map is constant, the relative homotopy still exists. Along that part of the
boundary barycentric interpolation stays in the same collapsed face. -/
noncomputable def characteristicHomotopyRelOfCollapsedFace (n : SimplexCategory)
    (characteristic : C(n.toTopObj,Y)) (i : Fin (n.len+1))
    (collapsed : ∀ u v : n.toTopObj, u.1 i = 0 → v.1 i = 0 → characteristic u = characteristic v)
    (f g : C(X,n.toTopObj)) (S : Set X)
    (agree : ∀ x ∈ S, f x = g x ∨ ((f x).1 i = 0 ∧ (g x).1 i = 0)) :
    (characteristic.comp f).HomotopyRel (characteristic.comp g) S := by
  let H := simplexHomotopyRel n f g (∅ : Set X) (by simp)
  refine ⟨(H.compContinuousMap characteristic).toHomotopy, ?_⟩
  intro t x hx
  change characteristic (H (t,x)) = characteristic (f x)
  rcases agree x hx with same | ⟨hf,hg⟩
  · apply congrArg characteristic
    apply Subtype.ext
    funext j
    change ((H (t,x)).1) j = (f x).1 j
    rw [interpolation_coordinate, ←same, ←add_mul]
    have h : toNNReal (symm t) + toNNReal t = 1 := by ext; simp
    rw [h, one_mul]
  · apply collapsed _ _ _ hf
    change ((H (t,x)).1) i = 0
    rw [interpolation_coordinate, hf, hg]
    simp

end AutomaticCoherence.Geometric
