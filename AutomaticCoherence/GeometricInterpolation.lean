module

public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

/-!
# Relative interpolation in the topological standard simplex

This is the relative interpolation step of the tetrahedron-track argument.
The concrete two square lifts and their boundary matching remain separate.
-/

open scoped unitInterval
open unitInterval

namespace AutomaticCoherence.Geometric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous maps into the topological standard simplex that agree on
any prescribed subset are homotopic relative to that subset. The construction
works in every dimension and does not require the target of a subsequent
characteristic map to be convex. -/
noncomputable def simplexHomotopyRel (n : SimplexCategory)
    (f g : C(X, n.toTopObj)) (S : Set X) (agree : ∀ x ∈ S, f x = g x) :
    f.HomotopyRel g S := by
  have hsum (t : I) : toNNReal (symm t) + toNNReal t = 1 := by ext; simp
  have hz : toNNReal (0 : I) = 0 := by ext; simp
  have ho : toNNReal (1 : I) = 1 := by ext; simp
  let H (z : I × X) : n.toTopObj :=
    ⟨toNNReal (symm z.1) • (f z.2).1 + toNNReal z.1 • (g z.2).1, by
      have hf : ∑ i, (f z.2).1 i = 1 := (f z.2).2
      have hg : ∑ i, (g z.2).1 i = 1 := (g z.2).2
      change ∑ i, (toNNReal (symm z.1) * (f z.2).1 i + toNNReal z.1 * (g z.2).1 i) = 1
      rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum, hf, hg, mul_one, mul_one]
      exact hsum z.1⟩
  refine { toHomotopy := ⟨⟨H, ?_⟩, ?_, ?_⟩, prop' := ?_ }
  · dsimp [H, SimplexCategory.toTopObj]
    fun_prop
  · intro x
    apply Subtype.ext
    funext i
    simp [H, hz, ho, Pi.smul_apply]
  · intro x
    apply Subtype.ext
    funext i
    simp [H, hz, ho, Pi.smul_apply]
  · intro t x hx
    change H (t,x) = f x
    apply Subtype.ext
    funext i
    change toNNReal (symm t) * (f x).1 i + toNNReal t * (g x).1 i = (f x).1 i
    rw [←agree x hx, ←add_mul, hsum t, one_mul]

/-- Postcomposition yields a relative homotopy of the represented
tracks whenever their lifts to the standard simplex agree on the boundary. -/
noncomputable def characteristicHomotopyRel (n : SimplexCategory)
    (characteristic : C(n.toTopObj, Y)) (f g : C(X, n.toTopObj)) (S : Set X)
    (agree : ∀ x ∈ S, f x = g x) :
    (characteristic.comp f).HomotopyRel (characteristic.comp g) S :=
  (simplexHomotopyRel n f g S agree).compContinuousMap characteristic

end AutomaticCoherence.Geometric
