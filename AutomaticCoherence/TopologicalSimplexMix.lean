module

public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval
namespace SimplexCategory

private theorem mix_weights (s : I) : toNNReal (symm s) + toNNReal s = 1 := by ext; simp

/-- Barycentric affine interpolation on the standard simplex. -/
noncomputable def mix (n : SimplexCategory) (s : I) (u v : n.toTopObj) : n.toTopObj :=
  ⟨fun j => toNNReal (symm s) * u.val j + toNNReal s * v.val j, by
    have hu : ∑ j, u.val j = 1 := u.property
    have hv : ∑ j, v.val j = 1 := v.property
    change ∑ j, (toNNReal (symm s) * u.val j + toNNReal s * v.val j) = 1
    rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum, hu, hv, mul_one, mul_one]
    exact mix_weights s⟩

@[simp] theorem mix_zero (n : SimplexCategory) (u v : n.toTopObj) :
    mix n 0 u v = u := by
  apply toTopObj.ext
  funext j
  have h0 : toNNReal (0 : I) = 0 := by ext; simp
  have h1 : toNNReal (1 : I) = 1 := by ext; simp
  simp [mix, h0, h1]

@[simp] theorem mix_one (n : SimplexCategory) (u v : n.toTopObj) :
    mix n 1 u v = v := by
  apply toTopObj.ext
  funext j
  have h0 : toNNReal (0 : I) = 0 := by ext; simp
  have h1 : toNNReal (1 : I) = 1 := by ext; simp
  simp [mix, h0, h1]

@[simp] theorem mix_self (n : SimplexCategory) (s : I) (x : n.toTopObj) :
    mix n s x x = x := by
  apply toTopObj.ext
  funext j
  change toNNReal (symm s) * x.val j + toNNReal s * x.val j = x.val j
  rw [←add_mul, mix_weights, one_mul]

/-- Every geometric simplex operator commutes with barycentric interpolation.
In particular, interpolation can occur in the fibers of a degeneracy. -/
theorem toTopMap_mix {n m : SimplexCategory} (f : n ⟶ m) (s : I) (u v : n.toTopObj) :
    toTopMap f (mix n s u v) = mix m s (toTopMap f u) (toTopMap f v) := by
  apply toTopObj.ext
  funext j
  classical
  simp only [coe_toTopMap, mix, Finset.sum_add_distrib, Finset.mul_sum]

theorem continuous_mix (n : SimplexCategory) :
    Continuous (fun z : I × (n.toTopObj × n.toTopObj) => mix n z.1 z.2.1 z.2.2) := by
  dsimp [mix, toTopObj]
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact ((unitInterval.toNNReal_continuous.comp
    (continuous_symm.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).add
    ((unitInterval.toNNReal_continuous.comp continuous_fst).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

end SimplexCategory
