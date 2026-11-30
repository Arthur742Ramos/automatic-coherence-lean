module

public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanCore

/-!
# Scope of the legacy reflexive object interface

The full function space in `ReflexiveKanComplex` is stronger than a categorical
function object. Its pointwise retraction forces at most one semantic object.
This observation concerns the legacy object interface, not Mathlib's Kan
complexes or the realization–singular unit.
-/

public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The full pointwise retraction rules out distinct objects by diagonalization. -/
theorem ReflexiveKanComplex.obj_subsingleton (K : ReflexiveKanComplex) :
    Subsingleton K.toKanComplex.Obj := by
  classical
  constructor
  intro a b
  let diagonal : FunctorSpace K.toKanComplex :=
    fun x => if K.F x x = a then b else a
  have h := K.eta diagonal (K.G diagonal)
  change K.F (K.G diagonal) (K.G diagonal) =
    (if K.F (K.G diagonal) (K.G diagonal) = a then b else a) at h
  by_cases hx : K.F (K.G diagonal) (K.G diagonal) = a
  · rw [ite_eq_left hx] at h
    exact hx.symm.trans h
  · rw [ite_eq_right hx] at h
    exact (hx h).elim

end HigherLambdaModel.Lambda.ExtensionalKan
