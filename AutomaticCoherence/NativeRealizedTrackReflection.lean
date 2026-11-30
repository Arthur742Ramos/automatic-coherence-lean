module

public import Mathlib
public import AutomaticCoherence.NativeSingularTetrahedronReflection
public import AutomaticCoherence.NativeRealizationUnitTracks

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan
open scoped unitInterval

/-- With endpoints and both original edges fixed, the genuine relative
topological homotopy relation on the realized tracks is exactly the
existence of one native original Path3. -/
theorem KanComplex.path3_iff_relative_realized_tracks (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q) :
    Nonempty (K.Path3 η θ) ↔
      Nonempty ((K.realizedPath2 η).toContinuousMap.HomotopyRel
        (K.realizedPath2 θ).toContinuousMap trackBoundary) := by
  constructor
  · rintro ⟨ξ⟩
    exact ⟨K.realizedPath3 ξ⟩
  · rintro ⟨R⟩
    obtain ⟨T,h2,h1,h3,h0,_⟩ := K.singularUnit_has_tetrahedron_of_relative_tracks R
    exact K.path3_of_singularUnitRelated η θ ⟨T,h2,h1,h3,h0⟩

/-- The actual realization map faithfully embeds native original
fixed-edge track classes into genuine topological track classes. -/
theorem KanComplex.realizedTrackClass_injective (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} :
    Function.Injective (@KanComplex.realizedTrackClass K a b p q) := by
  intro h j
  refine Quotient.inductionOn₂ h j ?_
  intro η θ eq
  have exact := K.path3_of_singularUnitRelated η θ
    ((K.realized_classes_eq_iff_singularUnit_related η θ).mp eq)
  exact Quotient.sound exact

end HigherLambdaModel.Lambda.ExtensionalKan
