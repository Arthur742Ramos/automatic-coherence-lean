module

public import Mathlib
public import AutomaticCoherence.NativeRealizationToSingular
public import AutomaticCoherence.NativeSingularClassEquivalence

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The map on each native vertex agrees literally with its realized
topological point, viewed as the corresponding singular vertex. -/
theorem KanComplex.mkSingularVertex_eq_unit (K : KanComplex) (a : K.Obj) :
    singularObj (K.toSimplicialSet.realizedVertex a) =
      K.toSimplicialSet.nativeRealizationUnit.simplex 0 a := by
  apply ContinuousMap.ext
  intro x
  have e : x=(default : (SimplexCategory.mk 0).toTopObj) := Subsingleton.elim _ _
  rw [e]
  rfl

/-- The topological path representative is exactly the unit image of
the original edge, not a path compared only up to homotopy. -/
theorem KanComplex.mkSingularEdge_eq_unit (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) :
    (singularPathOfTop (K.realizedEdge p)).simplex =
      K.toSimplicialSet.nativeRealizationUnit.simplex 1 p.simplex := by
  apply ContinuousMap.ext
  intro t
  change K.toSimplicialSet.characteristicMap 1 p.simplex
    (edgeParameter (symm (SimplexCategory.toTopObjOneHomeo t))) =
    K.toSimplicialSet.characteristicMap 1 p.simplex t
  simp [edgeParameter]

/-- The canonical singular triangular track of the realized square
has exactly the original unit image as its underlying simplex. -/
theorem KanComplex.mkSingularTrack_eq_unit (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    (singularPath2OfTrack (K.realizedPath2 η)).simplex =
      K.toSimplicialSet.nativeRealizationUnit.simplex 2 η.simplex := by
  change triangleOfTrack (K.realizedPath2 η) = K.toSimplicialSet.characteristicMap 2 η.simplex
  symm
  exact triangleOfTrack_unique _ _ (fun z => (K.realizedPath2_apply η z).symm)

/-- Equality of the unit-image local classes is precisely equality of
geometrically realized tracks, not equality back in the original complex. -/
theorem KanComplex.realized_classes_eq_iff_native_singular_paths (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q) :
    K.realizedTrackClass (VerticalClasses.ofPath2 K η) =
      K.realizedTrackClass (VerticalClasses.ofPath2 K θ) ↔
    Nonempty ((nativeSingularKan K.toSimplicialSet.realization).Path3
      (singularPath2OfTrack (K.realizedPath2 η)) (singularPath2OfTrack (K.realizedPath2 θ))) := by
  rw [K.realizedTrackClass_representative,K.realizedTrackClass_representative,
    GeometricTrackClasses.equal_iff_relative,singular_path3_iff_relative]
  rfl

end HigherLambdaModel.Lambda.ExtensionalKan
