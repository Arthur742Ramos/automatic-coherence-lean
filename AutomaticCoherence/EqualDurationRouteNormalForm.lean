module

public import Mathlib
public import AutomaticCoherence.EqualDurationReferenceCoherence

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrackClasses
variable {K : KanComplex}

noncomputable def u (F : NewFillers K) {a b : K.Obj} (T : Tree K a b) :
    PObj (referencePath T) ⟶ PObj (K.realizedEdge (eval F T)) :=
  classOf (referenceTrack T) ≫ v F T

theorem route_transport_in_reference_coordinates
    (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    u F T ≫ classOf (K.realizedPath2 (chosenRoute F R)) =
      eqToHom (congrArg PObj (route_reference_path R)) ≫ u F U := by
  unfold u
  rw [Category.assoc,route_transport F R,←Category.assoc,reference_coherence R,Category.assoc]

/-- The printed equal-duration normal form for every finite selected
route with arbitrarily nested contexts. The center is the identity of
the same actual reference path; typing records its proved equality. -/
theorem route_equal_duration_normal_form
    (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    classOf (K.realizedPath2 (chosenRoute F R)) = Groupoid.inv (u F T) ≫
      eqToHom (congrArg PObj (route_reference_path R)) ≫ u F U := by
  apply (cancel_epi (u F T)).mp
  rw [route_transport_in_reference_coordinates F R,←Category.assoc,Groupoid.comp_inv,Category.id_comp]

/-- The exact common normal form reflects to one actual original Path3
for all finite routes with the same formal endpoints. -/
theorem native_route_coherence_from_equal_duration
    (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b} (R S : Route T U) :
    Nonempty (K.Path3 (chosenRoute F R) (chosenRoute F S)) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  rw [route_equal_duration_normal_form,route_equal_duration_normal_form]

theorem native_closed_route_identity_from_equal_duration
    (F : NewFillers K) {a b : K.Obj} {T : Tree K a b} (R : Route T T) :
    Nonempty (K.Path3 (chosenRoute F R) (K.reflPath2 (eval F T))) :=
  native_route_coherence_from_equal_duration F R (.ident T)

/-- Comparison of arbitrary independent filler selections in the
same literal equal-duration geometric reference coordinates. -/
theorem kappa_equal_duration_normal_form (F G : NewFillers K) {a b : K.Obj} (T : Tree K a b) :
    classOf (K.realizedPath2 (kappa F G T)) = Groupoid.inv (u F T) ≫ u G T :=
  kappa_transport_after_common_reference F G T (classOf (referenceTrack T))

end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
