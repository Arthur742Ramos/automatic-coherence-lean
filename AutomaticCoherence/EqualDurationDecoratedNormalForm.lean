module

public import Mathlib
public import AutomaticCoherence.EqualDurationActionComposition

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrackClasses
open private eqToHom_trans_paths from EqualDurationReferenceCoherence
noncomputable section
variable {K : KanComplex}

def refCast {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    PObj (referencePath T) ⟶ PObj (referencePath U) :=
  eqToHom (congrArg PObj (route_reference_path R))

theorem equal_duration_matched_naturality {a b : K.Obj} {T T' U U' : Tree K a b}
    {A : LeafAction T T'} {B : LeafAction U U'} (R : MatchedRoute A B) :
    classOf (equalDurationLeafTrack A) ≫ refCast (targetRoute R) =
      refCast (sourceRoute R) ≫ classOf (equalDurationLeafTrack B) := by
  apply (cancel_mono (classOf (referenceTrack U'))).mp
  have e₀ := reference_coherence (sourceRoute R)
  have e₁ := reference_coherence (targetRoute R)
  change _ = refCast (sourceRoute R) ≫ classOf (referenceTrack U) at e₀
  change _ = refCast (targetRoute R) ≫ classOf (referenceTrack U') at e₁
  rw [Category.assoc,←e₁,←Category.assoc,
    equal_duration_geometric_leaf_naturality A,Category.assoc,ambient_leaf_naturality R,
    ←Category.assoc,e₀,Category.assoc,←equal_duration_geometric_leaf_naturality B,
    ←Category.assoc]

/-- A decorated route in exact equal-duration coordinates; structural
moves act by the identity of the strictly equal reference path. -/
def timedDecorated : ∀ {a b : K.Obj} {T U : Tree K a b},
    Decorated T U → (PObj (referencePath T) ⟶ PObj (referencePath U))
  | _,_,_,_,.structural R => refCast R
  | _,_,_,_,.insert A => classOf (equalDurationLeafTrack A)
  | _,_,_,_,.trans D E => timedDecorated D ≫ timedDecorated E

theorem timed_decorated_transport (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b}
    (D : Decorated T U) :
    u F T ≫ classOf (K.realizedPath2 (evalDecorated F D)) =
      timedDecorated D ≫ u F U := by
  induction D with
  | structural R => simpa only [timedDecorated,evalDecorated] using route_transport_in_reference_coordinates F R
  | insert A => simpa only [timedDecorated,evalDecorated] using leaf_action_equal_duration_transport F A
  | trans D E ihD ihE =>
    simp only [evalDecorated,timedDecorated]
    have e := (classOf_eq_iff _ _).mpr
      (F.model.realized_vertical_transport (F.path2 (evalDecorated F D)) (F.path2 (evalDecorated F E)))
    rw [classOf_trans,realized_path2_same,realized_path2_same] at e
    change _ ≫ classOf (F.model.realizedPath2 (F.model.transPath2
      (F.path2 (evalDecorated F D)) (F.path2 (evalDecorated F E))))=
      (timedDecorated D ≫ timedDecorated E) ≫ _
    rw [←e,←Category.assoc,ihD,Category.assoc,ihE,Category.assoc]

/-- Exact decorated collapse: all inserted tracks compose at their
own leaves, are traversed simultaneously at equal duration, and the
remaining structural change is the identity of the reference path. -/
theorem decorated_single_leaf_track {a b : K.Obj} {T U : Tree K a b} (D : Decorated T U) :
    ∃ (V : Tree K a b) (A : LeafAction T V) (R : Route V U),
      timedDecorated D = classOf (equalDurationLeafTrack A) ≫ refCast R := by
  induction D with
  | structural R =>
    refine ⟨_,idAction _,R,?_⟩
    simp only [timedDecorated,timed_id_action,Category.id_comp]
  | insert A =>
    refine ⟨_,A,.ident _,?_⟩
    simp only [timedDecorated,refCast,eqToHom_refl,Category.comp_id]
  | trans D E ihD ihE =>
    obtain ⟨W,A,R,hR⟩ := ihD
    obtain ⟨Y,B,S,hS⟩ := ihE
    obtain ⟨V,C,⟨P,he⟩⟩ := (moveAction R).backward B
    refine ⟨V,compAction A C,.trans (targetRoute P) S,?_⟩
    have m := equal_duration_matched_naturality P
    rw [he] at m
    have z : refCast (targetRoute P) ≫ refCast S = refCast (.trans (targetRoute P) S) :=
      eqToHom_trans_paths (route_reference_path (targetRoute P)) (route_reference_path S)
        (route_reference_path (.trans (targetRoute P) S))
    rw [timedDecorated,hR,hS,timed_comp_action]
    simp only [Category.assoc]
    rw [←Category.assoc (refCast R),←m,Category.assoc,←z]

/-- Exactly the displayed geometric classification, now in the
common equal-duration coordinates; arbitrary distinct inserted track
classes cannot be cancelled merely by reassociation. -/
theorem decorated_equal_duration_classification (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b}
    (D E : Decorated T U) :
    Nonempty (K.Path3 (evalDecorated F D) (evalDecorated F E)) ↔
      timedDecorated D=timedDecorated E := by
  rw [K.path3_iff_relative_realized_tracks]
  change GeometricTrackClasses.relation _ _ ↔ _
  rw [←classOf_eq_iff]
  constructor
  · intro h
    apply (cancel_mono (u F U)).mp
    rw [←timed_decorated_transport,←timed_decorated_transport,h]
  · intro h
    apply (cancel_epi (u F T)).mp
    rw [timed_decorated_transport,timed_decorated_transport,h]

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
