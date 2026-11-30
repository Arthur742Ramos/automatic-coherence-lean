module

public import Mathlib
public import AutomaticCoherence.EqualDurationLeafTrack
public import AutomaticCoherence.GeometricMatchedActionTransport

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrackClasses
noncomputable section
variable {K : KanComplex}

def idAction {a b : K.Obj} (T : Tree K a b) : LeafAction T T :=
  match T with
  | .leaf p => .leaf (K.reflPath2 p)
  | .node l r => .node (idAction l) (idAction r)

def compAction {a b : K.Obj} {T U : Tree K a b} (A : LeafAction T U) :
    ∀ {V : Tree K a b}, LeafAction U V → LeafAction T V := by
  induction A with
  | leaf η =>
    intro V B
    cases B with
    | leaf θ => exact .leaf (K.transPath2 η θ)
  | node A B ihA ihB =>
    intro V F
    cases F with
    | node C D => exact .node (ihA C) (ihB D)

theorem geom_id_action {a b : K.Obj} (T : Tree K a b) :
    classOf (geometricLeafTrack (idAction T))=𝟙 (PObj (geom T)) := by
  induction T with
  | leaf p => simp only [idAction,geometricLeafTrack,K.realized_identity_transport,geom,classOf_refl]
  | node l r hl hr =>
    simp only [idAction,geometricLeafTrack,classOf_hcomp,hl,hr,horizontal_id,geom]

theorem geom_comp_action {a b : K.Obj} {T U V : Tree K a b}
    (A : LeafAction T U) (B : LeafAction U V) :
    classOf (geometricLeafTrack (compAction A B)) =
      classOf (geometricLeafTrack A) ≫ classOf (geometricLeafTrack B) := by
  induction A with
  | leaf η =>
    cases B with
    | leaf θ =>
      change classOf (K.realizedPath2 (K.transPath2 η θ)) =
        classOf (K.realizedPath2 η) ≫ classOf (K.realizedPath2 θ)
      rw [←(classOf_eq_iff _ _).mpr (K.realized_vertical_transport η θ),classOf_trans]
  | node A₀ A₁ ihA₀ ihA₁ =>
    cases B with
    | node B₀ B₁ =>
      change classOf ((geometricLeafTrack (compAction A₀ B₀)).hcomp
        (geometricLeafTrack (compAction A₁ B₁))) =
        classOf ((geometricLeafTrack A₀).hcomp (geometricLeafTrack A₁)) ≫
          classOf ((geometricLeafTrack B₀).hcomp (geometricLeafTrack B₁))
      rw [classOf_hcomp,classOf_hcomp,classOf_hcomp,ihA₀,ihA₁,horizontal_comp]

theorem timed_id_action {a b : K.Obj} (T : Tree K a b) :
    classOf (equalDurationLeafTrack (idAction T))=𝟙 (PObj (referencePath T)) := by
  apply (cancel_mono (classOf (referenceTrack T))).mp
  rw [equal_duration_geometric_leaf_naturality,geom_id_action,Category.id_comp,Category.comp_id]

theorem timed_comp_action {a b : K.Obj} {T U V : Tree K a b} (A : LeafAction T U) (B : LeafAction U V) :
    classOf (equalDurationLeafTrack (compAction A B)) =
      classOf (equalDurationLeafTrack A) ≫ classOf (equalDurationLeafTrack B) := by
  apply (cancel_mono (classOf (referenceTrack V))).mp
  rw [equal_duration_geometric_leaf_naturality,geom_comp_action,Category.assoc,
    equal_duration_geometric_leaf_naturality B,←Category.assoc (classOf (equalDurationLeafTrack A))
      (classOf (referenceTrack U)),equal_duration_geometric_leaf_naturality A,Category.assoc]

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
