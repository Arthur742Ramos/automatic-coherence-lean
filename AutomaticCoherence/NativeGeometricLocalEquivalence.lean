module

public import AutomaticCoherence.NativeSingularIntervalClassFullness
public import AutomaticCoherence.NativeGeometricLocalFunctor
public import Mathlib

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrackClasses

variable (K : KanComplex)

/-- Every actual topological path between the specified original
native vertices is isomorphic to an object in the image of the
already-constructed geometric local comparison functor. -/
theorem KanComplex.geometricLocalFunctor_essSurj (a b : K.Obj) :
    letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
    (K.geometricLocalFunctor a b).EssSurj := by
  letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
  change (K.geometricLocalFunctor a b).EssSurj
  constructor
  intro z
  obtain ⟨p,⟨H⟩⟩ := K.realizedEdge_class_full z.as
  refine ⟨p,⟨?_⟩⟩
  exact @asIso _ _ _ _ (classOf H.symm : PObj (K.realizedEdge p) ⟶ z) (IsIso.of_groupoid _)

/-- The actual §3.3 geometric local functor is an equivalence. This
works for the two fixed native endpoints without requiring strict
inverse choices or assuming a general mapping-space comparison. -/
noncomputable def KanComplex.geometricLocalEquivalence (a b : K.Obj) :
    @CategoryTheory.Equivalence (K.PathSpace a b)
      (FundamentalGroupoid (Path (K.toSimplicialSet.realizedVertex a) (K.toSimplicialSet.realizedVertex b)))
      (localGroupoid K a b).toCategory _ := by
  letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
  let F := K.geometricLocalFunctor a b
  letI : F.IsEquivalence := {
    faithful := (K.geometricLocalFunctor_fullyFaithful a b).faithful
    full := (K.geometricLocalFunctor_fullyFaithful a b).full
    essSurj := K.geometricLocalFunctor_essSurj a b
  }
  exact F.asEquivalence

@[simp] theorem KanComplex.geometricLocalEquivalence_functor (a b : K.Obj) :
    letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
    (K.geometricLocalEquivalence a b).functor=K.geometricLocalFunctor a b := rfl

end HigherLambdaModel.Lambda.ExtensionalKan
