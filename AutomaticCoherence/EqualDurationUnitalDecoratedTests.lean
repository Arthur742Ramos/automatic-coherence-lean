module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalDecorated

@[expose] public section

/-!
# Tests for combined unital decorated routes

* formal units interleaved with several nontrivial leaf actions, with structural steps
  before and after the actions;
* a negative comparison case: inserting a leaf 2-cell `H` between formal units gives a
  decorated route joined to the purely structural one iff `H` is itself joined to the
  selected identity, so any `H` with nontrivial track class gives no `Path3`;
* the formal unit is not the labelled degenerate edge;
* empty words.
-/

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Tests
open GeometricTrack GeometricTrackClasses Unital
noncomputable section
variable {K : KanComplex}

/-! ### Faithfulness of whiskering by the identity class of a constant path -/

theorem horizontal_left_unit_injective {X : Type*} [TopologicalSpace X] {a b : X}
    {p q : Path a b} {h k : PObj p ⟶ PObj q}
    (e : horizontal (𝟙 (PObj (Path.refl a))) h = horizontal (𝟙 (PObj (Path.refl a))) k) :
    h = k := by
  have sh := left_unit_shift (rfl : Path.refl a = Path.refl a) h
  have sk := left_unit_shift (rfl : Path.refl a = Path.refl a) k
  rw [eqToHom_refl] at sh sk
  rw [e, sk] at sh
  exact ((cancel_epi _).mp sh).symm

theorem horizontal_right_unit_injective {X : Type*} [TopologicalSpace X] {a b : X}
    {p q : Path a b} {h k : PObj p ⟶ PObj q}
    (e : horizontal h (𝟙 (PObj (Path.refl b))) = horizontal k (𝟙 (PObj (Path.refl b)))) :
    h = k := by
  have sh := right_unit_shift (rfl : Path.refl b = Path.refl b) h
  have sk := right_unit_shift (rfl : Path.refl b = Path.refl b) k
  rw [eqToHom_refl] at sh sk
  rw [e, sk] at sh
  exact ((cancel_epi _).mp sh).symm

/-! ### Units interleaved with several nontrivial leaf actions -/

section Interleaved
variable {a b c : K.Obj} {p p' : K.PathSpace a b} {q q' : K.PathSpace b c}
  (H : K.Path2 p p') (G : K.Path2 q q')

/-- `p · (1 · (q · 1))`: two labelled leaves with formal units interleaved. -/
abbrev word (p : K.PathSpace a b) (q : K.PathSpace b c) : Expr K a c :=
  .node (.leaf p) (.node .unit (.node (.leaf q) .unit))

/-- The structural route deleting both formal units. -/
abbrev strip (p : K.PathSpace a b) (q : K.PathSpace b c) :
    Route (word p q) (.node (.leaf p) (.leaf q)) :=
  .right (.leaf p) (.trans (.unitL _) (.unitR (.leaf q)))

/-- The two nontrivial actions performed simultaneously at their leaves, units fixed. -/
abbrev both : Action (word p q) (word p' q') :=
  .node (.leaf H) (.node .unit (.node (.leaf G) .unit))

/-- Actions first, then the units are removed. -/
abbrev actionsFirst : Decorated (word p q) (.node (.leaf p') (.leaf q')) :=
  .trans (.leaves (both H G)) (.structural (strip p' q'))

/-- A reassociation round trip inserting and deleting a formal unit. -/
abbrev roundTrip (p' : K.PathSpace a b) (q : K.PathSpace b c) :
    Route (Expr.node (.leaf p') (.leaf q)) (.node (.leaf p') (.leaf q)) :=
  .trans (.right (.leaf p') (.symm (.unitR (.leaf q)))) (.right (.leaf p') (.unitR (.leaf q)))

/-- Units removed first, then the actions, performed one after the other with a
reassociation round trip in between. -/
abbrev unitsFirst : Decorated (word p q) (.node (.leaf p') (.leaf q')) :=
  .trans (.structural (strip p q))
    (.trans (.leaves (.node (.leaf H) (.leaf (K.reflPath2 q))))
      (.trans (.structural (roundTrip p' q))
        (.leaves (.node (.leaf (K.reflPath2 p')) (.leaf G)))))

/-- Positive test: the two schedules are joined by a single native `Path3`. -/
theorem interleaved_path3 :
    Nonempty (K.Path3 (selectedDecorated (actionsFirst H G)) (selectedDecorated (unitsFirst H G))) := by
  apply (decorated_classification _ _).mpr
  have m : classOf (uniformLeaf (both H G)) ≫ uCast (strip p' q') =
      uCast (strip p q) ≫ classOf (uniformLeaf (Action.node (.leaf H) (.leaf G))) :=
    uniform_matched (MatchedRoute.right (.leaf H)
      (.trans (.unitL (.node (.leaf G) .unit)) (.unitR (.leaf G))))
  have g : classOf (geomAction (compAction (Action.node (.leaf H) (.leaf (K.reflPath2 q)))
      (Action.node (.leaf (K.reflPath2 p')) (.leaf G)))) =
      classOf (geomAction (Action.node (.leaf H) (.leaf G))) := by
    change classOf ((K.realizedPath2 (K.transPath2 H (K.reflPath2 p'))).hcomp
        (K.realizedPath2 (K.transPath2 (K.reflPath2 q) G))) =
      classOf ((K.realizedPath2 H).hcomp (K.realizedPath2 G))
    rw [classOf_hcomp, classOf_hcomp, ConstructorEquations.vertical, ConstructorEquations.vertical,
      ConstructorEquations.identity, ConstructorEquations.identity, Category.comp_id,
      Category.id_comp]
  have c : classOf (uniformLeaf (Action.node (.leaf H) (.leaf (K.reflPath2 q)))) ≫
      classOf (uniformLeaf (Action.node (.leaf (K.reflPath2 p')) (.leaf G))) =
      classOf (uniformLeaf (Action.node (.leaf H) (.leaf G))) := by
    rw [← uniform_comp_action, uniform_leaf_class, uniform_leaf_class, g]
  change classOf (uniformLeaf (both H G)) ≫ uCast (strip p' q') =
    uCast (strip p q) ≫ (classOf (uniformLeaf (Action.node (.leaf H) (.leaf (K.reflPath2 q)))) ≫
      (uCast (roundTrip p' q) ≫
        classOf (uniformLeaf (Action.node (.leaf (K.reflPath2 p')) (.leaf G)))))
  rw [m, uCast_unique (roundTrip p' q) (.id _), uCast_id, Category.id_comp, c]

end Interleaved

/-! ### Negative comparison case -/

section Negative
variable {a b : K.Obj} {p : K.PathSpace a b} (H : K.Path2 p p)

/-- `1 · (p · 1)`. -/
abbrev padded (p : K.PathSpace a b) : Expr K a b := .node .unit (.node (.leaf p) .unit)

abbrev unpad (p : K.PathSpace a b) : Route (padded p) (.leaf p) :=
  .trans (.unitL _) (.unitR (.leaf p))

/-- The loop `H` inserted between formal units, then the units removed. -/
abbrev withLoop : Decorated (padded p) (.leaf p) :=
  .trans (.leaves (.node .unit (.node (.leaf H) .unit))) (.structural (unpad p))

/-- Only the units removed. -/
abbrev withoutLoop (p : K.PathSpace a b) : Decorated (padded p) (.leaf p) :=
  .structural (unpad p)

/-- The decorated route with the loop is joined to the structural one exactly when the
loop is joined to the selected identity 2-cell. -/
theorem loop_comparison :
    Nonempty (K.Path3 (selectedDecorated (withLoop H)) (selectedDecorated (withoutLoop p))) ↔
      Nonempty (K.Path3 H (K.reflPath2 p)) := by
  have g : classOf (geomAction (Action.node .unit (.node (.leaf H) .unit))) =
      horizontal (𝟙 (PObj (Path.refl (K.realizedVertex a))))
        (horizontal (classOf (K.realizedPath2 H)) (𝟙 (PObj (Path.refl (K.realizedVertex b))))) := by
    change classOf ((Path.Homotopy.refl (Path.refl (K.realizedVertex a))).hcomp
      ((K.realizedPath2 H).hcomp (Path.Homotopy.refl (Path.refl (K.realizedVertex b))))) = _
    rw [classOf_hcomp, classOf_hcomp, classOf_refl, classOf_refl]
  have hid : horizontal (𝟙 (PObj (Path.refl (K.realizedVertex a))))
      (horizontal (𝟙 (PObj (K.realizedEdge p))) (𝟙 (PObj (Path.refl (K.realizedVertex b))))) =
      𝟙 _ := by
    rw [horizontal_id, horizontal_id]
  rw [decorated_classification, ConstructorEquations.path3_iff_class,
    ConstructorEquations.identity]
  change classOf (uniformLeaf (.node .unit (.node (.leaf H) .unit))) ≫ uCast (unpad p) =
    uCast (unpad p) ↔ _
  rw [uniform_leaf_class, g]
  constructor
  · intro e
    have e1 : classOf (referenceTrack (padded p)) ≫
        horizontal (𝟙 (PObj (Path.refl (K.realizedVertex a))))
          (horizontal (classOf (K.realizedPath2 H)) (𝟙 (PObj (Path.refl (K.realizedVertex b))))) ≫
        Groupoid.inv (classOf (referenceTrack (padded p))) = 𝟙 _ :=
      (cancel_mono (uCast (unpad p))).mp (e.trans (Category.id_comp _).symm)
    have e2 : classOf (referenceTrack (padded p)) ≫
        horizontal (𝟙 (PObj (Path.refl (K.realizedVertex a))))
          (horizontal (classOf (K.realizedPath2 H)) (𝟙 (PObj (Path.refl (K.realizedVertex b))))) =
        classOf (referenceTrack (padded p)) ≫ 𝟙 _ := by
      rw [Category.comp_id]
      apply (cancel_mono (Groupoid.inv (classOf (referenceTrack (padded p))))).mp
      exact (Category.assoc _ _ _).trans (e1.trans (Groupoid.comp_inv _).symm)
    exact horizontal_right_unit_injective
      (horizontal_left_unit_injective (((cancel_epi _).mp e2).trans hid.symm))
  · intro e
    rw [e, hid]
    erw [Category.id_comp, Groupoid.comp_inv, Category.id_comp]

/-- Hence a loop with nontrivial track class gives decorated routes with no `Path3`. -/
theorem loop_no_path3 (hH : classOf (K.realizedPath2 H) ≠ 𝟙 _) :
    IsEmpty (K.Path3 (selectedDecorated (withLoop H)) (selectedDecorated (withoutLoop p))) := by
  rw [← not_nonempty_iff, loop_comparison, ConstructorEquations.path3_iff_class,
    ConstructorEquations.identity]
  exact hH

end Negative

/-! ### Formal units and empty words -/

example (a : K.Obj) : IsEmpty (Decorated (Expr.unit (K := K) (a := a)) (.leaf (K.reflPath a))) :=
  unit_ne_degenerate_leaf a

/-- Arbitrary decorated routes on the empty word `(1 · 1) · 1` to the empty word `1`. -/
example (a : K.Obj) (D E : Decorated (Expr.node (.node .unit .unit) .unit) (Expr.unit (K := K) (a := a))) :
    Nonempty (K.Path3 (selectedDecorated D) (selectedDecorated E)) :=
  empty_word_coherent rfl D E

/-- On the labelled degenerate edge, by contrast, a leaf action carries an arbitrary
native 2-cell and is classified by it. -/
example (a : K.Obj) (H : K.Path2 (K.reflPath a) (K.reflPath a)) :
    Nonempty (K.Path3 (selectedDecorated (Decorated.leaves (K := K) (.leaf H)))
        (selectedDecorated (Decorated.leaves (K := K) (.leaf (K.reflPath2 (K.reflPath a)))))) ↔
      Nonempty (K.Path3 H (K.reflPath2 (K.reflPath a))) :=
  Iff.rfl

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital.Tests
