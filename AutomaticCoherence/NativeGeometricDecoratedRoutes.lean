module

public import Mathlib
public import AutomaticCoherence.NativeGeometricLeafAction

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
open GeometricTrackClasses
variable {K : KanComplex}

/-- Decorated finite syntax: arbitrary genuine leaf tracks may be
interspersed with arbitrary nested structural reassociation. -/
inductive Decorated : ∀ {a b : K.Obj}, Tree K a b → Tree K a b → Type
  | structural {a b} {T U : Tree K a b} : Route T U → Decorated T U
  | insert {a b} {T U : Tree K a b} : LeafAction T U → Decorated T U
  | trans {a b} {T U V : Tree K a b} : Decorated T U → Decorated U V → Decorated T V

def evalDecorated (F : NewFillers K) :
    ∀ {a b : K.Obj} {T U : Tree K a b}, Decorated T U → K.Path2 (eval F T) (eval F U)
  | _,_,_,_,.structural R => chosenRoute F R
  | _,_,_,_,.insert A => leafAction F A
  | _,_,_,_,.trans D E => F.path2Back (F.model.transPath2
    (F.path2 (evalDecorated F D)) (F.path2 (evalDecorated F E)))

noncomputable def ambientDecorated :
    ∀ {a b : K.Obj} {T U : Tree K a b}, Decorated T U → (PObj (geom T) ⟶ PObj (geom U))
  | _,_,_,_,.structural R => ambientRoute R
  | _,_,_,_,.insert A => classOf (geometricLeafTrack A)
  | _,_,_,_,.trans D E => ambientDecorated D ≫ ambientDecorated E

theorem decorated_transport (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b}
    (D : Decorated T U) :
    v F T ≫ classOf (K.realizedPath2 (evalDecorated F D))=
      ambientDecorated D ≫ v F U := by
  induction D with
  | structural R => simpa only [evalDecorated,ambientDecorated] using route_transport F R
  | insert A => simpa only [evalDecorated,ambientDecorated] using leaf_action_transport F A
  | trans D E ihD ihE =>
    simp only [evalDecorated,ambientDecorated]
    have e := (classOf_eq_iff _ _).mpr
      (F.model.realized_vertical_transport (F.path2 (evalDecorated F D)) (F.path2 (evalDecorated F E)))
    rw [classOf_trans,realized_path2_same,realized_path2_same] at e
    change _ ≫ classOf (F.model.realizedPath2 (F.model.transPath2
      (F.path2 (evalDecorated F D)) (F.path2 (evalDecorated F E))))=
      (ambientDecorated D ≫ ambientDecorated E) ≫ _
    erw [←e,←Category.assoc,ihD,Category.assoc,ihE,Category.assoc]
    rfl

/-- Exact relative native classification by the actual ambient
decorated class; note that this is not an assertion that arbitrary
insertions agree, nor does it erase the ambient structure in the class. -/
theorem decorated_classification (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b}
    (D E : Decorated T U) :
    Nonempty (K.Path3 (evalDecorated F D) (evalDecorated F E)) ↔
      ambientDecorated D=ambientDecorated E := by
  rw [K.path3_iff_relative_realized_tracks]
  change relation _ _ ↔ _
  rw [←classOf_eq_iff]
  constructor
  · intro h
    apply (cancel_mono (v F U)).mp
    rw [←decorated_transport,←decorated_transport,h]
  · intro h
    apply (cancel_epi (v F T)).mp
    rw [decorated_transport,decorated_transport,h]

end HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
