module

public import Mathlib
public import AutomaticCoherence.RegularFlagFatOrdinary

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

abbrev FullSecondFlagNerve (X : SSet.{u}) := FirstFlagNerve (FirstFlagNerve X)
abbrev RegularSecondFlagNerve (X : SSet.{u}) := CategoryTheory.nerve (RegularFlagFace X)

/-- The actual full second-stage vertex subcomplex on regular
first-stage simplex labels. -/
def regularSecondFlagSubcomplex (X : SSet.{u}) : (FullSecondFlagNerve X).Subcomplex where
  obj a := {F | ∀ i : Fin (a.unop.len+1), IsRegularFlagCarrier X (F.obj i)}
  map f := by
    intro F h i
    exact h (f.unop.toOrderHom i)

private noncomputable def liftRegularSecondFlag (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (MonicCarrier (FirstFlagNerve X)) n)
    (h : ∀ i : Fin (n+1), IsRegularFlagCarrier X (F.obj i)) :
    ComposableArrows (RegularFlagFace X) n where
  obj i := ⟨F.obj i,h i⟩
  map f := homOfLE ⟨F.map f⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem liftRegularSecondFlag_comp_inclusion (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (MonicCarrier (FirstFlagNerve X)) n)
    (h : ∀ i : Fin (n+1), IsRegularFlagCarrier X (F.obj i)) :
    liftRegularSecondFlag X F h ⋙ X.regularFlagFaceInclusion=F := by
  let A := liftRegularSecondFlag X F h ⋙ X.regularFlagFaceInclusion
  have obj (i : Fin (n+1)) : A.obj i=F.obj i := rfl
  let s : A ≅ F := NatIso.ofComponents (fun i => eqToIso (obj i))
    (fun {a b} _ => unique_monicArrow_to_regularFlag X _ _ (h b))
  exact Functor.ext_of_iso s obj

private theorem liftRegularSecondFlag_inclusion_comp (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (RegularFlagFace X) n) :
    liftRegularSecondFlag X (F ⋙ X.regularFlagFaceInclusion) (fun i => (F.obj i).property)=F := by
  let A := liftRegularSecondFlag X (F ⋙ X.regularFlagFaceInclusion) (fun i => (F.obj i).property)
  have obj (i : Fin (n+1)) : A.obj i=F.obj i := rfl
  let s : A ≅ F := NatIso.ofComponents (fun i => eqToIso (obj i)) (fun _ => Subsingleton.elim _ _)
  exact Functor.ext_of_iso s obj

private noncomputable def regularSecondFlagDegreeEquiv (X : SSet.{u}) (a : SimplexCategoryᵒᵖ) :
    (RegularSecondFlagNerve X).obj a ≃ (X.regularSecondFlagSubcomplex).toSSet.obj a where
  toFun F := ⟨F ⋙ X.regularFlagFaceInclusion,fun i => (F.obj i).property⟩
  invFun F := liftRegularSecondFlag X F.val F.property
  left_inv := liftRegularSecondFlag_inclusion_comp X
  right_inv F := Subtype.ext (liftRegularSecondFlag_comp_inclusion X F.val F.property)

/-- The genuine second order complex is concretely that full subcomplex,
not the whole fat second occurrence nerve with its degenerate labels. -/
noncomputable def regularSecondFlagNerveIso (X : SSet.{u}) :
    RegularSecondFlagNerve X ≅ (X.regularSecondFlagSubcomplex).toSSet :=
  NatIso.ofComponents (fun a => (regularSecondFlagDegreeEquiv X a).toIso)
    (by intro a b f; funext F; apply Subtype.ext; rfl)

theorem regularSecondFlagSubcomplex_regularTerminal_iff (X : SSet.{u}) {n : Nat}
    (F : (FullSecondFlagNerve X).obj (op (mk n))) :
    F ∈ X.regularSecondFlagSubcomplex.obj (op (mk n)) ↔
      IsRegularFlagCarrier X (F.obj (Fin.last n)) := by
  constructor
  · exact fun H => H _
  · intro H i
    exact X.isRegularFlagCarrier_closed (F.map (homOfLE (Fin.le_last i))) H

end SSet
