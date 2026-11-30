module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanCore

@[expose] public section

/-!
# Vertical 2-cell classes for the fixed Kan recipes

The relation is existence of one exact Path3, not zigzag closure.
This supplies the vertical/local groupoids in the fixed-filler construction.
-/

namespace HigherLambdaModel.Lambda.ExtensionalKan
namespace VerticalClasses

def relation (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α β : K.Path2 p q) : Prop :=
  Nonempty (K.Path3 α β)

def relationSetoid (K : KanComplex) {a b : K.Obj} (p q : K.PathSpace a b) :
    Setoid (K.Path2 p q) where
  r := relation K
  iseqv := {
    refl := fun α => ⟨K.reflPath3 α⟩
    symm := fun ⟨h⟩ => ⟨K.symmPath3 h⟩
    trans := fun ⟨h⟩ ⟨g⟩ => ⟨K.transPath3 h g⟩
  }

def Hom (K : KanComplex) {a b : K.Obj} (p q : K.PathSpace a b) :=
  Quotient (relationSetoid K p q)

def ofPath2 (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α : K.Path2 p q) : Hom K p q :=
  Quotient.mk _ α

theorem equal_iff_path3 (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α β : K.Path2 p q) :
    ofPath2 K α = ofPath2 K β ↔ Nonempty (K.Path3 α β) :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (relationSetoid K p q) α β h⟩

def identity (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) : Hom K p p :=
  ofPath2 K (K.reflPath2 p)

def compose (K : KanComplex) {a b : K.Obj} {p q r : K.PathSpace a b}
    (α : Hom K p q) (β : Hom K q r) : Hom K p r :=
  Quotient.liftOn₂ α β (fun f g => ofPath2 K (K.transPath2 f g))
    (fun _ g₀ f₁ _ ⟨hf⟩ ⟨hg⟩ => Quotient.sound
      ⟨K.transPath3 (K.transCongrLeftPath3 hf g₀) (K.transCongrRightPath3 f₁ hg)⟩)

def inverse (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α : Hom K p q) : Hom K q p :=
  Quotient.liftOn α (fun f => ofPath2 K (K.symmPath2 f))
    (fun _ _ ⟨h⟩ => Quotient.sound ⟨K.symmCongrPath3 h⟩)

@[simp] theorem compose_representatives (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r) :
    compose K (ofPath2 K α) (ofPath2 K β) = ofPath2 K (K.transPath2 α β) :=
  rfl

@[simp] theorem inverse_representative (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) :
    inverse K (ofPath2 K α) = ofPath2 K (K.symmPath2 α) :=
  rfl

theorem assoc (K : KanComplex) {a b : K.Obj} {p q r s : K.PathSpace a b}
    (α : Hom K p q) (β : Hom K q r) (γ : Hom K r s) :
    compose K (compose K α β) γ = compose K α (compose K β γ) := by
  refine Quotient.inductionOn₃ α β γ ?_
  intro f g h
  exact Quotient.sound ⟨K.transAssocPath3 f g h⟩

theorem identity_comp (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α : Hom K p q) : compose K (identity K p) α = α := by
  refine Quotient.inductionOn α ?_
  intro f
  exact Quotient.sound ⟨K.transReflLeftPath3 f⟩

theorem comp_identity (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α : Hom K p q) : compose K α (identity K q) = α := by
  refine Quotient.inductionOn α ?_
  intro f
  exact Quotient.sound ⟨K.transReflRightPath3 f⟩

theorem comp_inverse (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α : Hom K p q) : compose K α (inverse K α) = identity K p := by
  refine Quotient.inductionOn α ?_
  intro f
  exact Quotient.sound ⟨K.transRightCancelPath3 f⟩

theorem inverse_comp (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (α : Hom K p q) : compose K (inverse K α) α = identity K q := by
  refine Quotient.inductionOn α ?_
  intro f
  exact Quotient.sound ⟨K.transLeftCancelPath3 f⟩

end VerticalClasses
end HigherLambdaModel.Lambda.ExtensionalKan
