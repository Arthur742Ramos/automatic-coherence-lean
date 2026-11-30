module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.PinchedComposition
public import AutomaticCoherence.HigherLambdaModel.Lambda.VerticalClasses

@[expose] public section

/-! Ordinary native edge-homotopy classes, and their exact comparison with
the repository's vertical 2-cell classes for the native pinched Kan complex.
No geometric realization is used. -/

namespace HigherLambdaModel.Lambda.ExtensionalKan
namespace NativePathClasses

def relation (K : KanComplex) {a b : K.Obj} (p q : K.PathSpace a b) : Prop :=
  Nonempty (K.Path2 p q)

def relationSetoid (K : KanComplex) (a b : K.Obj) : Setoid (K.PathSpace a b) where
  r := relation K
  iseqv := {
    refl := fun p => ⟨K.reflPath2 p⟩
    symm := fun ⟨h⟩ => ⟨K.symmPath2 h⟩
    trans := fun ⟨h⟩ ⟨g⟩ => ⟨K.transPath2 h g⟩
  }

def Hom (K : KanComplex) (a b : K.Obj) := Quotient (relationSetoid K a b)

def ofPath (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) : Hom K a b :=
  Quotient.mk _ p

theorem equal_iff_path2 (K : KanComplex) {a b : K.Obj} (p q : K.PathSpace a b) :
    ofPath K p = ofPath K q ↔ Nonempty (K.Path2 p q) :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (relationSetoid K a b) p q h⟩

def identity (K : KanComplex) (a : K.Obj) : Hom K a a := ofPath K (K.reflPath a)

def compose (K : KanComplex) {a b c : K.Obj} (p : Hom K a b) (q : Hom K b c) : Hom K a c :=
  Quotient.liftOn₂ p q (fun f g => ofPath K (K.compPath f g))
    (fun _ g₀ f₁ _ ⟨hf⟩ ⟨hg⟩ => Quotient.sound
      ⟨K.transPath2 (K.whiskerRightPath2 hf g₀) (K.whiskerLeftPath2 f₁ hg)⟩)

theorem assoc (K : KanComplex) {a b c d : K.Obj} (p : Hom K a b) (q : Hom K b c)
    (r : Hom K c d) : compose K (compose K p q) r = compose K p (compose K q r) := by
  refine Quotient.inductionOn₃ p q r ?_
  intro f g h
  exact (equal_iff_path2 K _ _).mpr ⟨K.associatorPath2 f g h⟩

theorem identity_comp (K : KanComplex) {a b : K.Obj} (p : Hom K a b) :
    compose K (identity K a) p = p := by
  refine Quotient.inductionOn p ?_
  intro f
  exact (equal_iff_path2 K _ _).mpr ⟨K.leftUnitorPath2 f⟩

theorem comp_identity (K : KanComplex) {a b : K.Obj} (p : Hom K a b) :
    compose K p (identity K b) = p := by
  refine Quotient.inductionOn p ?_
  intro f
  exact (equal_iff_path2 K _ _).mpr ⟨K.rightUnitorPath2 f⟩

theorem inv_unique (K : KanComplex) {a b : K.Obj} (p : Hom K a b) (q q' : Hom K b a)
    (left : compose K q p = identity K b) (right : compose K p q' = identity K a) : q = q' := by
  calc
    q = compose K q (identity K a) := (comp_identity K q).symm
    _ = compose K q (compose K p q') := by rw [right]
    _ = compose K (compose K q p) q' := (assoc K q p q').symm
    _ = q' := by rw [left, identity_comp]

def inverse (K : KanComplex) {a b : K.Obj} (p : Hom K a b) : Hom K b a :=
  Quotient.liftOn p (fun f => ofPath K (K.invPath f)) (by
    intro f g ⟨h⟩
    have eq := (equal_iff_path2 K f g).mpr ⟨h⟩
    apply inv_unique K (ofPath K f)
    · exact (equal_iff_path2 K _ _).mpr ⟨K.leftInversePath2 f⟩
    · rw [eq]
      exact (equal_iff_path2 K _ _).mpr ⟨K.rightInversePath2 g⟩)

theorem comp_inverse (K : KanComplex) {a b : K.Obj} (p : Hom K a b) :
    compose K p (inverse K p) = identity K a := by
  refine Quotient.inductionOn p ?_
  intro f
  exact (equal_iff_path2 K _ _).mpr ⟨K.rightInversePath2 f⟩

theorem inverse_comp (K : KanComplex) {a b : K.Obj} (p : Hom K a b) :
    compose K (inverse K p) p = identity K b := by
  refine Quotient.inductionOn p ?_
  intro f
  exact (equal_iff_path2 K _ _).mpr ⟨K.leftInversePath2 f⟩

end NativePathClasses

namespace Pinched
open NativePathClasses

def classToPinched (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (h : VerticalClasses.Hom K p q) : NativePathClasses.Hom (kan K a b) (vertex K p) (vertex K q) :=
  Quotient.liftOn h (fun η => ofPath (kan K a b) (edge K η))
    (fun η θ h => (equal_iff_path2 (kan K a b) _ _).mpr ((path3_iff_pinchedPath2 K η θ).mp h))

def classFromPinched (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (h : NativePathClasses.Hom (kan K a b) (vertex K p) (vertex K q)) : VerticalClasses.Hom K p q :=
  Quotient.liftOn h (fun η => VerticalClasses.ofPath2 K (fromEdge K η)) (by
    intro η θ h
    apply (VerticalClasses.equal_iff_path3 K _ _).mpr
    apply (path3_iff_pinchedPath2 K _ _).mpr
    simpa only [edge_fromEdge] using h)

@[simp] theorem from_to_class (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (h : VerticalClasses.Hom K p q) : classFromPinched K (classToPinched K h) = h := by
  refine Quotient.inductionOn h ?_
  intro η
  change VerticalClasses.ofPath2 K (fromEdge K (edge K η)) = _
  rw [fromEdge_edge]; rfl

@[simp] theorem to_from_class (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (h : NativePathClasses.Hom (kan K a b) (vertex K p) (vertex K q)) :
    classToPinched K (classFromPinched K h) = h := by
  refine Quotient.inductionOn h ?_
  intro η
  change ofPath (kan K a b) (edge K (fromEdge K η)) = _
  rw [edge_fromEdge]; rfl

theorem classToPinched_identity (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) :
    classToPinched K (VerticalClasses.identity K p) = identity (kan K a b) (vertex K p) := by
  change ofPath (kan K a b) (edge K (K.reflPath2 p)) = _
  rw [edge_refl]; rfl

theorem classToPinched_compose (K : KanComplex) {a b : K.Obj} {p q r : K.PathSpace a b}
    (η : VerticalClasses.Hom K p q) (θ : VerticalClasses.Hom K q r) :
    classToPinched K (VerticalClasses.compose K η θ) =
      compose (kan K a b) (classToPinched K η) (classToPinched K θ) := by
  refine Quotient.inductionOn₂ η θ ?_
  intro f g
  exact (equal_iff_path2 (kan K a b) _ _).mpr ⟨transComparison K f g⟩

theorem classToPinched_inverse (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η : VerticalClasses.Hom K p q) :
    classToPinched K (VerticalClasses.inverse K η) =
      inverse (kan K a b) (classToPinched K η) := by
  apply inv_unique (kan K a b) (classToPinched K η)
  · rw [←classToPinched_compose, VerticalClasses.inverse_comp, classToPinched_identity]
  · exact comp_inverse _ _

end Pinched
end HigherLambdaModel.Lambda.ExtensionalKan
