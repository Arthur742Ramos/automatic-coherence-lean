module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.HorizontalClasses

@[expose] public section

/-! The selected horizontal recipe is a functor on the native local
Path3-quotient groupoids, without a pentagon or realization assumption. -/

namespace HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses

def whiskerLeft (K : KanComplex) {a b c : K.Obj} (r : K.PathSpace a b)
    {p q : K.PathSpace b c} (θ : Hom K p q) :
    Hom K (K.compPath r p) (K.compPath r q) :=
  Quotient.liftOn θ (fun f => ofPath2 K (K.whiskerLeftPath2 r f))
    (fun f g ⟨h⟩ => Quotient.sound
      ⟨K.tetrahedronFrontPath3 h (K.whiskerLeftTetrahedron r f) (K.whiskerLeftTetrahedron r g)⟩)

def whiskerRight (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (η : Hom K p q) (r : K.PathSpace b c) :
    Hom K (K.compPath p r) (K.compPath q r) :=
  Quotient.liftOn η (fun f => ofPath2 K (K.whiskerRightPath2 f r))
    (fun _ _ ⟨h⟩ => Quotient.sound ⟨K.whiskerRightCongr h r⟩)

theorem horizontal_eq_whiskers (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} {r s : K.PathSpace b c} (η : Hom K p q) (θ : Hom K r s) :
    horizontal K η θ = compose K (whiskerRight K η r) (whiskerLeft K q θ) := by
  refine Quotient.inductionOn₂ η θ ?_
  intros; rfl

theorem whiskerLeft_compose (K : KanComplex) {a b c : K.Obj} (r : K.PathSpace a b)
    {p q s : K.PathSpace b c} (η : Hom K p q) (θ : Hom K q s) :
    whiskerLeft K r (compose K η θ) = compose K (whiskerLeft K r η) (whiskerLeft K r θ) := by
  refine Quotient.inductionOn₂ η θ ?_
  intro f g
  exact (equal_iff_path3 K _ _).mpr ⟨K.whiskerLeftTransPath3 r f g⟩

theorem whiskerRight_compose (K : KanComplex) {a b c : K.Obj}
    {p q s : K.PathSpace a b} (η : Hom K p q) (θ : Hom K q s) (r : K.PathSpace b c) :
    whiskerRight K (compose K η θ) r = compose K (whiskerRight K η r) (whiskerRight K θ r) := by
  refine Quotient.inductionOn₂ η θ ?_
  intro f g
  exact (equal_iff_path3 K _ _).mpr ⟨K.whiskerRightTransPath3 f g r⟩

theorem whiskerLeft_identity (K : KanComplex) {a b c : K.Obj}
    (r : K.PathSpace a b) (p : K.PathSpace b c) :
    whiskerLeft K r (identity K p) = identity K (K.compPath r p) :=
  (equal_iff_path3 K _ _).mpr
    ⟨K.tetrahedronPath3 (K.whiskerLeftTetrahedron r (K.reflPath2 p))
      (K.reflTriangleTetrahedron (K.compTriangle r p))⟩

theorem whiskerRight_identity (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (r : K.PathSpace b c) :
    whiskerRight K (identity K p) r = identity K (K.compPath p r) :=
  (equal_iff_path3 K _ _).mpr ⟨K.whiskerRightReflPath3 p r⟩

theorem whisker_interchange (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} {r s : K.PathSpace b c} (η : Hom K p q) (θ : Hom K r s) :
    compose K (whiskerRight K η r) (whiskerLeft K q θ) =
      compose K (whiskerLeft K p θ) (whiskerRight K η s) := by
  refine Quotient.inductionOn₂ η θ ?_
  intro f g
  exact (equal_iff_path3 K _ _).mpr ⟨K.interchangePrimePath3 f g⟩

theorem horizontal_identity (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (r : K.PathSpace b c) :
    horizontal K (identity K p) (identity K r) = identity K (K.compPath p r) := by
  rw [horizontal_eq_whiskers, whiskerLeft_identity, whiskerRight_identity, identity_comp]

theorem horizontal_compose (K : KanComplex) {a b c : K.Obj}
    {p q w : K.PathSpace a b} {r s v : K.PathSpace b c}
    (f : Hom K p q) (g : Hom K q w) (h : Hom K r s) (i : Hom K s v) :
    horizontal K (compose K f g) (compose K h i) =
      compose K (horizontal K f h) (horizontal K g i) := by
  simp only [horizontal_eq_whiskers, whiskerLeft_compose, whiskerRight_compose]
  calc
    _ = compose K (whiskerRight K f r)
          (compose K (compose K (whiskerRight K g r) (whiskerLeft K w h))
            (whiskerLeft K w i)) := by
          rw [assoc, assoc K (whiskerRight K g r)]
    _ = compose K (whiskerRight K f r)
          (compose K (compose K (whiskerLeft K q h) (whiskerRight K g s))
            (whiskerLeft K w i)) := by
          rw [whisker_interchange K g h]
    _ = _ := by rw [assoc, assoc]

end HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses
