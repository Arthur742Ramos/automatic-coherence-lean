module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.VerticalClasses

@[expose] public section

/-! Horizontal composition of the fixed Kan representatives descends to exact
Path3 classes. The alternate whiskering order gives the same class. This does
not yet assert the full bicategory coherence axioms or geometric biequivalence. -/

namespace HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses

def horizontal (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} {r s : K.PathSpace b c}
    (α : Hom K p q) (β : Hom K r s) :
    Hom K (K.compPath p r) (K.compPath q s) :=
  Quotient.liftOn₂ α β
    (fun f g => ofPath2 K (K.transPath2 (K.whiskerRightPath2 f r) (K.whiskerLeftPath2 q g)))
    (fun _ g₀ f₁ _ ⟨hf⟩ ⟨hg⟩ => Quotient.sound
      ⟨K.transPath3
        (K.transCongrLeftPath3 (K.whiskerRightCongr hf r) (K.whiskerLeftPath2 q g₀))
        (K.transCongrRightPath3 (K.whiskerRightPath2 f₁ r)
          (K.tetrahedronFrontPath3 hg (K.whiskerLeftTetrahedron q _) (K.whiskerLeftTetrahedron q _)))⟩)

@[simp] theorem horizontal_representatives (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} {r s : K.PathSpace b c}
    (η : K.Path2 p q) (θ : K.Path2 r s) :
    horizontal K (ofPath2 K η) (ofPath2 K θ) =
      ofPath2 K (K.transPath2 (K.whiskerRightPath2 η r) (K.whiskerLeftPath2 q θ)) :=
  rfl

theorem horizontal_other_order (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} {r s : K.PathSpace b c}
    (η : K.Path2 p q) (θ : K.Path2 r s) :
    horizontal K (ofPath2 K η) (ofPath2 K θ) =
      ofPath2 K (K.transPath2 (K.whiskerLeftPath2 p θ) (K.whiskerRightPath2 η s)) :=
  (equal_iff_path3 K _ _).mpr ⟨K.interchangePrimePath3 η θ⟩

/-- The two fixed-recipe unitor/associator routes are equal in the local quotient.
This is the existing bare simplicial triangle, without geometric reflection. -/
theorem unitor_triangle (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) :
    ofPath2 K (K.transPath2
      (K.associatorPath2 p (K.reflPath b) q)
      (K.whiskerLeftPath2 p (K.leftUnitorPath2 q))) =
    ofPath2 K (K.whiskerRightPath2 (K.rightUnitorPath2 p) q) :=
  (equal_iff_path3 K _ _).mpr ⟨K.trianglePath3 p q⟩

end HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses
