module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.PinchedKan

@[expose] public section

/-! Compatibility of the repository's selected vertical representatives with
the ordinary chosen path composition in the native pinched mapping space.
Comparison is by exact simplicial homotopy, not uniqueness of fillers. -/

namespace HigherLambdaModel.Lambda.ExtensionalKan.Pinched

private theorem path_ext {K : KanComplex} {a b : K.Obj}
    {p q : K.PathSpace a b} (h : p.simplex = q.simplex) : p = q := by
  cases p; cases q; cases h; rfl

@[simp] theorem edge_refl (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) :
    edge K (K.reflPath2 p) = (kan K a b).reflPath (vertex K p) := by
  apply path_ext
  apply Subtype.ext
  change (K.reflPath2 p).simplex = ((kan K a b).reflPath (vertex K p)).simplex.val
  exact (reflEdge_val K p).symm

/-- The actual tetrahedron filled by vertical composition in the repository
drops its constant zeroth face and becomes the stated geometric-free triangle
in the pinched mapping space. -/
def transTriangle (K : KanComplex) {a b : K.Obj} {p q r : K.PathSpace a b}
    (η : K.Path2 p q) (θ : K.Path2 q r) :
    (kan K a b).Triangle (edge K η) (edge K (K.transPath2 η θ)) (edge K θ) := by
  let τ := K.transFillerTetrahedron η θ
  have h : firstVertex K.toSimplicialSet 3 τ.simplex = a := by
    rw [←firstVertex_face K.toSimplicialSet 2 τ.simplex (i:=3) (by omega) (by omega), τ.face3]
    exact (edge K η).simplex.property.1
  let cell : Cell K.toSimplicialSet a b 2 :=
    ⟨τ.simplex, h, τ.face0.trans (constant_two_eq_reflPath2 K b).symm⟩
  refine ⟨cell, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 1 0 cell).val = θ.simplex
    rw [face_val _ _ _ _ _ _ (by omega)]
    exact τ.face1
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 1 1 cell).val = (K.transPath2 η θ).simplex
    rw [face_val _ _ _ _ _ _ (by omega)]
    exact τ.face2
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 1 2 cell).val = η.simplex
    rw [face_val _ _ _ _ _ _ (by omega)]
    exact τ.face3

/-- Both choices of composition agree up to a single ordinary homotopy in
the actual pinched Kan complex, with fixed source and target. -/
def transComparison (K : KanComplex) {a b : K.Obj} {p q r : K.PathSpace a b}
    (η : K.Path2 p q) (θ : K.Path2 q r) :
    (kan K a b).Path2 (edge K (K.transPath2 η θ))
      ((kan K a b).compPath (edge K η) (edge K θ)) :=
  (kan K a b).trianglePath2 (transTriangle K η θ)
    ((kan K a b).compTriangle (edge K η) (edge K θ))

end HigherLambdaModel.Lambda.ExtensionalKan.Pinched
