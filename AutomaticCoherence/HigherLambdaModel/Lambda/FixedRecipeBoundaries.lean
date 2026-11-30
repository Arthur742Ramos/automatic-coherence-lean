module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanCore

@[expose] public section

/-!
# Fixed-filler constructor boundaries

The faces here refer to the repository's actual selected operations, rather
than to operations merely constructed to have the same edge endpoints.
The comparison concerns simplicial constructors, not geometric reflection.
-/

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Convert a target-degenerate homotopy into a source-degenerate triangle.
The known faces of the chosen horn are the homotopy and the two degeneracies
of its source edge (faces 0, 1 and 3, respectively). -/
def KanComplex.sourceOrientationOfPath2 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (h : K.Path2 p q) :
    K.Triangle (K.reflPath a) p q := by
  let target := K.reflPath2 p
  let source := K.sourceDegenerateTriangle p
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if i = 0 then h.simplex else if i = 1 then target.simplex else source.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
          omega
        rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact target.face0.trans h.face0.symm
        · exact source.face0.trans h.face2.symm
        · exact source.face1.trans target.face2.symm }
  have h0 : K.face 2 0 (K.fill Λ) = h.simplex :=
    K.fill_spec Λ (i := 0) (by omega) (by omega)
  have h1 : K.face 2 1 (K.fill Λ) = target.simplex :=
    K.fill_spec Λ (i := 1) (by omega) (by omega)
  have h3 : K.face 2 3 (K.fill Λ) = source.simplex :=
    K.fill_spec Λ (i := 3) (by omega) (by omega)
  refine ⟨K.face 2 2 (K.fill Λ), ?_, ?_, ?_⟩
  · calc
      _ = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
        simpa using K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega)
      _ = q.simplex := h0 ▸ h.face1
  · calc
      _ = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
        simpa using K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega)
      _ = p.simplex := h1 ▸ target.face1
  · calc
      _ = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
        symm
        simpa using K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega)
      _ = (K.reflPath a).simplex := h3 ▸ source.face2

/-- The existing left unitor is the paper's triangle comparison, with the
repository's selected composition triangle as its first argument. -/
theorem KanComplex.leftUnitorPath2_eq_fixedRecipe (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) :
    K.leftUnitorPath2 p =
      K.trianglePath2 (K.compTriangle (K.reflPath a) p) (K.sourceDegenerateTriangle p) :=
  rfl

/-- The existing right unitor uses the target-degenerate triangle. -/
theorem KanComplex.rightUnitorPath2_eq_fixedRecipe (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) :
    K.rightUnitorPath2 p =
      K.trianglePath2 (K.compTriangle p (K.reflPath b)) (K.reflPath2 p).toTriangle :=
  rfl

end HigherLambdaModel.Lambda.ExtensionalKan
