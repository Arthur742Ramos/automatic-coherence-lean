module

public import Mathlib
public import AutomaticCoherence.NativeMixedRaw

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Compose two actual triangle comparisons with the same fixed right
edge. The two comparison cells need not have been chosen canonically. -/
def KanComplex.composeTrianglePrisms (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b} {l m n : K.PathSpace a c}
    {q : K.PathSpace b c} {τ₁ : K.Triangle p l q} {τ₂ : K.Triangle p m q}
    {τ₃ : K.Triangle p n q} {f : K.Path2 l m} {g : K.Path2 m n}
    (H₁ : K.Tetrahedron (K.reflPath2 q).toTriangle f.toTriangle τ₂ τ₁)
    (H₂ : K.Tetrahedron (K.reflPath2 q).toTriangle g.toTriangle τ₃ τ₂) :
    K.Tetrahedron (K.reflPath2 q).toTriangle (K.transPath2 f g).toTriangle τ₃ τ₁ := by
  let ε := K.reflTriangleTetrahedron ((K.reflPath2 q).toTriangle)
  let ω₁ :=
    K.transFillerTetrahedron
      f
      g
  let ω₂ := H₂
  let κ := H₁
  let Λ : Horn K.toSimplicialSet 3 3 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₁.simplex
        else if h2 : i = 2 then ω₂.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face0.symm
        · rcases hrest with h02 | hrest
          · rcases h02 with ⟨rfl, rfl⟩
            simpa using ω₂.face0.trans ε.face1.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h12 | hrest
              · rcases h12 with ⟨rfl, rfl⟩
                simpa using ω₂.face1.trans ω₁.face1.symm
              · rcases hrest with h14 | h24
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω₁.face3.symm
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using κ.face2.trans ω₂.face3.symm }
  refine
    { simplex := K.face 3 3 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 0 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ε.simplex := by rw [h0]
      _ = (K.reflPath2 q).toTriangle.simplex := ε.face2
  · have h1 : K.face 3 1 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₁.simplex := by rw [h1]
      _ = (K.transPath2 f g).toTriangle.simplex := ω₁.face2
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 2 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h2]
      _ = τ₃.simplex := ω₂.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 3 (K.fill Λ))
          = K.face 2 3 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 3) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 κ.simplex := by rw [h4]
      _ = τ₁.simplex := κ.face3


/-- Duplicate the first vertex of an actual 2-simplex. -/
def KanComplex.duplicateTriangleFirst (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m : K.PathSpace a c} {q : K.PathSpace b c} (T : K.Triangle p m q) :
    K.Tetrahedron T T (K.sourceDegenerateTriangle m) (K.sourceDegenerateTriangle p) := by
  refine ⟨K.degen 2 0 T.simplex,?_,?_,?_,?_⟩
  · exact K.face_degen_eq 1 T.simplex (i:=0) (by omega)
  · exact K.face_degen_succ 1 T.simplex (i:=0) (by omega)
  · rw [K.face_degen_gt 1 T.simplex (i:=2) (j:=0) (by omega) (by omega),T.face1]
    rfl
  · rw [K.face_degen_gt 1 T.simplex (i:=3) (j:=0) (by omega) (by omega),T.face2]
    rfl

/-- Duplicate a triangle's middle vertex, leaving its original edges visible. -/
def KanComplex.duplicateTriangleMiddle (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m : K.PathSpace a c} {q : K.PathSpace b c} (T : K.Triangle p m q) :
    K.Tetrahedron (K.sourceDegenerateTriangle q) T T (K.reflPath2 p).toTriangle := by
  refine ⟨K.degen 2 1 T.simplex,?_,?_,?_,?_⟩
  · rw [K.face_degen_lt 1 T.simplex (i:=0) (j:=1) (by omega) (by omega),T.face0]
    rfl
  · exact K.face_degen_eq 1 T.simplex (i:=1) (by omega)
  · exact K.face_degen_succ 1 T.simplex (i:=1) (by omega)
  · rw [K.face_degen_gt 1 T.simplex (i:=3) (j:=1) (by omega) (by omega),T.face2]
    rfl

/-- Perform the associator's first horn step on an arbitrary incoming
triangle, instead of insisting that it be the selected composition
triangle. All three given faces remain literal. -/
def KanComplex.assocIncomingTriangle (K : KanComplex) {a b c d : K.Obj}
    {p : K.PathSpace a b} {m : K.PathSpace a c} {q : K.PathSpace b c}
    (T : K.Triangle p m q) (r : K.PathSpace c d) :
    Σ L : K.Triangle p (K.compPath m r) (K.compPath q r),
      K.Tetrahedron (K.compTriangle q r) (K.compTriangle m r) L T := by
  let f (i : Nat) := if i=0 then (K.compTriangle q r).simplex
    else if i=1 then (K.compTriangle m r).simplex else T.simplex
  let H : Horn K.toSimplicialSet 2 2 :=
    ⟨by omega,fun i _ => f i,by
      intro i j hi hj hmi hmj hlt
      have cases : (i=0 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=3) := by omega
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simpa [f] using (K.compTriangle m r).face0.trans (K.compTriangle q r).face0.symm
      · simpa [f] using T.face0.trans (K.compTriangle q r).face2.symm
      · simpa [f] using T.face1.trans (K.compTriangle m r).face2.symm⟩
  have h0 : K.face 2 0 (K.fill H) = (K.compTriangle q r).simplex :=
    K.fill_spec H (i:=0) (by omega) (by omega)
  have h1 : K.face 2 1 (K.fill H) = (K.compTriangle m r).simplex :=
    K.fill_spec H (i:=1) (by omega) (by omega)
  have h3 : K.face 2 3 (K.fill H) = T.simplex :=
    K.fill_spec H (i:=3) (by omega) (by omega)
  let L : K.Triangle p (K.compPath m r) (K.compPath q r) :=
    ⟨K.face 2 2 (K.fill H),
      (K.face_face 1 (K.fill H) (i:=0) (j:=1) (by omega) (by omega)).trans
        ((congrArg (K.face 1 1) h0).trans (K.compTriangle q r).face1),
      (K.face_face 1 (K.fill H) (i:=1) (j:=1) (by omega) (by omega)).trans
        ((congrArg (K.face 1 1) h1).trans (K.compTriangle m r).face1),
      (K.face_face 1 (K.fill H) (i:=2) (j:=2) (by omega) (by omega)).symm.trans
        ((congrArg (K.face 1 2) h3).trans T.face2)⟩
  exact ⟨L,⟨K.fill H,h0,h1,rfl,h3⟩⟩

end HigherLambdaModel.Lambda.ExtensionalKan
