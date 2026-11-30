module

public import Mathlib
public import AutomaticCoherence.NativeAssociatorFirstNaturality
public import AutomaticCoherence.HigherLambdaModel.Lambda.VerticalClasses

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

private def fillFourOther (K : KanComplex) (m : Nat) (hm : m≤4)
    (facets : Nat → K.Simplex 3)
    (compat : ∀ i j, i≤4 → j≤4 → i≠m → j≠m → i<j →
      K.face 2 i (facets j) = K.face 2 (j-1) (facets i)) :
    {w : K.Simplex 4 // ∀ j, j≤4 → j≠m → K.face 3 j w = facets j} := by
  let Λ : Horn K.toSimplicialSet 3 m :=
    ⟨hm,fun i _ => facets i,by
      intro i j hi hj hmi hmj hij
      exact compat i j hi hj hmi hmj hij⟩
  exact ⟨K.fill Λ,fun j hj h => K.fill_spec Λ (i:=j) hj h⟩




/-- Compose parallel tetrahedra along a shared triangle while retaining
the exact specified front composite. -/
def KanComplex.composeParallelPrisms (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b}
    {l m n : K.PathSpace a c} {q r s : K.PathSpace b c}
    {τ₁ : K.Triangle p l q} {τ₂ : K.Triangle p m r} {τ₃ : K.Triangle p n s}
    {η₁ : K.Path2 q r} {η₂ : K.Path2 r s} {η₃ : K.Path2 q s}
    {f : K.Path2 l m} {g : K.Path2 m n}
    (H₁ : K.Tetrahedron η₁.toTriangle f.toTriangle τ₂ τ₁)
    (H₂ : K.Tetrahedron η₂.toTriangle g.toTriangle τ₃ τ₂)
    (front : K.Tetrahedron (K.reflPath2 (K.reflPath c)).toTriangle η₂.toTriangle η₃.toTriangle η₁.toTriangle) :
    K.Tetrahedron η₃.toTriangle (K.transPath2 f g).toTriangle τ₃ τ₁ := by
  let ε := front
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
      _ = η₃.toTriangle.simplex := ε.face2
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


/-- The actual last-variable transport tetrahedron for the raw selected associator -/
def KanComplex.assocLastTransport (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    {r r' : K.PathSpace c d} (η : K.Path2 r r') :
    K.Tetrahedron (K.whiskerLeftPath2 q η).toTriangle
      (K.whiskerLeftPath2 (K.compPath p q) η).toTriangle
      (K.assocTriangle p q r')
      (K.assocTriangle p q r) := by
  let A := K.whiskerLeftTetrahedron q η
  let B := K.whiskerLeftTetrahedron (K.compPath p q) η
  let C := K.assocTriangleFillerTetrahedron p q r'
  let D := K.assocTriangleFillerTetrahedron p q r
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourOther K 2 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨ (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face2.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face1.trans B.face2.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face3.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h1 : K.face 3 1 F.val = B.simplex := F.property 1 (by omega) (by omega)
  have h3 : K.face 3 3 F.val = C.simplex := F.property 3 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 2 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=1) (by omega) (by omega)).trans
      ((congrArg (K.face 2 1) h0).trans A.face1)
  · exact (K.face_face 2 F.val (i:=1) (j:=1) (by omega) (by omega)).trans
      ((congrArg (K.face 2 1) h1).trans B.face1)
  · exact (K.face_face 2 F.val (i:=2) (j:=2) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 2) h3).trans C.face2)
  · exact (K.face_face 2 F.val (i:=2) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 2) h4).trans D.face2)

/-- The third-variable naturality square for the original associator. -/
def KanComplex.associatorNaturalityLast_native (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    {r r' : K.PathSpace c d} (η : K.Path2 r r') :
    K.Path3
      (K.transPath2 (K.whiskerLeftPath2 (K.compPath p q) η)
        (K.associatorPath2 p q r'))
      (K.transPath2 (K.associatorPath2 p q r)
        (K.whiskerLeftPath2 p (K.whiskerLeftPath2 q η))) := by
  let U := K.whiskerLeftPath2 q η
  let A := K.composeParallelPrisms (K.assocLastTransport p q η)
    (K.associatorTetrahedron p q r') (K.reflTriangleTetrahedron U.toTriangle)
  let B := K.composeParallelPrisms (K.associatorTetrahedron p q r)
    (K.whiskerLeftTetrahedron p U) (K.reflPath3 U).toTetrahedron
  exact K.tetrahedronPath3 A B

/-- Transport the original right unitor along the exact chosen reversed first edge -/
def KanComplex.rightUnitorTransfer (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle
      (K.rightUnitorPath2 p).toTriangle
      (K.symmPath2 η).toTriangle
      (K.whiskerRightTriangle η (K.reflPath b)) := by
  let A := (K.reflPath3 (K.reflPath2 (K.reflPath b))).toTetrahedron
  let B := K.triangleComparisonTetrahedron (K.compTriangle p (K.reflPath b)) (K.reflPath2 p).toTriangle
  let C := K.reflTriangleTetrahedron (K.symmPath2 η).toTriangle
  let D := K.whiskerRightTriangleFillerTetrahedron η (K.reflPath b)
  have same : (K.sourceDegenerateTriangle (K.reflPath b)).simplex =
      (K.reflPath2 (K.reflPath b)).toTriangle.simplex := by
    change K.degen 1 0 (K.degen 0 0 b) = K.degen 1 1 (K.degen 0 0 b)
    exact (K.degen_degen 0 b (i:=0) (j:=0) (by omega) (by omega)).symm
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourOther K 2 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨ (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face2.symm
    · simpa [f] using D.face0.trans (same.trans A.face3.symm)
    · simpa [f] using C.face1.trans B.face2.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face3.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h1 : K.face 3 1 F.val = B.simplex := F.property 1 (by omega) (by omega)
  have h3 : K.face 3 3 F.val = C.simplex := F.property 3 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 2 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=1) (by omega) (by omega)).trans
      ((congrArg (K.face 2 1) h0).trans A.face1)
  · exact (K.face_face 2 F.val (i:=1) (j:=1) (by omega) (by omega)).trans
      ((congrArg (K.face 2 1) h1).trans B.face1)
  · exact (K.face_face 2 F.val (i:=2) (j:=2) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 2) h3).trans C.face2)
  · exact (K.face_face 2 F.val (i:=2) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 2) h4).trans D.face2)

private noncomputable def doubleSymm (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    K.Path3 (K.symmPath2 (K.symmPath2 η)) η := by
  open VerticalClasses in
  apply Classical.choice ((equal_iff_path3 K _ _).mp ?_)
  let x := ofPath2 K η
  let y := inverse K x
  let z := inverse K y
  change z=x
  calc
    z = compose K (identity K p) z := (identity_comp K z).symm
    _ = compose K (compose K x y) z := by rw [show compose K x y = identity K p from comp_inverse K x]
    _ = compose K x (compose K y z) := assoc K _ _ _
    _ = compose K x (identity K q) := by rw [show compose K y z = identity K q from comp_inverse K y]
    _ = x := comp_identity K x

/-- Naturality of the actual selected right unitor, not just of its
left counterpart. -/
noncomputable def KanComplex.rightUnitorNaturality_native (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    K.Path3
      (K.transPath2 (K.whiskerRightPath2 η (K.reflPath b)) (K.rightUnitorPath2 q))
      (K.transPath2 (K.rightUnitorPath2 p) η) := by
  let A := K.composeTrianglePrisms (K.whiskerRightTetrahedron η (K.reflPath b))
    (K.triangleComparisonTetrahedron (K.compTriangle q (K.reflPath b)) (K.reflPath2 q).toTriangle)
  let D := K.tetrahedronReplaceFace1 (doubleSymm K η) (K.symmTetrahedron (K.symmPath2 η))
  let B := K.composeTrianglePrisms (K.rightUnitorTransfer η) D
  exact K.tetrahedronPath3 A B

end HigherLambdaModel.Lambda.ExtensionalKan
