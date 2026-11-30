module

public import Mathlib
public import AutomaticCoherence.NativeAssociatorPrismRaw

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

private def fillFourFirst (K : KanComplex) (m : Nat) (hm : m≤4)
    (facets : Nat → K.Simplex 3)
    (compat : ∀ i j, i≤4 → j≤4 → i≠m → j≠m → i<j →
      K.face 2 i (facets j) = K.face 2 (j-1) (facets i)) :
    {w : K.Simplex 4 // ∀ j, j≤4 → j≠m → K.face 3 j w = facets j} := by
  let Λ : Horn K.toSimplicialSet 3 m :=
    ⟨hm,fun i _ => facets i,by
      intro i j hi hj hmi hmj hij
      exact compat i j hi hj hmi hmj hij⟩
  exact ⟨K.fill Λ,fun j hj h => K.fill_spec Λ (i:=j) hj h⟩


/-- Transfer the original raw associator along the first variable -/
def KanComplex.assocFirstTransferRaw (K : KanComplex) {a b c d : K.Obj}
    {p p' : K.PathSpace a b} (η : K.Path2 p p')
    (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Tetrahedron (K.sourceDegenerateTriangle (K.compPath q r))
      (K.assocTriangle p q r)
      (K.assocIncomingTriangle (K.whiskerRightTriangle η q) r).1
      (K.symmPath2 η).toTriangle := by
  let A := K.duplicateTriangleFirst (K.compTriangle q r)
  let B := K.assocTriangleFillerTetrahedron p q r
  let C := (K.assocIncomingTriangle (K.whiskerRightTriangle η q) r).2
  let D := K.whiskerRightTriangleFillerTetrahedron η q
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=2 then C.simplex else D.simplex
  let F := fillFourFirst K 3 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=4) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face1.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face1.trans B.face1.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face2.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h1 : K.face 3 1 F.val = B.simplex := F.property 1 (by omega) (by omega)
  have h2 : K.face 3 2 F.val = C.simplex := F.property 2 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 3 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h0).trans A.face2)
  · exact (K.face_face 2 F.val (i:=1) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h1).trans B.face2)
  · exact (K.face_face 2 F.val (i:=2) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h2).trans C.face2)
  · exact (K.face_face 2 F.val (i:=3) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 3) h4).trans D.face3)

/-- Transport the exact old associator through the first-variable change -/
def KanComplex.assocFirstTransferOld (K : KanComplex) {a b c d : K.Obj}
    {p p' : K.PathSpace a b} (η : K.Path2 p p')
    (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Tetrahedron (K.reflPath2 (K.compPath q r)).toTriangle
      (K.associatorPath2 p q r).toTriangle
      (K.whiskerRightTriangle η (K.compPath q r))
      (K.assocIncomingTriangle (K.whiskerRightTriangle η q) r).1 := by
  let A := K.reflTriangleTetrahedron (K.sourceDegenerateTriangle (K.compPath q r))
  let B := K.associatorTetrahedron p q r
  let C := K.whiskerRightTriangleFillerTetrahedron η (K.compPath q r)
  let D := K.assocFirstTransferRaw η q r
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourFirst K 2 (by omega) f (by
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

/-- Move the old intermediate triangle to the new first-composition edge -/
def KanComplex.assocFirstTransferNestedRaw (K : KanComplex) {a b c d : K.Obj}
    {p p' : K.PathSpace a b} (η : K.Path2 p p')
    (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Tetrahedron (K.compTriangle q r)
      (K.whiskerRightTriangle (K.whiskerRightPath2 η q) r)
      (K.assocIncomingTriangle (K.whiskerRightTriangle η q) r).1
      (K.compTriangle p' q) := by
  let A := K.duplicateTriangleMiddle (K.compTriangle q r)
  let B := K.whiskerRightTriangleFillerTetrahedron (K.whiskerRightPath2 η q) r
  let C := (K.assocIncomingTriangle (K.whiskerRightTriangle η q) r).2
  let D := K.reverseParallelTetrahedron (K.whiskerRightTetrahedron η q)
    (K.reflPath3 (K.reflPath2 q)).toTetrahedron
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=2 then C.simplex else D.simplex
  let F := fillFourFirst K 3 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=4) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face1.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face1.trans B.face1.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face2.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h1 : K.face 3 1 F.val = B.simplex := F.property 1 (by omega) (by omega)
  have h2 : K.face 3 2 F.val = C.simplex := F.property 2 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 3 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h0).trans A.face2)
  · exact (K.face_face 2 F.val (i:=1) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h1).trans B.face2)
  · exact (K.face_face 2 F.val (i:=2) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h2).trans C.face2)
  · exact (K.face_face 2 F.val (i:=3) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 3) h4).trans D.face3)

/-- Replace the transported middle face by the exact nested right whiskering -/
def KanComplex.assocFirstTransferNested (K : KanComplex) {a b c d : K.Obj}
    {p p' : K.PathSpace a b} (η : K.Path2 p p')
    (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Tetrahedron (K.reflPath2 (K.compPath q r)).toTriangle
      (K.whiskerRightPath2 (K.whiskerRightPath2 η q) r).toTriangle
      (K.assocTriangle p' q r)
      (K.assocIncomingTriangle (K.whiskerRightTriangle η q) r).1 := by
  let A := K.reflTriangleTetrahedron (K.compTriangle q r)
  let B := K.whiskerRightTetrahedron (K.whiskerRightPath2 η q) r
  let C := K.assocTriangleFillerTetrahedron p' q r
  let D := K.assocFirstTransferNestedRaw η q r
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourFirst K 2 (by omega) f (by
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

/-- The actual first-variable naturality square of the original selected
associator, with the exact nested and single right-whiskering operations. -/
def KanComplex.associatorNaturalityFirst_native (K : KanComplex) {a b c d : K.Obj}
    {p p' : K.PathSpace a b} (η : K.Path2 p p')
    (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Path3
      (K.transPath2 (K.whiskerRightPath2 (K.whiskerRightPath2 η q) r)
        (K.associatorPath2 p' q r))
      (K.transPath2 (K.associatorPath2 p q r) (K.whiskerRightPath2 η (K.compPath q r))) :=
  K.tetrahedronPath3
    (K.composeTrianglePrisms (K.assocFirstTransferNested η q r) (K.associatorTetrahedron p' q r))
    (K.composeTrianglePrisms (K.assocFirstTransferOld η q r) (K.whiskerRightTetrahedron η (K.compPath q r)))

end HigherLambdaModel.Lambda.ExtensionalKan
