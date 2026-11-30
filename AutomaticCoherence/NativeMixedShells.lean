module

public import Mathlib
public import AutomaticCoherence.NativeMixedRaw

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

private def fillFourMixed (K : KanComplex) (m : Nat) (hm : m≤4)
    (facets : Nat → K.Simplex 3)
    (compat : ∀ i j, i≤4 → j≤4 → i≠m → j≠m → i<j →
      K.face 2 i (facets j) = K.face 2 (j-1) (facets i)) :
    {w : K.Simplex 4 // ∀ j, j≤4 → j≠m → K.face 3 j w = facets j} := by
  let Λ : Horn K.toSimplicialSet 3 m :=
    ⟨hm,fun i _ => facets i,by
      intro i j hi hj hmi hmj hij
      exact compat i j hi hj hmi hmj hij⟩
  exact ⟨K.fill Λ,fun j hj h => K.fill_spec Λ (i:=j) hj h⟩

/-- Native mixed-whiskering prism with the original nested right-whisker triangles -/
def KanComplex.mixedTransportFirst (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.whiskerRightTriangle η δ)
      (K.whiskerRightTriangle (K.whiskerLeftPath2 α η) δ)
      (K.assocTriangle α β δ)
      (K.compTriangle α γ) := by
  let A := K.whiskerRightTriangleFillerTetrahedron η δ
  let B := K.whiskerRightTriangleFillerTetrahedron (K.whiskerLeftPath2 α η) δ
  let C := K.assocTriangleFillerTetrahedron α β δ
  let D := K.reverseParallelTetrahedron (K.whiskerLeftTetrahedron α η) (K.symmTetrahedron η)
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=2 then C.simplex else D.simplex
  let F := fillFourMixed K 3 (by omega) f (by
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

/-- Apply both original right-whiskering comparisons to obtain the naturality tetrahedron -/
def KanComplex.mixedTransportSecond (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.whiskerRightPath2 η δ).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.assocTriangle α γ δ)
      (K.assocTriangle α β δ) := by
  let A := K.whiskerRightTetrahedron η δ
  let B := K.whiskerRightTetrahedron (K.whiskerLeftPath2 α η) δ
  let C := K.assocTriangleFillerTetrahedron α γ δ
  let D := K.mixedTransportFirst α η δ
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourMixed K 2 (by omega) f (by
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

/-- Compare the exact midpoint tetrahedron with the right-whisker naturality tetrahedron -/
def KanComplex.mixedTransportThird (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
      (K.associatorPath2 α γ δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle := by
  let A := K.reflTriangleTetrahedron (K.whiskerRightPath2 η δ).toTriangle
  let B := K.associatorTetrahedron α γ δ
  let C := K.whiskerLeftWhiskerRightMidFillerTetrahedronExact α η δ
  let D := K.mixedTransportSecond α η δ
  let f (i : Nat) := if i=0 then A.simplex else if i=2 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourMixed K 1 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨ (i=2 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using B.face0.trans A.face1.symm
    · simpa [f] using C.face0.trans A.face2.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face2.trans B.face2.symm
    · simpa [f] using D.face2.trans B.face3.symm
    · simpa [f] using D.face3.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h2 : K.face 3 2 F.val = B.simplex := F.property 2 (by omega) (by omega)
  have h3 : K.face 3 3 F.val = C.simplex := F.property 3 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 1 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=0) (by omega) (by omega)).trans
      ((congrArg (K.face 2 0) h0).trans A.face0)
  · exact (K.face_face 2 F.val (i:=1) (j:=1) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 1) h2).trans B.face1)
  · exact (K.face_face 2 F.val (i:=1) (j:=2) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 1) h3).trans C.face1)
  · exact (K.face_face 2 F.val (i:=1) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 1) h4).trans D.face1)

/-- The exact missing right-half normalized boundary closes natively.
Reverse the final two vertices while forcing the front to stay the
literal doubly degenerate triangle, not a symmetric representative. -/
def KanComplex.mixedNormalizedBoundary_native (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
      (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle :=
  K.reverseParallelTetrahedron (K.mixedTransportThird α η δ)
    (K.reflPath3 (K.reflPath2 (K.reflPath d))).toTetrahedron

/-- The original fixed-filler mixed-whiskering source witness from bare
native Kan data alone. -/
def KanComplex.mixedWitness_native (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) : FixedRecipe.MixedWitness K α η δ :=
  K.whiskerLeftWhiskerRightPath3FromTriangleComparison α η δ
    (K.whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront α η δ
      (K.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron α η δ
        (K.mixedNormalizedBoundary_native α η δ)))

/-- Exact contraction of the earlier source-level reduced mixed front loop. -/
def KanComplex.frontSeedFS1_native (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Path3 (K.whiskerLeftWhiskerRightMidRightFrontPath2 α η δ)
      (K.reflPath2 (K.reflPath d)) :=
  K.whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3 α η δ
    (K.transPath3
      (K.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron α η δ
        (K.mixedNormalizedBoundary_native α η δ))
      (K.pentagonWhiskerFrontSymmAssociatorPath3 α γ δ))

end HigherLambdaModel.Lambda.ExtensionalKan
