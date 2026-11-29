module

public import NativePentagonRaw

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

def fillFour (K : KanComplex) (m : Nat) (hm : m≤4)
    (facets : Nat → K.Simplex 3)
    (compat : ∀ i j, i≤4 → j≤4 → i≠m → j≠m → i<j →
      K.face 2 i (facets j) = K.face 2 (j-1) (facets i)) :
    {w : K.Simplex 4 // ∀ j, j≤4 → j≠m → K.face 3 j w = facets j} := by
  let Λ : Horn K.toSimplicialSet 3 m :=
    ⟨hm,fun i _ => facets i,by
      intro i j hi hj hmi hmj hij
      exact compat i j hi hj hmi hmj hij⟩
  exact ⟨K.fill Λ,fun j hj h => K.fill_spec Λ (i:=j) hj h⟩

/-- Duplicate the middle vertex of a genuine triangle. -/
def duplicatedMiddle (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {q : K.PathSpace b c} {r : K.PathSpace a c}
    (T : K.Triangle p r q) :
    K.Tetrahedron (K.sourceDegenerateTriangle q) T T (K.reflPath2 p).toTriangle := by
  refine ⟨K.degen 2 1 T.simplex,?_,?_,?_,?_⟩
  · rw [K.face_degen_lt 1 T.simplex (i:=0) (j:=1) (by omega) (by omega),T.face0]
    rfl
  · exact K.face_degen_eq 1 T.simplex (i:=1) (by omega)
  · exact K.face_degen_succ 1 T.simplex (i:=1) (by omega)
  · rw [K.face_degen_gt 1 T.simplex (i:=3) (j:=1) (by omega) (by omega),T.face2]
    rfl

/-- First native pentagon shell. It recovers the right-back face on the
left-associated prefix before transporting along the exact associator. -/
def KanComplex.pentagonTransportFirst (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron (K.whiskerLeftCompTriangleExact q r s)
      (K.compTriangle (K.compPath (K.compPath p q) r) s)
      (K.pentagonRightBackTriangle p q r s)
      (K.assocTriangle p q r) := by
  let A := K.whiskerLeftCompTriangleFillerTetrahedronExact q r s
  let B := K.assocTriangleFillerTetrahedron (K.compPath p q) r s
  let C := K.pentagonRightBackFillerTetrahedronExact p q r s
  let D := K.assocTriangleFillerTetrahedron p q r
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFour K 2 (by omega) f (by
    intro i j hi hj hn hnj hlt
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨
        (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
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

/-- Second native pentagon shell. Its result is another *actual filler*
for the exact original inner-back horn, but carrying the right-back
triangle as the omitted face. -/
def KanComplex.pentagonTransportSecond (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron (K.whiskerLeftCompTriangleExact q r s)
      (K.whiskerRightTriangle (K.associatorPath2 p q r) s)
      (K.pentagonRightBackTriangle p q r s)
      (K.compTriangle p (K.compPath q r)) := by
  let A := duplicatedMiddle K (K.whiskerLeftCompTriangleExact q r s)
  let B := K.whiskerRightTriangleFillerTetrahedron (K.associatorPath2 p q r) s
  let C := K.pentagonTransportFirst p q r s
  let D := K.triangleComparisonInverseExact (K.assocTriangle p q r)
    (K.compTriangle p (K.compPath q r))
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=2 then C.simplex else D.simplex
  let F := fillFour K 3 (by omega) f (by
    intro i j hi hj hn hnj hlt
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=4) ∨
        (i=1 ∧ j=2) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=4) := by omega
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

/-- Close the back comparison at the bare Kan interface: the prism
between the original and alternate inner-back horn fillers leaves both
shared edges exactly reflexive. -/
theorem KanComplex.pentagonReflexiveBackTetrahedron (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).toTriangle
      (K.pentagonRightBackTriangle p q r s)
      (K.pentagonInnerBackTriangle p q r s)) := by
  let A := K.pentagonTransportSecond p q r s
  let B := K.pentagonInnerBackFillerTetrahedronExact p q r s
  have common : ∀ j, j≤3 → j≠2 → K.face 2 j A.simplex = K.face 2 j B.simplex := by
    intro j hj hn
    have h : j=0 ∨ j=1 ∨ j=3 := by omega
    rcases h with rfl|rfl|rfl
    · exact A.face0.trans B.face0.symm
    · exact A.face1.trans B.face1.symm
    · exact A.face3.trans B.face3.symm
  obtain ⟨w,h2,h3,other⟩ := K.compareHornFillers_missingFacets_exact
    (n:=1) (missing:=2) (by omega) A.simplex B.simplex common
  refine ⟨⟨w,?_,?_,h2.trans A.face2,h3.trans B.face2⟩⟩
  · calc
      K.face 2 0 w = K.degen 1 1 (K.face 1 0 (K.face 2 2 A.simplex)) := other 0 (by omega)
      _ = _ := by rw [A.face2, (K.pentagonRightBackTriangle p q r s).face0]; rfl
  · calc
      K.face 2 1 w = K.degen 1 1 (K.face 1 1 (K.face 2 2 A.simplex)) := other 1 (by omega)
      _ = _ := by rw [A.face2, (K.pentagonRightBackTriangle p q r s).face1]; rfl

/-- The full exact selected semantic pentagon witness, in a bare native
Kan complex. No extensionality, geometry, strict filler uniqueness,
front-seed class, or assumed pentagon appears. -/
noncomputable def KanComplex.pentagonWitness_native (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : FixedRecipe.PentagonWitness K p q r s :=
  let back := K.tetrahedronPath3 (K.pentagonInnerBackComparisonTetrahedron p q r s)
    (Classical.choice (K.pentagonReflexiveBackTetrahedron p q r s))
  K.pentagonPath3OfBackComparisonReflPath3 p q r s back

/-- The exact FS2 seed required by the frozen source interface. -/
noncomputable def KanComplex.frontSeedFS2_native (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s))) :=
  FixedRecipe.frontOfPentagon K p q r s (K.pentagonWitness_native p q r s)

end HigherLambdaModel.Lambda.ExtensionalKan
