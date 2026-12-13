import NaturalCoherence.FixedPentagonNaturality
import NaturalCoherence.CoinverseNaturality
import NaturalCoherence.Circle

/-!
# Regression tests for the fixed-shell and fixed-pentagon tranche

Each `example` restates an exported result with its exact hypotheses, or instantiates it at
concrete data, so that weakening a statement (adding a hypothesis, changing a face index, or
replacing an equation of simplices by an existence statement) breaks this file. Run with
`lake env lean NaturalCoherence/FixedShellsTests.lean`.
-/

namespace NaturalCoherence.FixedShellsTests

open HigherLambdaModel.Lambda ExtensionalKan NKan

/-! ### Appendix B: arbitrary compatible fixed shells -/

/-- Incidence constraints are exactly `d_i D_j = d_{j-1} D_i` for `i < j ≤ m + 2`. -/
example (S : SimplicialSet) (m : ℕ) (D : Shell S m) {i j : ℕ} (h : i < j) (hj : j ≤ m + 2) :
    S.face m i (D.facet j) = S.face m (j - 1) (D.facet i) :=
  D.incidence h hj

/-- The horn of a shell carries the prescribed faces definitionally. -/
example (S : SimplicialSet) (m : ℕ) (D : Shell S m) (k : ℕ) (hk : k ≤ m + 2) (i : ℕ)
    (h : i ≠ k) : (D.horn k hk).facet i h = D.facet i := rfl

/-- Simplex to shell and back. -/
example (S : SimplicialSet) (m : ℕ) (w : S.Simplex (m + 2)) : (Shell.ofSimplex w).IsFiller w :=
  Shell.isFiller_ofSimplex w

/-- Both directions, for every compatible shell in every native Kan complex, at every `k ≤ m + 1`. -/
example (K : NKan) (m : ℕ) (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 1) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, IsTrack K.toSimplicialSet (D.facet k) (Shell.output K D k (by omega)) T :=
  Shell.fillable_iff D hk

/-- The constructed filler has exactly the prescribed faces (not merely some filler exists). -/
example (K : NKan) (m : ℕ) (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 1)
    (T : K.Simplex (m + 2))
    (hT : IsTrack K.toSimplicialSet (D.facet k) (Shell.output K D k (by omega)) T) (i : ℕ)
    (hi : i ≤ m + 2) :
    K.face (m + 1) i (Shell.fillerOfTrack D k hk T hT) = D.facet i :=
  Shell.fillerOfTrack_isFiller D k hk T hT i hi

/-- The output boundary is the prescribed boundary. -/
example (K : NKan) (m : ℕ) (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 2) (i : ℕ)
    (hi : i ≤ m + 1) :
    K.face m i (Shell.output K D k hk) = K.face m i (D.facet k) :=
  Shell.output_parallel D hk i hi

/-- Order independence of the missing index. -/
example (K : NKan) (m : ℕ) (D : Shell K.toSimplicialSet m) :
    (∃ T, IsTrack K.toSimplicialSet (D.facet 0) (Shell.output K D 0 (by omega)) T) ↔
      ∃ T, IsTrack K.toSimplicialSet (D.facet (m + 1)) (Shell.output K D (m + 1) (by omega)) T :=
  Shell.nonempty_track_iff D (by omega) (by omega)

/-- Strict naturality of the constructed filler, as an equation of simplices. -/
example (K L : NKan) (F : NKan.Hom K L) (m : ℕ) (D : Shell K.toSimplicialSet m) (k : ℕ)
    (hk : k ≤ m + 1) (T : K.Simplex (m + 2))
    (hT : IsTrack K.toSimplicialSet (D.facet k) (Shell.output K D k (by omega)) T) :
    F.map (m + 2) (Shell.fillerOfTrack D k hk T hT) =
      Shell.fillerOfTrack (D.map F) k hk (F.map (m + 2) T) (Shell.isTrack_map F D hk hT) :=
  Shell.fillerOfTrack_map F D hk hT

/-- Strict naturality of the output face. -/
example (K L : NKan) (F : NKan.Hom K L) (m : ℕ) (D : Shell K.toSimplicialSet m) (k : ℕ)
    (hk : k ≤ m + 2) :
    F.map (m + 1) (Shell.output K D k hk) = Shell.output L (D.map F) k hk :=
  Shell.output_map F D hk

/-- In dimension two, a track is a `Path2`. -/
example (K : NKan) {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    IsTrack K.toSimplicialSet p.simplex q.simplex α.simplex :=
  Path2.isTrack K α

/-! #### Concrete instances -/

/-- A concrete chosen Kan complex (the free one on the circle) as a native Kan complex. -/
noncomputable abbrev C : NKan := (free circle.{0}).toNKan

/-- Every `3`-simplex of the free chosen Kan complex on the circle gives a shell that the
construction refills: the filler built from the comparison track has the same faces. -/
example (w : C.Simplex 3) :
    ∃ v, (Shell.ofSimplex w).IsFiller v ∧ ∀ i, i ≤ 3 → C.face 2 i v = C.face 2 i w := by
  obtain ⟨T, hT⟩ := Shell.exists_track_ofSimplex (K := C) w (k := 1) (by omega)
  exact ⟨_, Shell.fillerOfTrack_isFiller _ 1 (by omega) T hT,
    Shell.fillerOfTrack_isFiller _ 1 (by omega) T hT⟩

/-- Naturality along the strict map induced by an actual morphism of chosen Kan complexes. -/
example (K L : ChosenKan.{0}) (g : K ⟶ L) (D : Shell K.toNKan.toSimplicialSet 1) :
    (ChosenKan.Hom.toN g).map 2 (Shell.output K.toNKan D 0 (by omega)) =
      Shell.output L.toNKan (D.map (ChosenKan.Hom.toN g)) 0 (by omega) :=
  Shell.output_map _ D _

/-! ### The native fixed pentagon -/

/-- The explicit reflexive back tetrahedron has exactly the boundary of the repository's
`pentagonReflexiveBackTetrahedron`. -/
example (K : NKan) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).toTriangle
      (K.pentagonRightBackTriangle p q r s)
      (K.pentagonInnerBackTriangle p q r s) :=
  pentagonBackExplicit K p q r s

/-- Strict naturality of the explicit back contraction, at arbitrary target data whose simplices
are the images. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (pentagonBackContractExplicit L (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (pentagonBackContractExplicit K p q r s).simplex :=
  F.pentagonBackContractExplicit_map p q r s _ _ _ _ rfl rfl rfl rfl rfl

/-- Strict naturality of both pentagon transports. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (L.pentagonTransportFirst (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
        F.map 3 (K.pentagonTransportFirst p q r s).simplex ∧
      (L.pentagonTransportSecond (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
        F.map 3 (K.pentagonTransportSecond p q r s).simplex :=
  ⟨F.pentagonTransportFirst_map p q r s _ _ _ _ rfl rfl rfl rfl,
    F.pentagonTransportSecond_map p q r s _ _ _ _ rfl rfl rfl rfl rfl⟩

/-- The first pentagon transport is the output of an actual compatible shell, and it is a face of
an actual `4`-simplex. -/
example (K : NKan) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (K.pentagonTransportFirst p q r s).simplex = Shell.output K (pentagonFirstShell p q r s) 2
      (by omega) ∧
    (K.pentagonTransportFirst p q r s).simplex = (pentagonFirstShell p q r s).facet 2 :=
  ⟨pentagonTransportFirst_eq_output p q r s _ (pentagonFirstShell_facet p q r s),
    pentagonTransportFirst_eq_face p q r s⟩

/-- The explicit native witnesses discharge the source obligations at every native Kan complex. -/
example (K : NKan) : FixedRecipe.ReflectsFrontSeedRoutes K := fixedRecipe_explicitWitnesses K

/-- The repository's witness differs from the explicit one only in the chosen back input. -/
example (K : NKan) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    pentagonWitnessExplicit K p q r s =
      K.pentagonPath3OfBackComparisonReflPath3 p q r s (pentagonBackContractExplicit K p q r s) :=
  rfl

/-! ### Strict naturality of the full explicit pentagon witness -/

/-- The explicit pentagon witness, as an equation of `3`-simplices. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (pentagonWitnessExplicit L (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (pentagonWitnessExplicit K p q r s).simplex :=
  F.pentagonWitnessExplicit_map p q r s

/-- The explicit front-refl seed. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (frontSeedFS2Explicit L (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (frontSeedFS2Explicit K p q r s).simplex :=
  F.frontSeedFS2Explicit_map p q r s

/-- The back-contraction-to-pentagon adapter is natural for every pair of corresponding inputs,
not only for the explicit one. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (β : NKan.Hom.BackContract K p q r s)
    (β' : NKan.Hom.BackContract L (F.path p) (F.path q) (F.path r) (F.path s))
    (hβ : β'.simplex = F.map 3 β.simplex) :
    (L.pentagonPath3OfBackComparisonReflPath3 _ _ _ _ β').simplex =
      F.map 3 (K.pentagonPath3OfBackComparisonReflPath3 p q r s β).simplex :=
  F.pentagonPath3OfBackComparisonReflPath3_map β β' hβ

/-- The pentagon-to-front adapter likewise. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (π : NKan.Hom.PentagonCell K p q r s)
    (π' : NKan.Hom.PentagonCell L (F.path p) (F.path q) (F.path r) (F.path s))
    (hπ : π'.simplex = F.map 3 π.simplex) :
    (L.pentagonInnerRightFrontReflPath3OfPentagonPath3 _ _ _ _ π').simplex =
      F.map 3 (K.pentagonInnerRightFrontReflPath3OfPentagonPath3 p q r s π).simplex :=
  F.pentagonInnerRightFrontReflPath3OfPentagonPath3_map π π' hπ

/-- Instantiated along the strict map induced by an actual morphism of chosen Kan complexes. -/
example (K L : ChosenKan.{0}) (g : K ⟶ L) {a b c d e : K.toNKan.Obj}
    (p : K.toNKan.PathSpace a b) (q : K.toNKan.PathSpace b c) (r : K.toNKan.PathSpace c d)
    (s : K.toNKan.PathSpace d e) :
    (pentagonWitnessExplicit L.toNKan ((ChosenKan.Hom.toN g).path p)
        ((ChosenKan.Hom.toN g).path q) ((ChosenKan.Hom.toN g).path r)
        ((ChosenKan.Hom.toN g).path s)).simplex =
      (ChosenKan.Hom.toN g).map 3 (pentagonWitnessExplicit K.toNKan p q r s).simplex :=
  (ChosenKan.Hom.toN g).pentagonWitnessExplicit_map p q r s

/-- The explicit witness at concrete data: the constant paths at a vertex of the circle. -/
example (x : C.Obj) :
    (pentagonWitnessExplicit C (C.reflPath x) (C.reflPath x) (C.reflPath x)
      (C.reflPath x)).simplex =
      (pentagonWitnessExplicit C (C.reflPath x) (C.reflPath x) (C.reflPath x)
        (C.reflPath x)).simplex := rfl

end NaturalCoherence.FixedShellsTests

/-! ### Last missing index and edge shells (`FixedShellsLast.lean`) -/

namespace NaturalCoherence.FixedShellsTests

open HigherLambdaModel.Lambda ExtensionalKan NKan

/-- Both directions at the last index `k = m + 2`. -/
example (K : NKan) (m : ℕ) (D : Shell K.toSimplicialSet m) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (Shell.output K D (m + 2) le_rfl) T :=
  Shell.fillable_iff_last D

/-- The explicit last-index filler has exactly the prescribed faces. -/
example (K : NKan) (m : ℕ) (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2))
    (hT : IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (Shell.output K D (m + 2) le_rfl) T)
    (i : ℕ) (hi : i ≤ m + 2) :
    K.face (m + 1) i (Shell.fillerOfFirstTrack D T hT) = D.facet i :=
  Shell.fillerOfFirstTrack_isFiller D T hT i hi

/-- Strict naturality of both last-index constructions. -/
example (K L : NKan) (F : NKan.Hom K L) (m : ℕ) (D : Shell K.toSimplicialSet m)
    {v : K.Simplex (m + 2)} (hv : D.IsFiller v) :
    F.map (m + 2) (Shell.firstTrackOfFiller D hv) = Shell.firstTrackOfFiller (D.map F) (hv.map F) :=
  Shell.firstTrackOfFiller_map F D hv

/-- Every index, in one statement. -/
example (K : NKan) (m : ℕ) (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 2) :
    (∃ v, D.IsFiller v) ↔
      if k ≤ m + 1 then ∃ T, IsTrack K.toSimplicialSet (D.facet k) (Shell.output K D k hk) T
      else ∃ T, IsFirstTrack K.toSimplicialSet (D.facet k) (Shell.output K D k hk) T :=
  Shell.fillable_iff_any D hk

/-- Edge shells: both directions, at both missing indices. -/
example (K : NKan) (D : EdgeShell K.toSimplicialSet) :
    ((∃ v, D.IsFiller v) ↔
      ∃ T, K.face 0 1 T = D.facet 0 ∧ K.face 0 0 T = EdgeShell.output D 0 (by omega)) ∧
    ((∃ v, D.IsFiller v) ↔
      ∃ T, K.face 0 0 T = D.facet 1 ∧ K.face 0 1 T = EdgeShell.output D 1 le_rfl) :=
  ⟨EdgeShell.fillable_iff D, EdgeShell.fillable_iff_last D⟩

/-- A concrete edge shell: the endpoints of an actual edge of the free chosen Kan complex on the
circle are refilled by the explicit construction. -/
example (e : C.Simplex 1) :
    ∃ v, (EdgeShell.mk fun i => C.face 0 i e).IsFiller v :=
  ⟨e, rfl, rfl⟩

/-! ### Strict naturality of the full explicit pentagon witness -/

/-- The explicit pentagon witness, as an equation of `3`-simplices. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (pentagonWitnessExplicit L (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (pentagonWitnessExplicit K p q r s).simplex :=
  F.pentagonWitnessExplicit_map p q r s

/-- The explicit front-refl seed. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (frontSeedFS2Explicit L (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (frontSeedFS2Explicit K p q r s).simplex :=
  F.frontSeedFS2Explicit_map p q r s

/-- The back-contraction-to-pentagon adapter is natural for every pair of corresponding inputs,
not only for the explicit one. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (β : NKan.Hom.BackContract K p q r s)
    (β' : NKan.Hom.BackContract L (F.path p) (F.path q) (F.path r) (F.path s))
    (hβ : β'.simplex = F.map 3 β.simplex) :
    (L.pentagonPath3OfBackComparisonReflPath3 _ _ _ _ β').simplex =
      F.map 3 (K.pentagonPath3OfBackComparisonReflPath3 p q r s β).simplex :=
  F.pentagonPath3OfBackComparisonReflPath3_map β β' hβ

/-- The pentagon-to-front adapter likewise. -/
example (K L : NKan) (F : NKan.Hom K L) {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (π : NKan.Hom.PentagonCell K p q r s)
    (π' : NKan.Hom.PentagonCell L (F.path p) (F.path q) (F.path r) (F.path s))
    (hπ : π'.simplex = F.map 3 π.simplex) :
    (L.pentagonInnerRightFrontReflPath3OfPentagonPath3 _ _ _ _ π').simplex =
      F.map 3 (K.pentagonInnerRightFrontReflPath3OfPentagonPath3 p q r s π).simplex :=
  F.pentagonInnerRightFrontReflPath3OfPentagonPath3_map π π' hπ

/-- Instantiated along the strict map induced by an actual morphism of chosen Kan complexes. -/
example (K L : ChosenKan.{0}) (g : K ⟶ L) {a b c d e : K.toNKan.Obj}
    (p : K.toNKan.PathSpace a b) (q : K.toNKan.PathSpace b c) (r : K.toNKan.PathSpace c d)
    (s : K.toNKan.PathSpace d e) :
    (pentagonWitnessExplicit L.toNKan ((ChosenKan.Hom.toN g).path p)
        ((ChosenKan.Hom.toN g).path q) ((ChosenKan.Hom.toN g).path r)
        ((ChosenKan.Hom.toN g).path s)).simplex =
      (ChosenKan.Hom.toN g).map 3 (pentagonWitnessExplicit K.toNKan p q r s).simplex :=
  (ChosenKan.Hom.toN g).pentagonWitnessExplicit_map p q r s

/-- The explicit witness at concrete data: the constant paths at a vertex of the circle. -/
example (x : C.Obj) :
    (pentagonWitnessExplicit C (C.reflPath x) (C.reflPath x) (C.reflPath x)
      (C.reflPath x)).simplex =
      (pentagonWitnessExplicit C (C.reflPath x) (C.reflPath x) (C.reflPath x)
        (C.reflPath x)).simplex := rfl

/-! ### Coinverse recipes (`CoinverseNaturality.lean`) -/

/-- The left contraction of the chosen inverse is strictly natural. -/
example (K L : NKan) (F : NKan.Hom K L) {a b : K.Obj} (p : K.PathSpace a b) :
    (L.leftInversePath2 (F.path p)).simplex = F.map 2 (K.leftInversePath2 p).simplex :=
  F.leftInversePath2_mapPath p

/-- So is the comparison of the two outer-horn inverses, with arbitrary matching image data. -/
example (K L : NKan) (F : NKan.Hom K L) {a b : K.Obj} {a' b' : L.Obj} (p : K.PathSpace a b)
    (p' : L.PathSpace a' b') (ha : a' = F.map 0 a) (hb : b' = F.map 0 b)
    (hp : p'.simplex = F.map 1 p.simplex) :
    (L.coinvToInvPath2 p').simplex = F.map 2 (K.coinvToInvPath2 p).simplex :=
  F.coinvToInvPath2_map p p' ha hb hp

/-- Instantiated along the strict map induced by an actual morphism of chosen Kan complexes. -/
example (K L : ChosenKan.{0}) (g : K ⟶ L) {a b : K.toNKan.Obj} (p : K.toNKan.PathSpace a b) :
    (L.toNKan.coinvPath ((ChosenKan.Hom.toN g).path p)).simplex =
      (ChosenKan.Hom.toN g).map 1 (K.toNKan.coinvPath p).simplex :=
  (ChosenKan.Hom.toN g).coinvPath_mapPath p

end NaturalCoherence.FixedShellsTests
