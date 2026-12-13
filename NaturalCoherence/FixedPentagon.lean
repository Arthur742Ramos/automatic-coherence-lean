import NaturalCoherence.FixedShells

/-!
# The native fixed pentagon: explicit back step and strict naturality

`KanComplex.pentagonWitness_native` (in `AutomaticCoherence/NativePentagonShells.lean`) builds the
exact selected pentagon `Path3` at a bare native Kan complex. Its only data-level use of choice is
`Classical.choice (K.pentagonReflexiveBackTetrahedron p q r s)`: the reflexive back tetrahedron is
stated as `Nonempty`, because the horn-filler comparison it uses
(`compareHornFillers_missingFacets_exact`) is a theorem (`∃`).

This file makes that step explicit and checks it is strictly natural:

* `NKan.lastPrism`, `NKan.missingComparison`: the horn-filler comparison of
  `NativeHornFillerComparison.lean` as definitions (the same horn, filled by the chosen filler),
  with their face equations (`lastPrism_face_*`, `missingComparison_face_*`), and their strict
  naturality under choice-preserving maps (`Hom.lastPrism_map`, `Hom.missingComparison_map`).
* `NKan.pentagonBackExplicit`: a definite reflexive back tetrahedron (the same boundary as
  `pentagonReflexiveBackTetrahedron`), `NKan.pentagonBackContractExplicit` the resulting back
  contraction `Path3`, and `NKan.pentagonWitnessExplicit`, `NKan.frontSeedFS2Explicit`: the
  native pentagon witness and front-refl seed with `Classical.choice` replaced by this definite
  input. `pentagonWitness_native_eq` records that the repository's witness is the same
  construction applied to a chosen back tetrahedron.
* Strict naturality, as equations of simplices at arbitrary target data whose simplices are the
  images (`NKan.Hom.*_map`): the exact-horn triangle and filler tetrahedra of
  `NativePentagonRaw.lean`, `symmTetrahedron`, `reflTriangleTetrahedron`,
  `triangleComparisonTetrahedron`, `triangleComparisonInverseExact`, `duplicatedMiddle`,
  `pentagonTransportFirst`, `pentagonTransportSecond`, `pentagonInnerBackComparisonTetrahedron`,
  `tetrahedronPath3`, and finally `pentagonBackExplicit_map` and
  `pentagonBackContractExplicit_map`.
* Appendix B view: `fillFour_eq_fill_horn` (the native `fillFour` adapter is the chosen filler of
  the horn of any compatible fixed shell with the same faces) and
  `pentagonTransportFirst_eq_output` (the first pentagon transport is the `Shell.output` of every
  compatible shell with its four prescribed faces).

Not done here: strict naturality of the remaining downstream route
`pentagonPath3OfBackComparisonReflPath3` (the step-1/2/3 boundary cores), hence of the full
`pentagonWitnessExplicit` and `frontSeedFS2Explicit`.
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

namespace NKan

/-! ### Explicit horn-filler comparison -/

section Comparison

variable (K : NKan)

/-- The horn of `compareHornFillers_lastPrism`, as a definition. -/
def lastPrismHorn {n missing : ℕ} (hm : missing ≤ n) (x y : K.Simplex (n + 1))
    (common : ∀ j, j ≤ n + 1 → j ≠ missing → K.face n j x = K.face n j y) :
    Horn K.toSimplicialSet (n + 1) missing where
  missing_le := by omega
  facet j _ := if j = n + 1 then x else if j = n + 2 then y
    else if j ≤ n then K.degen n n (K.face n j x) else x
  compatibility := by
    intro i j hi hj hmi hmj hij
    rcases Nat.eq_or_lt_of_le hj with hj | hj
    · subst j
      by_cases hei : i = n + 1
      · subst i
        simpa using (common (n + 1) (by omega) (by omega)).symm
      · have hi1 : i ≠ n + 1 := by omega
        have hi2 : i ≠ n + 2 := by omega
        simp only [ite_eq_right (by omega : n + 2 ≠ n + 1), ite_eq_right hi1, ite_eq_right hi2,
          ite_eq_left (show i ≤ n by omega)]
        have hd : K.face n (n + 2 - 1) (K.degen n n (K.face n i x)) = K.face n i x := by
          cases n with
          | zero => exact K.face_degen0_succ _
          | succ n => exact K.face_degen_succ _ _ (by omega)
        rw [hd]
        exact (common i (by omega) hmi).symm
    · by_cases hej : j = n + 1
      · subst j
        have hi1 : i ≠ n + 1 := by omega
        have hi2 : i ≠ n + 2 := by omega
        simp only [ite_eq_right hi1, ite_eq_right hi2, ite_eq_left (show i ≤ n by omega)]
        symm
        cases n with
        | zero => exact K.face_degen0_eq _
        | succ n => exact K.face_degen_eq _ _ (by omega)
      · have hj1 : j ≠ n + 1 := by omega
        have hj2 : j ≠ n + 2 := by omega
        have hi1 : i ≠ n + 1 := by omega
        have hi2 : i ≠ n + 2 := by omega
        simp only [ite_eq_right hi1, ite_eq_right hi2, ite_eq_right hj1, ite_eq_right hj2, ite_eq_left (show i ≤ n by omega),
          ite_eq_left (show j ≤ n by omega)]
        cases n with
        | zero => omega
        | succ n =>
          have h₁ := K.face_degen_lt n (K.face (n + 1) j x) (i := i) (j := n + 1)
            (by omega) (by omega)
          have h₂ := K.face_degen_lt n (K.face (n + 1) i x) (i := j - 1) (j := n + 1)
            (by omega) (by omega)
          rw [h₁, h₂]
          apply congrArg (K.degen n (n + 1 - 1))
          have hface := K.face_face n x (i := i) (j := j - 1) (by omega) (by omega)
          have he : j - 1 + 1 = j := by omega
          rw [he] at hface
          exact hface

/-- The explicit prism between two fillers of the same horn: the chosen filler of
`lastPrismHorn`. -/
def lastPrism {n missing : ℕ} (hm : missing ≤ n) (x y : K.Simplex (n + 1))
    (common : ∀ j, j ≤ n + 1 → j ≠ missing → K.face n j x = K.face n j y) : K.Simplex (n + 2) :=
  K.fill (K.lastPrismHorn hm x y common)

variable {K}

lemma lastPrism_face_x {n missing : ℕ} (hm : missing ≤ n) (x y : K.Simplex (n + 1))
    (common : ∀ j, j ≤ n + 1 → j ≠ missing → K.face n j x = K.face n j y) :
    K.face (n + 1) (n + 1) (K.lastPrism hm x y common) = x := by
  have := K.fill_spec (K.lastPrismHorn hm x y common) (i := n + 1) (by omega) (by omega)
  unfold lastPrism
  simpa [lastPrismHorn] using this

lemma lastPrism_face_y {n missing : ℕ} (hm : missing ≤ n) (x y : K.Simplex (n + 1))
    (common : ∀ j, j ≤ n + 1 → j ≠ missing → K.face n j x = K.face n j y) :
    K.face (n + 1) (n + 2) (K.lastPrism hm x y common) = y := by
  have := K.fill_spec (K.lastPrismHorn hm x y common) (i := n + 2) (by omega) (by omega)
  unfold lastPrism
  simpa [lastPrismHorn] using this

lemma lastPrism_face_lt {n missing : ℕ} (hm : missing ≤ n) (x y : K.Simplex (n + 1))
    (common : ∀ j, j ≤ n + 1 → j ≠ missing → K.face n j x = K.face n j y) :
    ∀ j, j ≤ n → j ≠ missing →
      K.face (n + 1) j (K.lastPrism hm x y common) = K.degen n n (K.face n j x) := by
  intro j hj h
  have := K.fill_spec (K.lastPrismHorn hm x y common) (i := j) (by omega) h
  have h1 : j ≠ n + 1 := by omega
  have h2 : j ≠ n + 2 := by omega
  unfold lastPrism
  simpa [lastPrismHorn, h1, h2, hj] using this

variable (K)

/-- The explicit comparison of the missing facets of two fillers of the same horn
(`compareHornFillers_missingFacets_exact`, as a definition). -/
def missingComparison {n missing : ℕ} (hm : missing ≤ n + 1) (x y : K.Simplex (n + 2))
    (common : ∀ j, j ≤ n + 2 → j ≠ missing → K.face (n + 1) j x = K.face (n + 1) j y) :
    K.Simplex (n + 2) :=
  K.face (n + 2) missing (K.lastPrism hm x y common)

variable {K}

lemma missingComparison_face_x {n missing : ℕ} (hm : missing ≤ n + 1) (x y : K.Simplex (n + 2))
    (common : ∀ j, j ≤ n + 2 → j ≠ missing → K.face (n + 1) j x = K.face (n + 1) j y) :
    K.face (n + 1) (n + 1) (K.missingComparison hm x y common) = K.face (n + 1) missing x := by
  unfold missingComparison
  exact (K.face_face (n + 1) _ (i := missing) (j := n + 1) hm (by omega)).symm.trans
    (congrArg _ (lastPrism_face_x hm x y common))

lemma missingComparison_face_y {n missing : ℕ} (hm : missing ≤ n + 1) (x y : K.Simplex (n + 2))
    (common : ∀ j, j ≤ n + 2 → j ≠ missing → K.face (n + 1) j x = K.face (n + 1) j y) :
    K.face (n + 1) (n + 2) (K.missingComparison hm x y common) = K.face (n + 1) missing y := by
  unfold missingComparison
  exact (K.face_face (n + 1) _ (i := missing) (j := n + 2) (by omega) (by omega)).symm.trans
    (congrArg _ (lastPrism_face_y hm x y common))

lemma missingComparison_face_lt {n missing : ℕ} (hm : missing ≤ n + 1) (x y : K.Simplex (n + 2))
    (common : ∀ j, j ≤ n + 2 → j ≠ missing → K.face (n + 1) j x = K.face (n + 1) j y) :
    ∀ i, i ≤ n → K.face (n + 1) i (K.missingComparison hm x y common) =
      K.degen n n (K.face n i (K.face (n + 1) missing x)) := by
  intro i hi
  have h := lastPrism_face_lt hm x y common
  unfold missingComparison
  by_cases hil : i < missing
  · have hm0 : missing - 1 + 1 = missing := by omega
    have h₁ := K.face_face (n + 1) (K.lastPrism hm x y common) (i := i) (j := missing - 1)
      (by omega) (by omega)
    have h₂ := K.face_face n x (i := i) (j := missing - 1) (by omega) (by omega)
    rw [hm0] at h₁ h₂
    rw [h₁, h i (by omega) (by omega)]
    have hd := K.face_degen_lt n (K.face (n + 1) i x) (i := missing - 1) (j := n + 1)
      (by omega) (by omega)
    rw [hd]
    exact congrArg (K.degen n n) h₂.symm
  · have h₁ := K.face_face (n + 1) (K.lastPrism hm x y common) (i := missing) (j := i)
      (by omega) (by omega)
    have h₂ := K.face_face n x (i := missing) (j := i) (by omega) (by omega)
    rw [← h₁, h (i + 1) (by omega) (by omega)]
    have hd := K.face_degen_lt n (K.face (n + 1) (i + 1) x) (i := missing) (j := n + 1)
      (by omega) (by omega)
    rw [hd]
    exact congrArg (K.degen n n) h₂

end Comparison

/-! ### The explicit reflexive back tetrahedron and the explicit witness -/

section Pentagon

variable (K : NKan) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
  (r : K.PathSpace c d) (s : K.PathSpace d e)

lemma pentagonBack_common :
    ∀ j, j ≤ 3 → j ≠ 2 → K.face 2 j (K.pentagonTransportSecond p q r s).simplex =
      K.face 2 j (K.pentagonInnerBackFillerTetrahedronExact p q r s).simplex := by
  intro j hj hn
  have h : j = 0 ∨ j = 1 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl
  · exact (K.pentagonTransportSecond p q r s).face0.trans
      (K.pentagonInnerBackFillerTetrahedronExact p q r s).face0.symm
  · exact (K.pentagonTransportSecond p q r s).face1.trans
      (K.pentagonInnerBackFillerTetrahedronExact p q r s).face1.symm
  · exact (K.pentagonTransportSecond p q r s).face3.trans
      (K.pentagonInnerBackFillerTetrahedronExact p q r s).face3.symm

/-- The definite simplex of the reflexive back tetrahedron. -/
def pentagonBackSimplex : K.Simplex 3 :=
  K.missingComparison (n := 1) (missing := 2) (by omega)
    (K.pentagonTransportSecond p q r s).simplex
    (K.pentagonInnerBackFillerTetrahedronExact p q r s).simplex (pentagonBack_common K p q r s)

/-- **Explicit reflexive back tetrahedron**, with exactly the boundary of
`KanComplex.pentagonReflexiveBackTetrahedron`. -/
def pentagonBackExplicit :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).toTriangle
      (K.pentagonRightBackTriangle p q r s)
      (K.pentagonInnerBackTriangle p q r s) where
  simplex := pentagonBackSimplex K p q r s
  face0 := by
    have h := missingComparison_face_lt (K := K) (n := 1) (missing := 2) (by omega)
      (K.pentagonTransportSecond p q r s).simplex
      (K.pentagonInnerBackFillerTetrahedronExact p q r s).simplex
      (pentagonBack_common K p q r s) 0 (by omega)
    unfold pentagonBackSimplex
    rw [h, (K.pentagonTransportSecond p q r s).face2, (K.pentagonRightBackTriangle p q r s).face0]
    rfl
  face1 := by
    have h := missingComparison_face_lt (K := K) (n := 1) (missing := 2) (by omega)
      (K.pentagonTransportSecond p q r s).simplex
      (K.pentagonInnerBackFillerTetrahedronExact p q r s).simplex
      (pentagonBack_common K p q r s) 1 (by omega)
    unfold pentagonBackSimplex
    rw [h, (K.pentagonTransportSecond p q r s).face2, (K.pentagonRightBackTriangle p q r s).face1]
    rfl
  face2 := by
    unfold pentagonBackSimplex
    rw [missingComparison_face_x]
    exact (K.pentagonTransportSecond p q r s).face2
  face3 := by
    unfold pentagonBackSimplex
    rw [missingComparison_face_y]
    exact (K.pentagonInnerBackFillerTetrahedronExact p q r s).face2

/-- The explicit back contraction fed to `pentagonPath3OfBackComparisonReflPath3`. -/
def pentagonBackContractExplicit :
    K.Path3
      (K.trianglePath2 (K.pentagonInnerBackTriangle p q r s) (K.pentagonRightBackTriangle p q r s))
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)) :=
  K.tetrahedronPath3 (K.pentagonInnerBackComparisonTetrahedron p q r s)
    (pentagonBackExplicit K p q r s)

/-- The exact selected pentagon witness, with the chosen back tetrahedron replaced by the
explicit one. -/
noncomputable def pentagonWitnessExplicit : FixedRecipe.PentagonWitness K p q r s :=
  K.pentagonPath3OfBackComparisonReflPath3 p q r s (pentagonBackContractExplicit K p q r s)

/-- The exact front-refl seed from the explicit witness. -/
noncomputable def frontSeedFS2Explicit :
    K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s))) :=
  FixedRecipe.frontOfPentagon K p q r s (pentagonWitnessExplicit K p q r s)

/-- The repository's native witness is the same construction, applied to a chosen reflexive back
tetrahedron. -/
lemma pentagonWitness_native_eq :
    K.pentagonWitness_native p q r s =
      K.pentagonPath3OfBackComparisonReflPath3 p q r s
        (K.tetrahedronPath3 (K.pentagonInnerBackComparisonTetrahedron p q r s)
          (Classical.choice (K.pentagonReflexiveBackTetrahedron p q r s))) := rfl

/-- The native adapter's selected witnesses, now without a `Nonempty` input. -/
theorem fixedRecipe_explicitWitnesses (K : NKan) : FixedRecipe.ReflectsFrontSeedRoutes K where
  mixed := fun {_ _ _ _} p {_ _} η r => ⟨K.mixedWitness_native p η r⟩
  pentagon p q r s := ⟨pentagonWitnessExplicit K p q r s⟩

end Pentagon

/-! ### Appendix B view of the native pentagon adapters -/

section ShellView

variable {K : NKan}

/-- The native `fillFour` adapter is the chosen filler of the horn of a compatible fixed shell
with the same faces. -/
lemma fillFour_eq_fill_horn (D : Shell K.toSimplicialSet 2) {k : ℕ} (hk : k ≤ 4)
    (compat : ∀ i j, i ≤ 4 → j ≤ 4 → i ≠ k → j ≠ k → i < j →
      K.face 2 i (D.facet j) = K.face 2 (j - 1) (D.facet i)) :
    (fillFour K k hk D.facet compat).val = K.fill (D.horn k hk) := rfl

/-- The output face depends only on the faces away from the missing index. -/
lemma Shell.output_congr (D E : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 2)
    (h : ∀ i, i ≠ k → D.facet i = E.facet i) : Shell.output K D k hk = Shell.output K E k hk := by
  unfold Shell.output
  congr 2
  exact horn_ext fun i hi => h i hi

/-- The faces `0, 1, 3, 4` (and the out-of-range default) used by `pentagonTransportFirst`. -/
def pentagonFirstFaces {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) (i : ℕ) : K.Simplex 3 :=
  if i = 0 then (K.whiskerLeftCompTriangleFillerTetrahedronExact q r s).simplex
  else if i = 1 then (K.assocTriangleFillerTetrahedron (K.compPath p q) r s).simplex
  else if i = 3 then (K.pentagonRightBackFillerTetrahedronExact p q r s).simplex
  else (K.assocTriangleFillerTetrahedron p q r).simplex

/-- **The first pentagon transport is a shell output.** For every compatible fixed shell `D` whose
faces away from `2` are those of the adapter, the adapter's result is `Shell.output K D 2`. -/
lemma pentagonTransportFirst_eq_output {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (D : Shell K.toSimplicialSet 2) (h : ∀ i, i ≠ 2 → D.facet i = pentagonFirstFaces p q r s i) :
    (K.pentagonTransportFirst p q r s).simplex = Shell.output K D 2 (by omega) := by
  dsimp only [KanComplex.pentagonTransportFirst, fillFour, Shell.output]
  congr 2
  apply horn_ext
  intro i hi
  exact (h i hi).symm

/-- The horn of the first pentagon transport (the `fillFour` horn), as a definition. -/
def pentagonFirstHorn {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : Horn K.toSimplicialSet 3 2 where
  missing_le := by omega
  facet i _ := pentagonFirstFaces p q r s i
  compatibility := by
    let A := K.whiskerLeftCompTriangleFillerTetrahedronExact q r s
    let B := K.assocTriangleFillerTetrahedron (K.compPath p q) r s
    let C := K.pentagonRightBackFillerTetrahedronExact p q r s
    let D := K.assocTriangleFillerTetrahedron p q r
    intro i j hi hj hn hnj hlt
    have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
        (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by omega
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [pentagonFirstFaces] using B.face0.trans A.face0.symm
    · simpa [pentagonFirstFaces] using C.face0.trans A.face2.symm
    · simpa [pentagonFirstFaces] using D.face0.trans A.face3.symm
    · simpa [pentagonFirstFaces] using C.face1.trans B.face2.symm
    · simpa [pentagonFirstFaces] using D.face1.trans B.face3.symm
    · simpa [pentagonFirstFaces] using D.face3.trans C.face3.symm

/-- A compatible fixed shell satisfying the hypothesis of `pentagonTransportFirst_eq_output`: the
shell of the chosen filler of `pentagonFirstHorn`, with the adapter's default beyond index `4`. -/
def pentagonFirstShell {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : Shell K.toSimplicialSet 2 :=
  (Shell.ofSimplex (K.fill (pentagonFirstHorn p q r s))).withDefault
    (K.assocTriangleFillerTetrahedron p q r).simplex

lemma pentagonFirstShell_facet {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    ∀ i, i ≠ 2 → (pentagonFirstShell p q r s).facet i = pentagonFirstFaces p q r s i := by
  intro i hi
  by_cases h : i ≤ 4
  · rw [pentagonFirstShell, Shell.withDefault_facet_of_le _ _ h]
    exact K.fill_spec (pentagonFirstHorn p q r s) h hi
  · rw [pentagonFirstShell, Shell.withDefault_facet_of_lt _ _ (by omega)]
    simp [pentagonFirstFaces, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 3 by omega]

/-- The adapter's result is a face of an actual `4`-simplex whose other faces are the four
prescribed tetrahedra. -/
lemma pentagonTransportFirst_eq_face {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    (K.pentagonTransportFirst p q r s).simplex = (pentagonFirstShell p q r s).facet 2 := by
  rw [pentagonTransportFirst_eq_output p q r s _ (pentagonFirstShell_facet p q r s),
    pentagonFirstShell, Shell.withDefault_facet_of_le _ _ (by omega)]
  unfold Shell.output
  congr 2
  exact horn_ext fun i hi => pentagonFirstShell_facet p q r s i hi

/-- Consequently (Appendix B, both directions) such a shell has a filler iff its prescribed face
`2` is joined to the adapter's transported tetrahedron by a track. -/
theorem pentagonFirst_fillable_iff {a b c d e : K.Obj} (p : K.PathSpace a b)
    (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
    (D : Shell K.toSimplicialSet 2) (h : ∀ i, i ≠ 2 → D.facet i = pentagonFirstFaces p q r s i) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, IsTrack K.toSimplicialSet (D.facet 2) (K.pentagonTransportFirst p q r s).simplex T := by
  rw [pentagonTransportFirst_eq_output p q r s D h]
  exact Shell.fillable_iff D (k := 2) (by omega)

end ShellView

/-! ### Strict naturality -/

namespace Hom

variable {K L : NKan} (F : Hom K L)

lemma lastPrism_map {n missing : ℕ} (hm : missing ≤ n) (x y : K.Simplex (n + 1))
    (common : ∀ j, j ≤ n + 1 → j ≠ missing → K.face n j x = K.face n j y)
    (common' : ∀ j, j ≤ n + 1 → j ≠ missing →
      L.face n j (F.map (n + 1) x) = L.face n j (F.map (n + 1) y)) :
    F.map (n + 2) (K.lastPrism hm x y common) =
      L.lastPrism hm (F.map (n + 1) x) (F.map (n + 1) y) common' := by
  unfold lastPrism
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro j hj
  simp only [hornMap, lastPrismHorn]
  split_ifs
  · rfl
  · rfl
  · rw [F.map_degen n n _ le_rfl, F.map_face n j x (by omega)]
  · rfl

lemma missingComparison_map {n missing : ℕ} (hm : missing ≤ n + 1) (x y : K.Simplex (n + 2))
    (common : ∀ j, j ≤ n + 2 → j ≠ missing → K.face (n + 1) j x = K.face (n + 1) j y)
    (common' : ∀ j, j ≤ n + 2 → j ≠ missing →
      L.face (n + 1) j (F.map (n + 2) x) = L.face (n + 1) j (F.map (n + 2) y)) :
    F.map (n + 2) (K.missingComparison hm x y common) =
      L.missingComparison hm (F.map (n + 2) x) (F.map (n + 2) y) common' := by
  unfold missingComparison
  rw [F.map_face (n + 2) missing _ (by omega), lastPrism_map F hm x y common common']

section Recipes

variable {a b c d e : K.Obj} {a' b' c' d' e' : L.Obj}

lemma symmTetrahedron_map {p q : K.PathSpace a b} (α : K.Path2 p q)
    {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q') (hb : b' = F.map 0 b)
    (hp : p'.simplex = F.map 1 p.simplex) (hα : α'.simplex = F.map 2 α.simplex) :
    (L.symmTetrahedron α').simplex = F.map 3 (K.symmTetrahedron α).simplex := by
  dsimp only [KanComplex.symmTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath2_map _ _ (F.reflPath_map b b' hb)
  · exact F.reflPath2_map _ _ hp
  · exact hα

lemma reflTriangleTetrahedron_map {p : K.PathSpace a b} {m : K.PathSpace a c}
    {q : K.PathSpace b c} (τ : K.Triangle p m q)
    {p' : L.PathSpace a' b'} {m' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ' : L.Triangle p' m' q') (hτ : τ'.simplex = F.map 2 τ.simplex) :
    (L.reflTriangleTetrahedron τ').simplex = F.map 3 (K.reflTriangleTetrahedron τ).simplex := by
  change L.degen 2 2 τ'.simplex = F.map 3 (K.degen 2 2 τ.simplex)
  rw [hτ, F.map_degen 2 2 _ (by omega)]

lemma triangleComparisonTetrahedron_map {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' m' q') (τ₂' : L.Triangle p' n' q')
    (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex) :
    (L.triangleComparisonTetrahedron τ₁' τ₂').simplex =
      F.map 3 (K.triangleComparisonTetrahedron τ₁ τ₂).simplex :=
  F.triangleComparisonSimplex_map τ₁ τ₂ τ₁' τ₂' hq h₁ h₂

lemma triangleComparisonInverseExact_map {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' m' q') (τ₂' : L.Triangle p' n' q')
    (hc : c' = F.map 0 c) (hm : m'.simplex = F.map 1 m.simplex)
    (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex) :
    (L.triangleComparisonInverseExact τ₁' τ₂').simplex =
      F.map 3 (K.triangleComparisonInverseExact τ₁ τ₂).simplex := by
  dsimp only [KanComplex.triangleComparisonInverseExact]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath3_map _ _ (F.reflPath2_map _ _ hq)
  · exact F.symmTetrahedron_map _ _ hc hm (F.trianglePath2_map _ _ _ _ hq h₁ h₂)
  · exact F.reflTriangleTetrahedron_map _ _ h₁
  · exact F.triangleComparisonTetrahedron_map _ _ _ _ hq h₁ h₂

lemma duplicatedMiddle_map {p : K.PathSpace a b} {q : K.PathSpace b c} {r : K.PathSpace a c}
    (T : K.Triangle p r q) {p' : L.PathSpace a' b'} {q' : L.PathSpace b' c'}
    {r' : L.PathSpace a' c'} (T' : L.Triangle p' r' q') (hT : T'.simplex = F.map 2 T.simplex) :
    (duplicatedMiddle L T').simplex = F.map 3 (duplicatedMiddle K T).simplex := by
  change L.degen 2 1 T'.simplex = F.map 3 (K.degen 2 1 T.simplex)
  rw [hT, F.map_degen 2 1 _ (by omega)]

lemma assocTriangleFillerTetrahedron_map (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (p' : L.PathSpace a' b') (q' : L.PathSpace b' c')
    (r' : L.PathSpace c' d') (hp : p'.simplex = F.map 1 p.simplex)
    (hq : q'.simplex = F.map 1 q.simplex) (hr : r'.simplex = F.map 1 r.simplex) :
    (L.assocTriangleFillerTetrahedron p' q' r').simplex =
      F.map 3 (K.assocTriangleFillerTetrahedron p q r).simplex := by
  dsimp only [KanComplex.assocTriangleFillerTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.compTriangle_map _ _ _ _ hq hr
  · exact F.compTriangle_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr
  · exact F.compTriangle_map _ _ _ _ hp hq

lemma whiskerRightTriangleFillerTetrahedron_map {p q : K.PathSpace a b} (α : K.Path2 p q)
    (r : K.PathSpace b c) {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q')
    (r' : L.PathSpace b' c') (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex)
    (hα : α'.simplex = F.map 2 α.simplex) (hr : r'.simplex = F.map 1 r.simplex) :
    (L.whiskerRightTriangleFillerTetrahedron α' r').simplex =
      F.map 3 (K.whiskerRightTriangleFillerTetrahedron α r).simplex := by
  dsimp only [KanComplex.whiskerRightTriangleFillerTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.sourceDegenerateTriangle_map _ _ hr
  · exact F.compTriangle_map _ _ _ _ hp hr
  · exact F.symmPath2_map _ _ hb hp hα

section Exact

variable (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
  (p' : L.PathSpace a' b') (q' : L.PathSpace b' c') (r' : L.PathSpace c' d')
  (s' : L.PathSpace d' e')
  (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex)
  (hr : r'.simplex = F.map 1 r.simplex) (hs : s'.simplex = F.map 1 s.simplex)
include hp hq hr hs

omit hp in
lemma whiskerLeftCompTriangleExact_map :
    (L.whiskerLeftCompTriangleExact q' r' s').simplex =
      F.map 2 (K.whiskerLeftCompTriangleExact q r s).simplex := by
  dsimp only [KanComplex.whiskerLeftCompTriangleExact]
  rw [F.map_face 2 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftCompHornExact]
  split_ifs
  · exact F.compTriangle_map _ _ _ _ hr hs
  · exact F.compTriangle_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs)
  · exact F.compTriangle_map _ _ _ _ hq hr

omit hp in
lemma whiskerLeftCompTriangleFillerTetrahedronExact_map :
    (L.whiskerLeftCompTriangleFillerTetrahedronExact q' r' s').simplex =
      F.map 3 (K.whiskerLeftCompTriangleFillerTetrahedronExact q r s).simplex := by
  dsimp only [KanComplex.whiskerLeftCompTriangleFillerTetrahedronExact]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftCompHornExact]
  split_ifs
  · exact F.compTriangle_map _ _ _ _ hr hs
  · exact F.compTriangle_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs)
  · exact F.compTriangle_map _ _ _ _ hq hr

lemma pentagonRightBackFillerTetrahedronExact_map :
    (L.pentagonRightBackFillerTetrahedronExact p' q' r' s').simplex =
      F.map 3 (K.pentagonRightBackFillerTetrahedronExact p q r s).simplex := by
  dsimp only [KanComplex.pentagonRightBackFillerTetrahedronExact]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonRightBackHornExact]
  split_ifs
  · exact F.compTriangle_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs)
  · exact F.assocTriangle_map _ _ _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr hs
  · exact F.compTriangle_map _ _ _ _ hp hq

lemma pentagonInnerBackFillerTetrahedronExact_map (hd : d' = F.map 0 d) :
    (L.pentagonInnerBackFillerTetrahedronExact p' q' r' s').simplex =
      F.map 3 (K.pentagonInnerBackFillerTetrahedronExact p q r s).simplex := by
  dsimp only [KanComplex.pentagonInnerBackFillerTetrahedronExact]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonInnerBackHornExact]
  split_ifs
  · exact F.whiskerLeftCompTriangleExact_map q r s q' r' s' hq hr hs
  · exact F.whiskerRightTriangle_map _ _ _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr)
      (F.associatorPath2_map _ _ _ _ _ _ hp hq hr) hs
  · exact F.compTriangle_map _ _ _ _ hp (F.compPath_map _ _ _ _ hq hr)

lemma pentagonTransportFirst_map :
    (L.pentagonTransportFirst p' q' r' s').simplex =
      F.map 3 (K.pentagonTransportFirst p q r s).simplex := by
  dsimp only [KanComplex.pentagonTransportFirst, fillFour]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.whiskerLeftCompTriangleFillerTetrahedronExact_map q r s q' r' s' hq hr hs
  · exact F.assocTriangleFillerTetrahedron_map _ _ _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr hs
  · exact F.pentagonRightBackFillerTetrahedronExact_map p q r s p' q' r' s' hp hq hr hs
  · exact F.assocTriangleFillerTetrahedron_map _ _ _ _ _ _ hp hq hr

lemma pentagonTransportSecond_map (hd : d' = F.map 0 d) :
    (L.pentagonTransportSecond p' q' r' s').simplex =
      F.map 3 (K.pentagonTransportSecond p q r s).simplex := by
  dsimp only [KanComplex.pentagonTransportSecond, fillFour]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.duplicatedMiddle_map _ _ (F.whiskerLeftCompTriangleExact_map q r s q' r' s' hq hr hs)
  · exact F.whiskerRightTriangleFillerTetrahedron_map _ _ _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr)
      (F.associatorPath2_map _ _ _ _ _ _ hp hq hr) hs
  · exact F.pentagonTransportFirst_map p q r s p' q' r' s' hp hq hr hs
  · exact F.triangleComparisonInverseExact_map _ _ _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr) (F.compPath_map _ _ _ _ hq hr)
      (F.assocTriangle_map _ _ _ _ _ _ hp hq hr)
      (F.compTriangle_map _ _ _ _ hp (F.compPath_map _ _ _ _ hq hr))

lemma pentagonBackSimplex_map (hd : d' = F.map 0 d) :
    pentagonBackSimplex L p' q' r' s' = F.map 3 (pentagonBackSimplex K p q r s) := by
  unfold pentagonBackSimplex
  have hA := F.pentagonTransportSecond_map p q r s p' q' r' s' hp hq hr hs hd
  have hB := F.pentagonInnerBackFillerTetrahedronExact_map p q r s p' q' r' s' hp hq hr hs hd
  have common' : ∀ j, j ≤ 3 → j ≠ 2 →
      L.face 2 j (F.map 3 (K.pentagonTransportSecond p q r s).simplex) =
        L.face 2 j (F.map 3 (K.pentagonInnerBackFillerTetrahedronExact p q r s).simplex) := by
    rw [← hA, ← hB]
    exact pentagonBack_common L p' q' r' s'
  rw [missingComparison_map F (n := 1) (missing := 2) (by omega) _ _ _ common']
  congr 1

/-- **Strict naturality of the explicit reflexive back tetrahedron.** -/
lemma pentagonBackExplicit_map (hd : d' = F.map 0 d) :
    (pentagonBackExplicit L p' q' r' s').simplex =
      F.map 3 (pentagonBackExplicit K p q r s).simplex :=
  F.pentagonBackSimplex_map p q r s p' q' r' s' hp hq hr hs hd

lemma pentagonInnerBackComparisonTetrahedron_map (hd : d' = F.map 0 d) :
    (L.pentagonInnerBackComparisonTetrahedron p' q' r' s').simplex =
      F.map 3 (K.pentagonInnerBackComparisonTetrahedron p q r s).simplex :=
  F.triangleComparisonTetrahedron_map _ _ _ _ (F.compPath_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs))
    (F.pentagonInnerBackTriangle_map p q r s p' q' r' s' hp hq hr hs hd)
    (F.pentagonRightBackTriangle_map p q r s p' q' r' s' hp hq hr hs)

end Exact

lemma tetrahedronPath3_map {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c}
    {p02 p03 : K.PathSpace a c} {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3)
    {p01' : L.PathSpace a' b'} {p12' p13' : L.PathSpace b' c'}
    {p02' p03' : L.PathSpace a' c'} {γ' : L.Path2 p12' p13'} {α' β' : L.Path2 p02' p03'}
    {τ2' : L.Triangle p01' p03' p13'} {τ3' : L.Triangle p01' p02' p12'}
    (ω₁' : L.Tetrahedron γ'.toTriangle α'.toTriangle τ2' τ3')
    (ω₂' : L.Tetrahedron γ'.toTriangle β'.toTriangle τ2' τ3')
    (hγ : γ'.simplex = F.map 2 γ.simplex) (hτ3 : τ3'.simplex = F.map 2 τ3.simplex)
    (h₁ : ω₁'.simplex = F.map 3 ω₁.simplex) (h₂ : ω₂'.simplex = F.map 3 ω₂.simplex) :
    (L.tetrahedronPath3 ω₁' ω₂').simplex = F.map 3 (K.tetrahedronPath3 ω₁ ω₂).simplex := by
  dsimp only [KanComplex.tetrahedronPath3, KanComplex.tetrahedronPath3Simplex]
  rw [F.map_face 3 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.tetrahedronPath3Horn]
  split_ifs
  · exact F.reflPath3_map _ _ hγ
  · exact h₂
  · exact h₁
  · exact F.reflTriangleTetrahedron_map _ _ hτ3

/-- **Strict naturality of the explicit back contraction**: the only input of
`pentagonPath3OfBackComparisonReflPath3` that `pentagonWitness_native` obtains by choice. -/
lemma pentagonBackContractExplicit_map (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (p' : L.PathSpace a' b') (q' : L.PathSpace b' c') (r' : L.PathSpace c' d')
    (s' : L.PathSpace d' e')
    (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex)
    (hr : r'.simplex = F.map 1 r.simplex) (hs : s'.simplex = F.map 1 s.simplex)
    (hd : d' = F.map 0 d) :
    (pentagonBackContractExplicit L p' q' r' s').simplex =
      F.map 3 (pentagonBackContractExplicit K p q r s).simplex :=
  F.tetrahedronPath3_map _ _ _ _
    (F.reflPath2_map _ _ (F.compPath_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs)))
    (F.pentagonInnerBackTriangle_map p q r s p' q' r' s' hp hq hr hs hd)
    (F.pentagonInnerBackComparisonTetrahedron_map p q r s p' q' r' s' hp hq hr hs hd)
    (F.pentagonBackExplicit_map p q r s p' q' r' s' hp hq hr hs hd)

end Recipes

end Hom

end NKan

end NaturalCoherence
