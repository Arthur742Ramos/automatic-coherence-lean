import NaturalCoherence.FixedPentagon

/-!
# Fixed shells: the last missing index, and boundaries of `1`-simplices

`FixedShells.lean` proves the two directions of the filling criterion for a compatible fixed shell
(`Shell.fillable_iff`) when the missing index is `k ≤ m + 1`. Its tracks have the "last-vertex"
shape, which cannot be used at the last index `k = m + 2`. This file treats that index with
first-vertex tracks, and treats boundaries of `1`-simplices (pairs of vertices).

* `IsFirstTrack S src tgt T`: an `(m + 2)`-simplex with `d₀ T = src`, `d₁ T = tgt`, and
  `d_i T = s₀ (d_{i-1} src)` for `2 ≤ i ≤ m + 2`.
* `Shell.fillerOfFirstTrack`: the last face `d₀` of the chosen filler of an outer horn missing `0`,
  whose faces are the first horn filler, the degeneracies `s₀ D_{i-1}` and the track.
  `fillerOfFirstTrack_isFiller`: it has exactly the prescribed faces.
* `Shell.firstTrackOfFiller`: from a filler, an explicit first-vertex track (one more generic
  horn, missing the last index). `firstTrackOfFiller_isFirstTrack`.
* `Shell.fillable_iff_last`: **both directions at `k = m + 2`**.
* Strict naturality under choice-preserving maps: `Shell.fillerOfFirstTrack_map`,
  `Shell.firstTrackOfFiller_map`.
* `EdgeShell S`: two vertices; `EdgeShell.fillable_iff` (both directions, missing index `0`,
  explicit filler `EdgeShell.fillerOfTrack`), `EdgeShell.fillable_iff_last` (missing index `1`),
  and strict naturality `EdgeShell.fillerOfTrack_map`.
* `Shell.fillable_iff_any`: for every `k ≤ m + 2`, fillable iff a track of the shape that fits
  `k` joins `D_k` to the output face.
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

namespace NKan

/-- A first-vertex track from `src` to `tgt`. -/
def IsFirstTrack (S : SimplicialSet) {m : ℕ} (src tgt : S.Simplex (m + 1)) (T : S.Simplex (m + 2)) :
    Prop :=
  S.face (m + 1) 0 T = src ∧ S.face (m + 1) 1 T = tgt ∧
    ∀ i, 2 ≤ i → i ≤ m + 2 → S.face (m + 1) i T = S.degen m 0 (S.face m (i - 1) src)

section Faces

variable {S : SimplicialSet} {m : ℕ}

lemma face_zero_degen_zero (σ : S.Simplex (m + 1)) : S.face (m + 1) 0 (S.degen (m + 1) 0 σ) = σ :=
  S.face_degen_eq m σ (i := 0) (by omega)

lemma face_one_degen_zero (σ : S.Simplex (m + 1)) : S.face (m + 1) 1 (S.degen (m + 1) 0 σ) = σ :=
  S.face_degen_succ m σ (i := 0) (by omega)

lemma face_degen_zero_of_two_le (σ : S.Simplex (m + 1)) {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ m + 2) :
    S.face (m + 1) i (S.degen (m + 1) 0 σ) = S.degen m 0 (S.face m (i - 1) σ) :=
  S.face_degen_gt m σ (i := i) (j := 0) (by omega) hi

end Faces

namespace Shell

variable {m : ℕ}

section Kan

variable {K : NKan}

/-! ### Backward direction at the last index -/

/-- Faces of the outer horn (missing `0`) built from a first-vertex track. -/
def firstTrackFacet (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2)) (i : ℕ) :
    K.Simplex (m + 2) :=
  if i = m + 3 then T
  else if 2 ≤ i ∧ i ≤ m + 2 then K.degen (m + 1) 0 (D.facet (i - 1))
  else K.fill (D.horn (m + 2) le_rfl)

lemma firstTrackFacet_top (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2)) :
    firstTrackFacet D T (m + 3) = T := by simp [firstTrackFacet]

lemma firstTrackFacet_mid (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2)) {i : ℕ}
    (h2 : 2 ≤ i) (hi : i ≤ m + 2) :
    firstTrackFacet D T i = K.degen (m + 1) 0 (D.facet (i - 1)) := by
  simp [firstTrackFacet, show i ≠ m + 3 by omega, h2, hi]

lemma firstTrackFacet_one (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2)) :
    firstTrackFacet D T 1 = K.fill (D.horn (m + 2) le_rfl) := by
  simp [firstTrackFacet]

/-- The outer horn, missing `0`. -/
def firstTrackHorn (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2))
    (hT : IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (output K D (m + 2) le_rfl) T) :
    Horn K.toSimplicialSet (m + 2) 0 where
  missing_le := by omega
  facet i _ := firstTrackFacet D T i
  compatibility := by
    obtain ⟨_, h1, hlt⟩ := hT
    intro i j _ hj hmi _ hij
    change K.face (m + 1) i (firstTrackFacet D T j) =
      K.face (m + 1) (j - 1) (firstTrackFacet D T i)
    rcases Nat.lt_or_ge j (m + 3) with hj3 | hj3
    · -- `j ≤ m + 2`, so `2 ≤ j`
      rw [firstTrackFacet_mid D T (by omega) (by omega)]
      by_cases hi1 : i = 1
      · subst hi1
        rw [firstTrackFacet_one, face_one_degen_zero,
          hornFiller_facet D le_rfl (j - 1) (by omega) (by omega)]
      · rw [firstTrackFacet_mid D T (by omega) (by omega),
          face_degen_zero_of_two_le _ (by omega) (by omega),
          face_degen_zero_of_two_le _ (by omega) (by omega),
          D.incidence (i := i - 1) (j := j - 1) (by omega) (by omega)]
    · obtain rfl : j = m + 3 := by omega
      rw [firstTrackFacet_top, show m + 3 - 1 = m + 2 by omega]
      by_cases hi1 : i = 1
      · subst hi1
        rw [h1, firstTrackFacet_one]
        rfl
      · rw [hlt i (by omega) (by omega), firstTrackFacet_mid D T (by omega) (by omega),
          face_degen_zero_of_two_le _ (by omega) (by omega),
          D.incidence (i := i - 1) (j := m + 2) (by omega) le_rfl]

/-- **Track ⟶ filler at the last index.** -/
def fillerOfFirstTrack (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2))
    (hT : IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (output K D (m + 2) le_rfl) T) :
    K.Simplex (m + 2) :=
  K.face (m + 2) 0 (K.fill (firstTrackHorn D T hT))

theorem fillerOfFirstTrack_isFiller (D : Shell K.toSimplicialSet m) (T : K.Simplex (m + 2))
    (hT : IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (output K D (m + 2) le_rfl) T) :
    D.IsFiller (fillerOfFirstTrack D T hT) := by
  intro i hi
  unfold fillerOfFirstTrack
  rw [← K.face_face (m + 1) _ (i := 0) (j := i) (by omega) hi,
    K.fill_spec (firstTrackHorn D T hT) (i := i + 1) (by omega) (by omega)]
  change K.face (m + 1) 0 (firstTrackFacet D T (i + 1)) = D.facet i
  by_cases h0 : i = 0
  · subst h0
    rw [firstTrackFacet_one, hornFiller_facet D le_rfl 0 (by omega) (by omega)]
  · by_cases hl : i = m + 2
    · subst hl
      rw [firstTrackFacet_top]
      exact hT.1
    · rw [firstTrackFacet_mid D T (by omega) (by omega), face_zero_degen_zero]
      simp

/-! ### Forward direction at the last index -/

/-- Faces of the comparison horn (missing the last index) built from a filler `v`. -/
def firstCompFacet (D : Shell K.toSimplicialSet m) (v : K.Simplex (m + 2)) (i : ℕ) :
    K.Simplex (m + 2) :=
  if i = 1 then K.fill (D.horn (m + 2) le_rfl)
  else if 2 ≤ i ∧ i ≤ m + 2 then K.degen (m + 1) 0 (D.facet (i - 1))
  else v

lemma firstCompFacet_zero (D : Shell K.toSimplicialSet m) (v : K.Simplex (m + 2)) :
    firstCompFacet D v 0 = v := by simp [firstCompFacet]

lemma firstCompFacet_one (D : Shell K.toSimplicialSet m) (v : K.Simplex (m + 2)) :
    firstCompFacet D v 1 = K.fill (D.horn (m + 2) le_rfl) := by simp [firstCompFacet]

lemma firstCompFacet_mid (D : Shell K.toSimplicialSet m) (v : K.Simplex (m + 2)) {i : ℕ}
    (h2 : 2 ≤ i) (hi : i ≤ m + 2) :
    firstCompFacet D v i = K.degen (m + 1) 0 (D.facet (i - 1)) := by
  simp [firstCompFacet, show i ≠ 1 by omega, h2, hi]

/-- The comparison horn, missing `m + 3`. -/
def firstCompHorn (D : Shell K.toSimplicialSet m) {v : K.Simplex (m + 2)} (hv : D.IsFiller v) :
    Horn K.toSimplicialSet (m + 2) (m + 3) where
  missing_le := le_rfl
  facet i _ := firstCompFacet D v i
  compatibility := by
    intro i j _ hj _ hmj hij
    change K.face (m + 1) i (firstCompFacet D v j) = K.face (m + 1) (j - 1) (firstCompFacet D v i)
    by_cases hj1 : j = 1
    · subst hj1
      obtain rfl : i = 0 := by omega
      rw [firstCompFacet_one, firstCompFacet_zero, hornFiller_facet D le_rfl 0 (by omega) (by omega),
        hv 0 (by omega)]
    · rw [firstCompFacet_mid D v (by omega) (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [firstCompFacet_zero, face_zero_degen_zero, hv (j - 1) (by omega)]
      · by_cases hi1 : i = 1
        · subst hi1
          rw [firstCompFacet_one, face_one_degen_zero,
            hornFiller_facet D le_rfl (j - 1) (by omega) (by omega)]
        · rw [firstCompFacet_mid D v (by omega) (by omega),
            face_degen_zero_of_two_le _ (by omega) (by omega),
            face_degen_zero_of_two_le _ (by omega) (by omega),
            D.incidence (i := i - 1) (j := j - 1) (by omega) (by omega)]

/-- **Filler ⟶ track at the last index**, explicitly. -/
def firstTrackOfFiller (D : Shell K.toSimplicialSet m) {v : K.Simplex (m + 2)} (hv : D.IsFiller v) :
    K.Simplex (m + 2) :=
  K.face (m + 2) (m + 3) (K.fill (firstCompHorn D hv))

theorem firstTrackOfFiller_isFirstTrack (D : Shell K.toSimplicialSet m) {v : K.Simplex (m + 2)}
    (hv : D.IsFiller v) :
    IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (output K D (m + 2) le_rfl)
      (firstTrackOfFiller D hv) := by
  have key : ∀ i, i ≤ m + 2 → K.face (m + 1) i (firstTrackOfFiller D hv) =
      K.face (m + 1) (m + 2) (firstCompFacet D v i) := by
    intro i hi
    unfold firstTrackOfFiller
    rw [K.face_face (m + 1) _ (i := i) (j := m + 2) hi le_rfl,
      K.fill_spec (firstCompHorn D hv) (i := i) (by omega) (by omega)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [key 0 (by omega), firstCompFacet_zero, hv (m + 2) le_rfl]
  · rw [key 1 (by omega), firstCompFacet_one]
    rfl
  · intro i h2 hi
    rw [key i hi, firstCompFacet_mid D v h2 hi,
      face_degen_zero_of_two_le _ (by omega) le_rfl,
      ← D.incidence (i := i - 1) (j := m + 2) (by omega) le_rfl]

/-- **Both directions at the last index.** -/
theorem fillable_iff_last (D : Shell K.toSimplicialSet m) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (output K D (m + 2) le_rfl) T :=
  ⟨fun ⟨_, hv⟩ => ⟨_, firstTrackOfFiller_isFirstTrack D hv⟩,
    fun ⟨T, hT⟩ => ⟨_, fillerOfFirstTrack_isFiller D T hT⟩⟩

/-- **Every missing index.** For each `k ≤ m + 2` there is a track of the shape fitting `k`. -/
theorem fillable_iff_any (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 2) :
    (∃ v, D.IsFiller v) ↔
      if k ≤ m + 1 then ∃ T, IsTrack K.toSimplicialSet (D.facet k) (output K D k hk) T
      else ∃ T, IsFirstTrack K.toSimplicialSet (D.facet k) (output K D k hk) T := by
  split_ifs with h
  · exact fillable_iff D h
  · obtain rfl : k = m + 2 := by omega
    exact fillable_iff_last D

end Kan

/-! ### Strict naturality -/

section Naturality

variable {K L : NKan} (F : Hom K L)

lemma IsFirstTrack.map {src tgt : K.Simplex (m + 1)} {T : K.Simplex (m + 2)}
    (h : IsFirstTrack K.toSimplicialSet src tgt T) :
    IsFirstTrack L.toSimplicialSet (F.map (m + 1) src) (F.map (m + 1) tgt) (F.map (m + 2) T) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← F.map_face (m + 1) 0 T (by omega), h0]
  · rw [← F.map_face (m + 1) 1 T (by omega), h1]
  · intro i hi2 hi
    rw [← F.map_face (m + 1) i T (by omega), h2 i hi2 hi, F.map_degen m 0 _ (by omega),
      F.map_face m (i - 1) src (by omega)]

lemma isFirstTrack_map (D : Shell K.toSimplicialSet m) {T : K.Simplex (m + 2)}
    (hT : IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (output K D (m + 2) le_rfl) T) :
    IsFirstTrack L.toSimplicialSet ((D.map F).facet (m + 2)) (output L (D.map F) (m + 2) le_rfl)
      (F.map (m + 2) T) := by
  have := IsFirstTrack.map F hT
  rwa [output_map] at this

theorem fillerOfFirstTrack_map (D : Shell K.toSimplicialSet m) {T : K.Simplex (m + 2)}
    (hT : IsFirstTrack K.toSimplicialSet (D.facet (m + 2)) (output K D (m + 2) le_rfl) T) :
    F.map (m + 2) (fillerOfFirstTrack D T hT) =
      fillerOfFirstTrack (D.map F) (F.map (m + 2) T) (isFirstTrack_map F D hT) := by
  unfold fillerOfFirstTrack
  rw [F.map_face (m + 2) 0 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  change F.map (m + 2) (firstTrackFacet D T i) = firstTrackFacet (D.map F) (F.map (m + 2) T) i
  unfold firstTrackFacet
  split_ifs
  · rfl
  · exact F.map_degen (m + 1) 0 _ (by omega)
  · exact fill_horn_map F D le_rfl

theorem firstTrackOfFiller_map (D : Shell K.toSimplicialSet m) {v : K.Simplex (m + 2)}
    (hv : D.IsFiller v) :
    F.map (m + 2) (firstTrackOfFiller D hv) = firstTrackOfFiller (D.map F) (hv.map F) := by
  unfold firstTrackOfFiller
  rw [F.map_face (m + 2) (m + 3) _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  change F.map (m + 2) (firstCompFacet D v i) = firstCompFacet (D.map F) (F.map (m + 2) v) i
  unfold firstCompFacet
  split_ifs
  · exact fill_horn_map F D le_rfl
  · exact F.map_degen (m + 1) 0 _ (by omega)
  · rfl

end Naturality

end Shell

/-! ### Boundaries of `1`-simplices -/

/-- A fixed shell of a `1`-simplex: two vertices, with no incidence constraint. -/
structure EdgeShell (S : SimplicialSet) where
  /-- `facet 0` is the target vertex `d₀`, `facet 1` the source vertex `d₁`. -/
  facet : ℕ → S.Simplex 0

namespace EdgeShell

variable {S : SimplicialSet}

/-- `v` fills the edge shell. -/
def IsFiller (D : EdgeShell S) (v : S.Simplex 1) : Prop :=
  S.face 0 0 v = D.facet 0 ∧ S.face 0 1 v = D.facet 1

/-- The (one-face) horn of an edge shell missing `k`. -/
def horn (D : EdgeShell S) (k : ℕ) (hk : k ≤ 1) : Horn S 0 k where
  missing_le := hk
  facet i _ := D.facet i
  compatibility := trivial

variable {K : NKan}

/-- The output vertex of the chosen filler of the horn missing `k`. -/
def output (D : EdgeShell K.toSimplicialSet) (k : ℕ) (hk : k ≤ 1) : K.Simplex 0 :=
  K.face 0 k (K.fill (D.horn k hk))

/-- **Track ⟶ filler, missing index `0`.** `T` is an edge from `D₀` to the output vertex. -/
def fillerOfTrack (D : EdgeShell K.toSimplicialSet) (T : K.Simplex 1)
    (hT : K.face 0 1 T = D.facet 0 ∧ K.face 0 0 T = output D 0 (by omega)) : K.Simplex 1 :=
  K.face 1 2 (K.fill
    { missing_le := le_rfl
      facet := fun i _ => if i = 0 then T else K.fill (D.horn 0 (by omega))
      compatibility := by
        intro i j _ hj _ hmj hij
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show (1 : ℕ) - 1 = 0 from rfl]
        exact hT.2.symm : Horn K.toSimplicialSet 1 2 })

theorem fillerOfTrack_isFiller (D : EdgeShell K.toSimplicialSet) (T : K.Simplex 1)
    (hT : K.face 0 1 T = D.facet 0 ∧ K.face 0 0 T = output D 0 (by omega)) :
    D.IsFiller (fillerOfTrack D T hT) := by
  unfold fillerOfTrack
  set Λ : Horn K.toSimplicialSet 1 2 := _
  constructor
  · rw [K.face_face 0 _ (i := 0) (j := 1) (by omega) (by omega),
      K.fill_spec Λ (i := 0) (by omega) (by omega)]
    exact hT.1
  · rw [K.face_face 0 _ (i := 1) (j := 1) le_rfl (by omega),
      K.fill_spec Λ (i := 1) (by omega) (by omega)]
    exact K.fill_spec (D.horn 0 (by omega)) (i := 1) le_rfl (by omega)

/-- **Filler ⟶ track, missing index `0`**, via the explicit prism of `FixedPentagon.lean`. -/
theorem exists_track_of_isFiller (D : EdgeShell K.toSimplicialSet) {v : K.Simplex 1}
    (hv : D.IsFiller v) :
    ∃ T, K.face 0 1 T = D.facet 0 ∧ K.face 0 0 T = output D 0 (by omega) := by
  have common : ∀ j, j ≤ 1 → j ≠ 0 →
      K.face 0 j (K.fill (D.horn 0 (by omega))) = K.face 0 j v := by
    intro j hj _
    obtain rfl : j = 1 := by omega
    rw [K.fill_spec (D.horn 0 (by omega)) (i := 1) le_rfl (by omega), hv.2]
    rfl
  let z := K.lastPrism (n := 0) (missing := 0) le_rfl _ v common
  refine ⟨K.face 1 0 z, ?_, ?_⟩
  · have h := K.face_face 0 z (i := 0) (j := 1) (by omega) (by omega)
    rw [← h, lastPrism_face_y, hv.1]
  · have h := K.face_face 0 z (i := 0) (j := 0) le_rfl (by omega)
    rw [← h, lastPrism_face_x]
    rfl

/-- **Both directions** for edge shells, missing index `0`. -/
theorem fillable_iff (D : EdgeShell K.toSimplicialSet) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, K.face 0 1 T = D.facet 0 ∧ K.face 0 0 T = output D 0 (by omega) :=
  ⟨fun ⟨_, hv⟩ => exists_track_of_isFiller D hv,
    fun ⟨T, hT⟩ => ⟨_, fillerOfTrack_isFiller D T hT⟩⟩

/-- **Both directions** for edge shells, missing index `1`: an edge from the output vertex to
`D₁` (a first-vertex track). -/
theorem fillable_iff_last (D : EdgeShell K.toSimplicialSet) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, K.face 0 0 T = D.facet 1 ∧ K.face 0 1 T = output D 1 le_rfl := by
  constructor
  · rintro ⟨v, hv⟩
    -- outer horn missing `2`: faces `v` (index 0) and the first filler (index 1)
    let Λ : Horn K.toSimplicialSet 1 2 :=
      { missing_le := le_rfl
        facet := fun i _ => if i = 1 then K.fill (D.horn 1 le_rfl) else v
        compatibility := by
          intro i j _ hj _ hmj hij
          obtain rfl : i = 0 := by omega
          obtain rfl : j = 1 := by omega
          simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, show (1 : ℕ) - 1 = 0 from rfl]
          rw [K.fill_spec (D.horn 1 le_rfl) (i := 0) (by omega) (by omega), hv.1]
          rfl }
    refine ⟨K.face 1 2 (K.fill Λ), ?_, ?_⟩
    · rw [K.face_face 0 _ (i := 0) (j := 1) (by omega) (by omega),
        K.fill_spec Λ (i := 0) (by omega) (by omega)]
      exact hv.2
    · rw [K.face_face 0 _ (i := 1) (j := 1) le_rfl (by omega),
        K.fill_spec Λ (i := 1) (by omega) (by omega)]
      rfl
  · rintro ⟨T, h0, h1⟩
    -- outer horn missing `0`: faces the first filler (index 1) and `T` (index 2)
    let Λ : Horn K.toSimplicialSet 1 0 :=
      { missing_le := by omega
        facet := fun i _ => if i = 2 then T else K.fill (D.horn 1 le_rfl)
        compatibility := by
          intro i j _ hj hmi _ hij
          obtain rfl : i = 1 := by omega
          obtain rfl : j = 2 := by omega
          simp only [show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl]
          exact h1 }
    refine ⟨K.face 1 0 (K.fill Λ), ?_, ?_⟩
    · rw [← K.face_face 0 _ (i := 0) (j := 0) le_rfl (by omega),
        K.fill_spec Λ (i := 1) (by omega) (by omega)]
      exact K.fill_spec (D.horn 1 le_rfl) (i := 0) (by omega) (by omega)
    · rw [← K.face_face 0 _ (i := 0) (j := 1) (by omega) (by omega),
        K.fill_spec Λ (i := 2) (by omega) (by omega)]
      exact h0

/-- Transport of an edge shell. -/
def map {L : NKan} (F : Hom K L) (D : EdgeShell K.toSimplicialSet) : EdgeShell L.toSimplicialSet :=
  ⟨fun i => F.map 0 (D.facet i)⟩

lemma output_map {L : NKan} (F : Hom K L) (D : EdgeShell K.toSimplicialSet) {k : ℕ} (hk : k ≤ 1) :
    F.map 0 (output D k hk) = output (D.map F) k hk := by
  unfold output
  rw [F.map_face 0 k _ hk, F.map_fill]
  congr 2

/-- **Strict naturality** of the explicit edge filler. -/
theorem fillerOfTrack_map {L : NKan} (F : Hom K L) (D : EdgeShell K.toSimplicialSet)
    (T : K.Simplex 1)
    (hT : K.face 0 1 T = D.facet 0 ∧ K.face 0 0 T = output D 0 (by omega))
    (hT' : L.face 0 1 (F.map 1 T) = (D.map F).facet 0 ∧
      L.face 0 0 (F.map 1 T) = output (D.map F) 0 (by omega)) :
    F.map 1 (fillerOfTrack D T hT) = fillerOfTrack (D.map F) (F.map 1 T) hT' := by
  unfold fillerOfTrack
  rw [F.map_face 1 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · rfl
  · rw [F.map_fill]
    congr 1

end EdgeShell

end NKan

end NaturalCoherence
