import NaturalCoherence.Recipes

/-!
# Compatible fixed shells in the native Kan interface (Appendix B tranche)

A *fixed shell* of dimension `m + 2` in a native simplicial set `S` (the repository's
`ExtensionalKan.SimplicialSet`, `Nat`-indexed faces) is a family of `m + 2 + 1` faces
`D₀, …, D_{m+2} : S.Simplex (m + 1)` satisfying the exact incidence constraints

  `d_i D_j = d_{j-1} D_i`   for `i < j ≤ m + 2`.

The family is stored as a total function `ℕ → S.Simplex (m + 1)` (as in the repository's own
`fillFour`), so the horns cut out of a shell carry the prescribed faces *definitionally*.
Only the indices `≤ m + 2` are constrained or used.

Contents (all over arbitrary compatible shells, no label selection):

* `Shell.ofSimplex`: the faces of an actual `(m + 2)`-simplex form a shell (`face_face`).
* `Shell.IsFiller`, `Shell.isFiller_iff`: a simplex fills a shell iff its own shell agrees with it
  on every in-range index.
* `Shell.horn D k`: the horn of `D` missing `k`; `Shell.horn_facet` is `rfl`.
* `Shell.facet_parallel`: two shells agreeing away from `k` have parallel `k`-th faces.
  `Shell.output D k` (the `k`-th face of the chosen horn filler) is parallel to `D_k`
  (`Shell.output_parallel`), and the actual horn filler agrees with `D` away from `k`
  (`Shell.hornFiller_facet`).
* `IsTrack src tgt T` / `Track`: an `(m + 2)`-simplex with last face `src`, penultimate face
  `tgt`, and the remaining faces the last degeneracies of the boundary of `src` (for `m = 0`
  this is exactly the boundary of a `Path2 src tgt`, see `isTrack_zero_iff`).
* **Both directions** (`Shell.fillable_iff`): for any `k ≤ m + 1`, a compatible shell `D` in a
  native Kan complex has a filler iff there is a track from the prescribed face `D_k` to the
  output face `D.output k` of the chosen horn filler. The backward direction is an explicit
  factorization through generic horn fillers, `Shell.fillerOfTrack`, whose faces are exactly the
  prescribed ones (`Shell.fillerOfTrack_isFiller`); nothing about the output is assumed.
  `Shell.nonempty_track_iff` is the resulting order independence of the chosen missing index.
* **Strict naturality** under choice-preserving maps (`NKan.Hom`, which commute with faces,
  degeneracies and the chosen fillers): `Shell.map`, `Shell.map_ofSimplex`, `Shell.horn_map`,
  `Shell.output_map`, `IsTrack.map`, `Shell.IsFiller.map`, and
  `Shell.fillerOfTrack_map`: the image of the constructed filler is the filler constructed from
  the image data, as an equality of simplices.

Limitation: the backward construction uses a missing index `k ≤ m + 1`; the last index
`k = m + 2` is not treated by `fillerOfTrack` (it is not needed for `fillable_iff`, which only
requires one index).
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

namespace NKan

/-- A compatible fixed shell of dimension `m + 2`: faces `facet i` for `i ≤ m + 2` (the family is
total; indices `> m + 2` are unconstrained and unused) with the exact incidence constraints. -/
structure Shell (S : SimplicialSet) (m : ℕ) where
  facet : ℕ → S.Simplex (m + 1)
  incidence : ∀ {i j : ℕ}, i < j → j ≤ m + 2 →
    S.face m i (facet j) = S.face m (j - 1) (facet i)

namespace Shell

variable {S : SimplicialSet} {m : ℕ}

/-- **Simplex ⟶ shell.** The faces of an actual `(m + 2)`-simplex are a compatible shell. -/
def ofSimplex (w : S.Simplex (m + 2)) : Shell S m where
  facet i := S.face (m + 1) i w
  incidence {i j} hij hj := by
    have h := S.face_face m w (i := i) (j := j - 1) (by omega) (by omega)
    have e : j - 1 + 1 = j := by omega
    rw [e] at h
    exact h

@[simp] lemma ofSimplex_facet (w : S.Simplex (m + 2)) (i : ℕ) :
    (ofSimplex w).facet i = S.face (m + 1) i w := rfl

/-- The same in-range faces, with a prescribed value `x` at the unused indices `> m + 2`. -/
def withDefault (D : Shell S m) (x : S.Simplex (m + 1)) : Shell S m where
  facet i := if i ≤ m + 2 then D.facet i else x
  incidence {i j} hij hj := by
    rw [ite_eq_left hj, ite_eq_left (show i ≤ m + 2 by omega)]
    exact D.incidence hij hj

lemma withDefault_facet_of_le (D : Shell S m) (x : S.Simplex (m + 1)) {i : ℕ} (hi : i ≤ m + 2) :
    (D.withDefault x).facet i = D.facet i := ite_eq_left hi

lemma withDefault_facet_of_lt (D : Shell S m) (x : S.Simplex (m + 1)) {i : ℕ} (hi : m + 2 < i) :
    (D.withDefault x).facet i = x := ite_eq_right (by omega)

/-- `w` fills the shell `D`: every in-range face of `w` is the prescribed one. -/
def IsFiller (D : Shell S m) (w : S.Simplex (m + 2)) : Prop :=
  ∀ i, i ≤ m + 2 → S.face (m + 1) i w = D.facet i

lemma isFiller_ofSimplex (w : S.Simplex (m + 2)) : (ofSimplex w).IsFiller w :=
  fun _ _ => rfl

/-- **Shell ⟷ simplex.** `w` fills `D` iff the shell of `w` agrees with `D` in range. -/
lemma isFiller_iff (D : Shell S m) (w : S.Simplex (m + 2)) :
    D.IsFiller w ↔ ∀ i, i ≤ m + 2 → (ofSimplex w).facet i = D.facet i := Iff.rfl

/-- **Parallel faces.** Two compatible shells that agree away from `k` have `k`-th faces with the
same boundary. -/
lemma facet_parallel (D E : Shell S m) {k : ℕ} (hk : k ≤ m + 2)
    (agree : ∀ i, i ≤ m + 2 → i ≠ k → D.facet i = E.facet i) :
    ∀ i, i ≤ m + 1 → S.face m i (D.facet k) = S.face m i (E.facet k) := by
  intro i hi
  by_cases hik : i < k
  · rw [D.incidence hik hk, E.incidence hik hk, agree i (by omega) (by omega)]
  · have h1 : k < i + 1 := by omega
    have hD := D.incidence h1 (by omega)
    have hE := E.incidence h1 (by omega)
    simp only [Nat.add_sub_cancel] at hD hE
    rw [← hD, ← hE, agree (i + 1) (by omega) (by omega)]

/-- The horn of a shell missing `k`. Its faces are the prescribed ones, definitionally. -/
def horn (D : Shell S m) (k : ℕ) (hk : k ≤ m + 2) : Horn S (m + 1) k where
  missing_le := hk
  facet i _ := D.facet i
  compatibility := by
    intro i j _ hj _ _ hij
    exact D.incidence hij hj

@[simp] lemma horn_facet (D : Shell S m) {k : ℕ} (hk : k ≤ m + 2) (i : ℕ) (h : i ≠ k) :
    (D.horn k hk).facet i h = D.facet i := rfl

end Shell

/-! ### Tracks -/

/-- A track from `src` to `tgt` (both `(m + 1)`-simplices): an `(m + 2)`-simplex whose last face
is `src`, whose penultimate face is `tgt`, and whose other faces are the last degeneracies of the
boundary of `src`. -/
def IsTrack (S : SimplicialSet) {m : ℕ} (src tgt : S.Simplex (m + 1)) (T : S.Simplex (m + 2)) :
    Prop :=
  S.face (m + 1) (m + 2) T = src ∧ S.face (m + 1) (m + 1) T = tgt ∧
    ∀ i, i ≤ m → S.face (m + 1) i T = S.degen m m (S.face m i src)

/-- A bundled track. -/
structure Track (S : SimplicialSet) {m : ℕ} (src tgt : S.Simplex (m + 1)) where
  simplex : S.Simplex (m + 2)
  isTrack : IsTrack S src tgt simplex

/-- In the lowest dimension a track is exactly the boundary of a native `Path2`. -/
lemma isTrack_zero_iff (K : NKan) {a b : K.Obj} (p q : K.PathSpace a b) (T : K.Simplex 2) :
    IsTrack K.toSimplicialSet p.simplex q.simplex T ↔
      (K.face 1 2 T = p.simplex ∧ K.face 1 1 T = q.simplex ∧
        K.face 1 0 T = (K.reflPath b).simplex) := by
  unfold IsTrack
  constructor
  · rintro ⟨h2, h1, h0⟩
    refine ⟨h2, h1, ?_⟩
    rw [h0 0 le_rfl, p.target]
    rfl
  · rintro ⟨h2, h1, h0⟩
    refine ⟨h2, h1, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [h0, p.target]
    rfl

/-- Native `Path2`s are tracks. -/
lemma Path2.isTrack (K : NKan) {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    IsTrack K.toSimplicialSet p.simplex q.simplex α.simplex :=
  (isTrack_zero_iff K p q α.simplex).2 ⟨α.face2, α.face1, α.face0⟩

namespace Shell

variable {m : ℕ}

section Kan

variable (K : NKan)

/-- The output face: the `k`-th face of the chosen filler of the horn of `D` missing `k`. -/
def output (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 2) : K.Simplex (m + 1) :=
  K.face (m + 1) k (K.fill (D.horn k hk))

variable {K}

/-- The chosen horn filler has exactly the prescribed faces away from `k`. -/
lemma hornFiller_facet (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 2) :
    ∀ i, i ≤ m + 2 → i ≠ k → K.face (m + 1) i (K.fill (D.horn k hk)) = D.facet i :=
  fun _ hi h => K.fill_spec (D.horn k hk) hi h

/-- The output face is parallel to the prescribed face: the output boundary is the prescribed
boundary, as an equation of simplices. -/
lemma output_parallel (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 2) :
    ∀ i, i ≤ m + 1 → K.face m i (output K D k hk) = K.face m i (D.facet k) :=
  facet_parallel (ofSimplex (K.fill (D.horn k hk))) D hk (hornFiller_facet D hk)

/-- The faces of the outer horn used to build a filler from a track. -/
def trackFacet (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 2)
    (T : K.Simplex (m + 2)) (i : ℕ) : K.Simplex (m + 2) :=
  if i = k then T
  else if i ≤ m + 1 then K.degen (m + 1) (m + 1) (D.facet i)
  else K.fill (D.horn k hk)

lemma degen_last_face_lt (σ : K.Simplex (m + 1)) {i : ℕ} (hi : i ≤ m) :
    K.face (m + 1) i (K.degen (m + 1) (m + 1) σ) = K.degen m m (K.face m i σ) := by
  have h := K.face_degen_lt m σ (i := i) (j := m + 1) (by omega) (by omega)
  simpa using h

lemma trackFacet_self (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 2)
    (T : K.Simplex (m + 2)) : trackFacet D k hk T k = T := by
  simp [trackFacet]

lemma trackFacet_low (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 2)
    (T : K.Simplex (m + 2)) (i : ℕ) (hik : i ≠ k) (hi : i ≤ m + 1) :
    trackFacet D k hk T i = K.degen (m + 1) (m + 1) (D.facet i) := by
  simp [trackFacet, hik, hi]

lemma trackFacet_top (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 2)
    (T : K.Simplex (m + 2)) (i : ℕ) (hik : i ≠ k) (hi : ¬ i ≤ m + 1) :
    trackFacet D k hk T i = K.fill (D.horn k hk) := by
  simp [trackFacet, hik, hi]

/-- The outer horn (dimension `m + 3`, missing the last index) whose last face is the filler. -/
def trackHorn (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 1)
    (T : K.Simplex (m + 2)) (hT : IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T) :
    Horn K.toSimplicialSet (m + 2) (m + 3) where
  missing_le := le_rfl
  facet i _ := trackFacet D k (by omega) T i
  compatibility := by
    obtain ⟨_, htgt, hlt⟩ := hT
    intro i j _ hj _ hmj hij
    change K.face (m + 1) i (trackFacet D k _ T j) = K.face (m + 1) (j - 1) (trackFacet D k _ T i)
    rcases Nat.lt_or_ge j (m + 2) with hjl | hjl
    · -- `j ≤ m + 1`
      by_cases hjk : j = k
      · subst hjk
        rw [trackFacet_self, trackFacet_low D _ _ T i (by omega) (by omega),
          hlt i (by omega), degen_last_face_lt _ (by omega), D.incidence hij (by omega)]
      · by_cases hik : i = k
        · subst hik
          rw [trackFacet_self, trackFacet_low D _ _ T j hjk (by omega),
            degen_last_face_lt _ (by omega), hlt (j - 1) (by omega), D.incidence hij (by omega)]
        · rw [trackFacet_low D _ _ T j hjk (by omega), trackFacet_low D _ _ T i hik (by omega),
            degen_last_face_lt _ (by omega), degen_last_face_lt _ (by omega),
            D.incidence hij (by omega)]
    · -- `j = m + 2`: the face is the chosen horn filler
      obtain rfl : j = m + 2 := by omega
      rw [trackFacet_top D _ _ T (m + 2) (by omega) (by omega), show m + 2 - 1 = m + 1 by omega]
      by_cases hik : i = k
      · subst hik
        rw [trackFacet_self, htgt]
        rfl
      · rw [trackFacet_low D _ _ T i hik (by omega), hornFiller_facet D (by omega) i (by omega) hik]
        exact (K.face_degen_eq m (D.facet i) (i := m + 1) (by omega)).symm

/-- **Track ⟶ filler.** The filler built from a track by filling one more generic horn. -/
def fillerOfTrack (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 1)
    (T : K.Simplex (m + 2)) (hT : IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T) :
    K.Simplex (m + 2) :=
  K.face (m + 2) (m + 3) (K.fill (trackHorn D k hk T hT))

/-- The constructed filler has exactly the prescribed faces. -/
theorem fillerOfTrack_isFiller (D : Shell K.toSimplicialSet m) (k : ℕ) (hk : k ≤ m + 1)
    (T : K.Simplex (m + 2)) (hT : IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T) :
    D.IsFiller (fillerOfTrack D k hk T hT) := by
  intro i hi
  unfold fillerOfTrack
  rw [K.face_face (m + 1) _ (i := i) (j := m + 2) hi (by omega),
    K.fill_spec (trackHorn D k hk T hT) (i := i) (by omega) (by omega)]
  change K.face (m + 1) (m + 2) (trackFacet D k _ T i) = D.facet i
  by_cases hik : i = k
  · subst hik
    rw [trackFacet_self]
    exact hT.1
  · by_cases him : i ≤ m + 1
    · rw [trackFacet_low D _ _ T i hik him]
      exact K.face_degen_succ m (D.facet i) (i := m + 1) (by omega)
    · obtain rfl : i = m + 2 := by omega
      rw [trackFacet_top D _ _ T _ hik him]
      exact hornFiller_facet D _ (m + 2) le_rfl hik

/-- **Filler ⟶ track.** A filler of the shell gives a track from the prescribed face to the
output face (by comparing it with the chosen horn filler). -/
theorem exists_track_of_isFiller (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 1)
    {v : K.Simplex (m + 2)} (hv : D.IsFiller v) :
    ∃ T, IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T := by
  obtain ⟨T, h1, h2, h3⟩ := K.compareHornFillers_missingFacets_exact (n := m) (missing := k) hk
    (K.fill (D.horn k (by omega))) v (by
      intro j hj hjk
      rw [hornFiller_facet D (by omega) j hj hjk, hv j hj])
  refine ⟨T, ?_, h1, ?_⟩
  · rw [h2, hv k (by omega)]
  · intro i hi
    rw [h3 i hi]
    exact congrArg (K.degen m m) (output_parallel D (by omega) i (by omega))

/-- **Both directions** for an arbitrary compatible fixed shell: it has a filler iff the prescribed
face and the output of the chosen horn filler (missing any fixed `k ≤ m + 1`) are joined by a
track. -/
theorem fillable_iff (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 1) :
    (∃ v, D.IsFiller v) ↔
      ∃ T, IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T :=
  ⟨fun ⟨_, hv⟩ => exists_track_of_isFiller D hk hv,
    fun ⟨T, hT⟩ => ⟨_, fillerOfTrack_isFiller D k hk T hT⟩⟩

/-- Order independence: the track criterion does not depend on the missing index. -/
theorem nonempty_track_iff (D : Shell K.toSimplicialSet m) {k k' : ℕ} (hk : k ≤ m + 1)
    (hk' : k' ≤ m + 1) :
    (∃ T, IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T) ↔
      ∃ T, IsTrack K.toSimplicialSet (D.facet k') (output K D k' (by omega)) T :=
  (fillable_iff D hk).symm.trans (fillable_iff D hk')

/-- An actual simplex always gives its own shell a track at every `k ≤ m + 1`. -/
theorem exists_track_ofSimplex (w : K.Simplex (m + 2)) {k : ℕ} (hk : k ≤ m + 1) :
    ∃ T, IsTrack K.toSimplicialSet ((ofSimplex w).facet k)
      (output K (ofSimplex w) k (by omega)) T :=
  exists_track_of_isFiller (ofSimplex w) hk (isFiller_ofSimplex w)

end Kan

/-! ### Strict naturality under choice-preserving maps -/

section Naturality

variable {K L : NKan} (F : Hom K L)

/-- Transport of a shell along a strict map. -/
def map (D : Shell K.toSimplicialSet m) : Shell L.toSimplicialSet m where
  facet i := F.map (m + 1) (D.facet i)
  incidence {i j} hij hj := by
    rw [← F.map_face m i _ (by omega), ← F.map_face m (j - 1) _ (by omega), D.incidence hij hj]

@[simp] lemma map_facet (D : Shell K.toSimplicialSet m) (i : ℕ) :
    (D.map F).facet i = F.map (m + 1) (D.facet i) := rfl

/-- The shell of an image simplex is the image shell (in range). -/
lemma map_ofSimplex (w : K.Simplex (m + 2)) :
    ∀ i, i ≤ m + 2 → ((ofSimplex w).map F).facet i = (ofSimplex (F.map (m + 2) w)).facet i :=
  fun i hi => F.map_face (m + 1) i w (by omega)

lemma IsFiller.map {D : Shell K.toSimplicialSet m} {w : K.Simplex (m + 2)} (h : D.IsFiller w) :
    (D.map F).IsFiller (F.map (m + 2) w) := by
  intro i hi
  rw [← F.map_face (m + 1) i w (by omega), h i hi]
  rfl

/-- The transported horn of a shell is the horn of the transported shell. -/
lemma horn_map (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 2) :
    hornMap F.map F.map_face (D.horn k hk) = (D.map F).horn k hk :=
  horn_ext fun _ _ => rfl

lemma fill_horn_map (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 2) :
    F.map (m + 2) (K.fill (D.horn k hk)) = L.fill ((D.map F).horn k hk) := by
  rw [F.map_fill, horn_map]

/-- The output face is strictly natural. -/
lemma output_map (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 2) :
    F.map (m + 1) (output K D k hk) = output L (D.map F) k hk := by
  unfold output
  rw [F.map_face (m + 1) k _ hk, fill_horn_map]

/-- Tracks are carried to tracks. -/
lemma IsTrack.map {src tgt : K.Simplex (m + 1)} {T : K.Simplex (m + 2)}
    (h : IsTrack K.toSimplicialSet src tgt T) :
    IsTrack L.toSimplicialSet (F.map (m + 1) src) (F.map (m + 1) tgt) (F.map (m + 2) T) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← F.map_face (m + 1) (m + 2) T (by omega), h1]
  · rw [← F.map_face (m + 1) (m + 1) T (by omega), h2]
  · intro i hi
    rw [← F.map_face (m + 1) i T (by omega), h3 i hi, F.map_degen m m _ le_rfl,
      F.map_face m i src (by omega)]

/-- The image of a track for `D` is a track for the image shell. -/
lemma isTrack_map (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 1)
    {T : K.Simplex (m + 2)}
    (hT : IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T) :
    IsTrack L.toSimplicialSet ((D.map F).facet k) (output L (D.map F) k (by omega))
      (F.map (m + 2) T) := by
  have := IsTrack.map F hT
  rwa [output_map] at this

lemma trackHorn_map (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 1)
    {T : K.Simplex (m + 2)}
    (hT : IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T)
    (hT' : IsTrack L.toSimplicialSet ((D.map F).facet k) (output L (D.map F) k (by omega))
      (F.map (m + 2) T)) :
    hornMap F.map F.map_face (trackHorn D k hk T hT) =
      trackHorn (D.map F) k hk (F.map (m + 2) T) hT' := by
  apply horn_ext
  intro i hi
  change F.map (m + 2) (trackFacet D k _ T i) = trackFacet (D.map F) k _ (F.map (m + 2) T) i
  unfold trackFacet
  split_ifs
  · rfl
  · exact F.map_degen (m + 1) (m + 1) _ le_rfl
  · exact fill_horn_map F D _

/-- **Strict naturality** of the constructed filler: the image of the filler built from `(D, T)`
is the filler built from the image data. -/
theorem fillerOfTrack_map (D : Shell K.toSimplicialSet m) {k : ℕ} (hk : k ≤ m + 1)
    {T : K.Simplex (m + 2)}
    (hT : IsTrack K.toSimplicialSet (D.facet k) (output K D k (by omega)) T) :
    F.map (m + 2) (fillerOfTrack D k hk T hT) =
      fillerOfTrack (D.map F) k hk (F.map (m + 2) T) (isTrack_map F D hk hT) := by
  unfold fillerOfTrack
  rw [F.map_face (m + 2) (m + 3) _ (by omega), F.map_fill, trackHorn_map F D hk hT]

end Naturality

end Shell

end NKan

end NaturalCoherence
