import NaturalCoherence.ShapeTetrahedra
import AutomaticCoherence.HigherLambdaModel.Lambda.VerticalClasses

/-!
# Composition, inverse and transport of tracks; the track criterion

A *track* is a native `2`-cell `Path2 p q`; its class in `VerticalClasses.Hom K p q` is taken
modulo the existence of one `Path3` (the repository's local groupoid of tracks).

* Preservation by strict maps of the composition and inverse recipes: `transPath2_simplex_map`,
  `invPath_simplex_map`, `rightInverseTriangle_simplex_map`, `coinvPath_simplex_map`.
* `NKan.Hom.path3`: transport of `3`-cells. `NKan.Hom.vmap`: transport of track classes, with
  `vmap_identity`, `vmap_compose`, `vmap_inverse`. `NKan.transportTrack`: transport of a class
  along equalities of its boundary paths.
* `TrackCriterion.transportTetrahedron` (a `4`-horn filler, the converse of the repository's
  `tetrahedronPath3`) and `TrackCriterion.nonempty_tetrahedron_iff_track`: given one
  tetrahedron with faces `γ, α, τ₂, τ₃`, a tetrahedron with faces `γ, β, τ₂, τ₃` exists iff the
  tracks of `α` and `β` agree.
* **`TrackCriterion.nonempty_tetrahedron_iff_hornTrack`**, without a reference tetrahedron: the
  track `hornTrack γ τ₂ τ₃` is read off from the faces `d₀, d₂, d₃` (face `1` of the chosen filler
  of their outer `3`-horn), and a tetrahedron with faces `γ, β, τ₂, τ₃` exists iff the track of
  `β` equals it. Scope: `d₀ = γ` and `d₁ = β` are `2`-cells (degenerate first edge); the criterion
  compares the `d₁` face against the other three. It is not an obstruction class symmetric in all
  four faces.
* For the recipe boundaries at arbitrary native data: `MixedData.hornTrack_eq` and
  `PentagonData.hornTrack_eq` (the track read off from `d₀, d₂, d₃` is the recipe track of `d₁`),
  `MixedData.track_criterion` (the prescribed `d₁ = θ` tetrahedron exists iff the track of `θ` is
  the recipe track), `MixedData.vmap_track` (the recipe track is carried by strict maps to the
  recipe track, after transport along the boundary path equalities) and its restatement
  `MixedData.track_criterion_map`; `PentagonData.front_track`, `PentagonData.track_criterion`,
  `PentagonData.vmap_front_track`.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan

namespace NKan

namespace Hom

variable {K L : NKan} (F : Hom K L)

/-! ### Preservation of composition and inverse recipes -/

section Recipes

variable {a b c : K.Obj} {a' b' c' : L.Obj}

lemma transPath2_simplex_map {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r)
    {p' q' r' : L.PathSpace a' b'} (α' : L.Path2 p' q') (β' : L.Path2 q' r')
    (hb : b' = F.map 0 b) (hα : α'.simplex = F.map 2 α.simplex)
    (hβ : β'.simplex = F.map 2 β.simplex) :
    (L.transPath2 α' β').simplex = F.map 2 (K.transPath2 α β).simplex := by
  dsimp only [KanComplex.transPath2]
  rw [F.map_face 2 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath2_map _ _ (F.reflPath_map b b' hb)
  · exact hβ
  · exact hα

lemma invPath_simplex_map (p : K.PathSpace a b) (p' : L.PathSpace a' b') (ha : a' = F.map 0 a)
    (hp : p'.simplex = F.map 1 p.simplex) :
    (L.invPath p').simplex = F.map 1 (K.invPath p).simplex := by
  dsimp only [KanComplex.invPath, KanComplex.invSimplex]
  rw [F.map_face 1 0 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.invHorn]
  split_ifs
  · exact F.reflPath_map a a' ha
  · exact hp

lemma rightInverseTriangle_simplex_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.rightInverseTriangle p').simplex = F.map 2 (K.rightInverseTriangle p).simplex := by
  change L.fill (L.invHorn p') = F.map 2 (K.fill (K.invHorn p))
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.invHorn]
  split_ifs
  · exact F.reflPath_map a a' ha
  · exact hp

lemma coinvPath_simplex_map (p : K.PathSpace a b) (p' : L.PathSpace a' b') (hb : b' = F.map 0 b)
    (hp : p'.simplex = F.map 1 p.simplex) :
    (L.coinvPath p').simplex = F.map 1 (K.coinvPath p).simplex := by
  dsimp only [KanComplex.coinvPath, KanComplex.coinvSimplex]
  rw [F.map_face 1 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.coinvHorn]
  split_ifs
  · exact hp
  · exact F.reflPath_map b b' hb

end Recipes

/-! ### Transport of `3`-cells and of track classes -/

/-- Transport of a `3`-cell. -/
def path3 {a b : K.Obj} {p q : K.PathSpace a b} {α β : K.Path2 p q} (η : K.Path3 α β) :
    L.Path3 (F.path2 α) (F.path2 β) where
  simplex := F.map 3 η.simplex
  face0 := by
    rw [← F.map_face 2 0 _ (by omega), η.face0]
    exact (F.reflPath2_map _ _ (F.reflPath_map _ _ rfl)).symm
  face1 := by rw [← F.map_face 2 1 _ (by omega), η.face1]; rfl
  face2 := by rw [← F.map_face 2 2 _ (by omega), η.face2]; rfl
  face3 := by
    rw [← F.map_face 2 3 _ (by omega), η.face3]
    exact (F.reflPath2_map _ _ rfl).symm

lemma path2_trans {a b : K.Obj} {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r) :
    F.path2 (K.transPath2 α β) = L.transPath2 (F.path2 α) (F.path2 β) :=
  path2_ext (F.transPath2_simplex_map α β _ _ rfl rfl rfl).symm

lemma path2_symm {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    F.path2 (K.symmPath2 α) = L.symmPath2 (F.path2 α) :=
  path2_ext (F.symmPath2_map α _ rfl rfl rfl).symm

/-- **Transport of tracks.** A strict map sends the track class (`2`-cells modulo `3`-cells) of a
`2`-cell to the track class of its image. -/
noncomputable def vmap {a b : K.Obj} {p q : K.PathSpace a b} :
    VerticalClasses.Hom K p q → VerticalClasses.Hom L (F.path p) (F.path q) :=
  @Quotient.lift _ _ (VerticalClasses.relationSetoid K p q)
    (fun α => VerticalClasses.ofPath2 L (F.path2 α))
    (fun _ _ h => (VerticalClasses.equal_iff_path3 _ _ _).2 ⟨F.path3 h.some⟩)

@[simp]
lemma vmap_ofPath2 {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    F.vmap (VerticalClasses.ofPath2 K α) = VerticalClasses.ofPath2 L (F.path2 α) := rfl

/-- Transport preserves identity tracks. -/
lemma vmap_identity {a b : K.Obj} (p : K.PathSpace a b) :
    F.vmap (VerticalClasses.identity K p) = VerticalClasses.identity L (F.path p) := by
  rw [VerticalClasses.identity, vmap_ofPath2, path2_refl]
  rfl

/-- Transport preserves composition of tracks. -/
lemma vmap_compose {a b : K.Obj} {p q r : K.PathSpace a b} (α : VerticalClasses.Hom K p q)
    (β : VerticalClasses.Hom K q r) :
    F.vmap (VerticalClasses.compose K α β) =
      VerticalClasses.compose L (F.vmap α) (F.vmap β) := by
  induction α using Quotient.inductionOn
  induction β using Quotient.inductionOn
  exact congrArg (VerticalClasses.ofPath2 L) (F.path2_trans _ _)

/-- Transport preserves inverses of tracks. -/
lemma vmap_inverse {a b : K.Obj} {p q : K.PathSpace a b} (α : VerticalClasses.Hom K p q) :
    F.vmap (VerticalClasses.inverse K α) = VerticalClasses.inverse L (F.vmap α) := by
  induction α using Quotient.inductionOn
  exact congrArg (VerticalClasses.ofPath2 L) (F.path2_symm _)

end Hom

/-- **Transport of a track class along equalities of its boundary paths.** -/
def transportTrack {K : NKan} {a b : K.Obj} {p p' q q' : K.PathSpace a b} (hp : p = p')
    (hq : q = q') (x : VerticalClasses.Hom K p q) : VerticalClasses.Hom K p' q' := by
  subst hp; subst hq; exact x

lemma transportTrack_ofPath2 {K : NKan} {a b : K.Obj} {p p' q q' : K.PathSpace a b}
    (hp : p = p') (hq : q = q') (α : K.Path2 p q) (α' : K.Path2 p' q')
    (h : α.simplex = α'.simplex) :
    transportTrack hp hq (VerticalClasses.ofPath2 K α) = VerticalClasses.ofPath2 K α' := by
  subst hp; subst hq
  rw [path2_ext h]
  rfl

lemma transportTrack_injective {K : NKan} {a b : K.Obj} {p p' q q' : K.PathSpace a b}
    (hp : p = p') (hq : q = q') : Function.Injective (transportTrack hp hq) := by
  subst hp; subst hq
  exact fun _ _ h => h

end NKan

/-! ### The track criterion for a single prescribed tetrahedron -/

namespace TrackCriterion

variable (K : NKan) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}

/-- The `4`-horn (missing face `2`) whose filler moves a tetrahedron along a `3`-cell between
its faces `d₁`. It has the same shape as the repository's `tetrahedronPath3Horn` (missing face
`1`), with the roles of the unknown reversed. -/
def transportHorn (ω : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3) (η : K.Path3 α β) :
    Horn K.toSimplicialSet 3 2 :=
  let ε := (K.reflPath3 γ).toTetrahedron
  let ρ := K.reflTriangleTetrahedron τ3
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then ε.simplex
      else if h1 : i = 1 then η.simplex
      else if h3 : i = 3 then ω.simplex
      else ρ.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases :
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
            (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
        omega
      rcases hij_cases with h01 | hrest
      · rcases h01 with ⟨rfl, rfl⟩
        simpa using η.face0.trans ε.face0.symm
      · rcases hrest with h03 | hrest
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using ω.face0.trans ε.face2.symm
        · rcases hrest with h04 | hrest
          · rcases h04 with ⟨rfl, rfl⟩
            simpa using ρ.face0.trans ε.face3.symm
          · rcases hrest with h13 | hrest
            · rcases h13 with ⟨rfl, rfl⟩
              simpa using ω.face1.trans η.face2.symm
            · rcases hrest with h14 | h34
              · rcases h14 with ⟨rfl, rfl⟩
                simpa using ρ.face1.trans η.face3.symm
              · rcases h34 with ⟨rfl, rfl⟩
                simpa using ρ.face3.trans ω.face3.symm }

/-- **Moving a prescribed tetrahedron along a track equality.** A tetrahedron with faces
`γ, α, τ₂, τ₃` and a `3`-cell `α ⇛ β` give a tetrahedron with faces `γ, β, τ₂, τ₃`. -/
def transportTetrahedron (ω : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3)
    (η : K.Path3 α β) : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3 := by
  let Λ := transportHorn K ω η
  let ε := (K.reflPath3 γ).toTetrahedron
  let ρ := K.reflTriangleTetrahedron τ3
  have h0 : K.face 3 0 (K.fill Λ) = ε.simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
  have h1 : K.face 3 1 (K.fill Λ) = η.simplex := K.fill_spec Λ (i := 1) (by omega) (by omega)
  have h3 : K.face 3 3 (K.fill Λ) = ω.simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
  have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex := K.fill_spec Λ (i := 4) (by omega) (by omega)
  refine
    { simplex := K.face 3 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · calc
      K.face 2 0 (K.face 3 2 (K.fill Λ)) = K.face 2 1 (K.face 3 0 (K.fill Λ)) :=
        K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega)
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ = γ.simplex := ε.face1
  · calc
      K.face 2 1 (K.face 3 2 (K.fill Λ)) = K.face 2 1 (K.face 3 1 (K.fill Λ)) :=
        K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega)
      _ = K.face 2 1 η.simplex := by rw [h1]
      _ = β.simplex := η.face1
  · calc
      K.face 2 2 (K.face 3 2 (K.fill Λ)) = K.face 2 2 (K.face 3 3 (K.fill Λ)) :=
        (K.face_face 2 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega)).symm
      _ = K.face 2 2 ω.simplex := by rw [h3]
      _ = τ2.simplex := ω.face2
  · calc
      K.face 2 3 (K.face 3 2 (K.fill Λ)) = K.face 2 2 (K.face 3 4 (K.fill Λ)) :=
        (K.face_face 2 (K.fill Λ) (i := 2) (j := 3) (by omega) (by omega)).symm
      _ = K.face 2 2 ρ.simplex := by rw [h4]
      _ = τ3.simplex := ρ.face2

/-- **Track criterion for a single prescribed tetrahedron.** Given one tetrahedron with faces
`γ, α, τ₂, τ₃` (`γ` and `α` are `2`-cells), a tetrahedron with faces `γ, β, τ₂, τ₃` exists iff the
tracks of `α` and `β` agree, i.e. there is a `3`-cell `α ⇛ β`. -/
theorem nonempty_tetrahedron_iff_path3 (ω : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3) :
    Nonempty (K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) ↔ Nonempty (K.Path3 α β) :=
  ⟨fun ⟨ω'⟩ => ⟨K.tetrahedronPath3 ω ω'⟩, fun ⟨η⟩ => ⟨transportTetrahedron K ω η⟩⟩

/-- The same criterion with track classes: the prescribed tetrahedron exists iff the classes of
`α` and `β` in the local groupoid of tracks coincide. -/
theorem nonempty_tetrahedron_iff_track (ω : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3) :
    Nonempty (K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) ↔
      VerticalClasses.ofPath2 K α = VerticalClasses.ofPath2 K β := by
  rw [nonempty_tetrahedron_iff_path3 K ω, VerticalClasses.equal_iff_path3]

section Horn

/-- The `3`-horn (missing face `1`) of the faces `d₀ = γ`, `d₂ = τ₂`, `d₃ = τ₃`. -/
def outerHorn (γ : K.Path2 p12 p13) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : Horn K.toSimplicialSet 2 1 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then γ.simplex else if h2 : i = 2 then τ2.simplex else τ3.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using τ2.face0.trans γ.face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using τ3.face0.trans γ.face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using τ3.face2.trans τ2.face2.symm }

/-- **The track read off from the faces `d₀, d₂, d₃`**: the face `d₁` of the chosen filler of
their horn. It is a `2`-cell because `d₀` is. -/
def hornTrack (γ : K.Path2 p12 p13) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) : K.Path2 p02 p03 := by
  let Λ := outerHorn K γ τ2 τ3
  have h0 : K.face 2 0 (K.fill Λ) = γ.simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
  have h2 : K.face 2 2 (K.fill Λ) = τ2.simplex := K.fill_spec Λ (i := 2) (by omega) (by omega)
  have h3 : K.face 2 3 (K.fill Λ) = τ3.simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
  refine
    { simplex := K.face 2 1 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · calc
      K.face 1 0 (K.face 2 1 (K.fill Λ)) = K.face 1 0 (K.face 2 0 (K.fill Λ)) :=
        K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega)
      _ = K.face 1 0 γ.simplex := by rw [h0]
      _ = _ := γ.face0
  · calc
      K.face 1 1 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 2 (K.fill Λ)) :=
        (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega)).symm
      _ = K.face 1 1 τ2.simplex := by rw [h2]
      _ = p03.simplex := τ2.face1
  · calc
      K.face 1 2 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 3 (K.fill Λ)) :=
        (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega)).symm
      _ = K.face 1 1 τ3.simplex := by rw [h3]
      _ = p02.simplex := τ3.face1

/-- The chosen horn filler is a tetrahedron with faces `γ`, the horn track, `τ₂`, `τ₃`. -/
def hornTetrahedron (γ : K.Path2 p12 p13) (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) :
    K.Tetrahedron γ.toTriangle (hornTrack K γ τ2 τ3).toTriangle τ2 τ3 where
  simplex := K.fill (outerHorn K γ τ2 τ3)
  face0 := K.fill_spec _ (i := 0) (by omega) (by omega)
  face1 := rfl
  face2 := K.fill_spec _ (i := 2) (by omega) (by omega)
  face3 := K.fill_spec _ (i := 3) (by omega) (by omega)

/-- **Track criterion without a reference tetrahedron.** A tetrahedron with faces `γ, β, τ₂, τ₃`
(`γ`, `β` being `2`-cells) exists iff the track of `β` agrees with the track read off from the
other three faces. -/
theorem nonempty_tetrahedron_iff_hornTrack :
    Nonempty (K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) ↔
      VerticalClasses.ofPath2 K (hornTrack K γ τ2 τ3) = VerticalClasses.ofPath2 K β :=
  nonempty_tetrahedron_iff_track K (hornTetrahedron K γ τ2 τ3)

end Horn

end TrackCriterion

/-! ### The track criterion for the two recipe boundaries, at arbitrary data -/

namespace ChosenKan

variable {K L : ChosenKan.{0}}

section Mixed

variable (D : MixedData K)

/-- The recipe `d₁` track of the mixed boundary at `D`: the inverse associator. -/
noncomputable abbrev MixedData.track :
    K.toNKan.Path2 (K.toNKan.compPath D.α (K.toNKan.compPath D.γ D.δ))
      (K.toNKan.compPath (K.toNKan.compPath D.α D.γ) D.δ) :=
  K.toNKan.symmPath2 (K.toNKan.associatorPath2 D.α D.γ D.δ)

/-- **Mixed track criterion.** For native data `D` of any `K` and any `2`-cell `θ` parallel to the
recipe face `d₁`, the tetrahedron with faces `reflPath2 (reflPath d)`, `θ`,
`whiskerRightPath2 (whiskerLeftPath2 α η) δ` and `whiskerLeftWhiskerRightMidPath2 α η δ` exists
iff the track of `θ` equals the recipe track `symmPath2 (associatorPath2 α γ δ)`. -/
theorem MixedData.track_criterion
    (θ : K.toNKan.Path2 (K.toNKan.compPath D.α (K.toNKan.compPath D.γ D.δ))
      (K.toNKan.compPath (K.toNKan.compPath D.α D.γ) D.δ)) :
    Nonempty (K.toNKan.Tetrahedron
      (K.toNKan.reflPath2 (K.toNKan.reflPath D.d)).toTriangle θ.toTriangle
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).toTriangle
      (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).toTriangle) ↔
      VerticalClasses.ofPath2 _ D.track = VerticalClasses.ofPath2 _ θ :=
  TrackCriterion.nonempty_tetrahedron_iff_track _
    (K.toNKan.mixedNormalizedBoundary_native D.α D.η D.δ)

/-- The source path of the recipe track is carried by a strict map to the source path at the
transported data. -/
lemma MixedData.trackSrc_map (f : K ⟶ L) :
    (Hom.toN f).path (K.toNKan.compPath D.α (K.toNKan.compPath D.γ D.δ)) =
      L.toNKan.compPath (D.map f).α (L.toNKan.compPath (D.map f).γ (D.map f).δ) :=
  NKan.pathSpace_ext ((Hom.toN f).compPath_map _ _ _ _ rfl
    ((Hom.toN f).compPath_map _ _ _ _ rfl rfl)).symm

lemma MixedData.trackTgt_map (f : K ⟶ L) :
    (Hom.toN f).path (K.toNKan.compPath (K.toNKan.compPath D.α D.γ) D.δ) =
      L.toNKan.compPath (L.toNKan.compPath (D.map f).α (D.map f).γ) (D.map f).δ :=
  NKan.pathSpace_ext ((Hom.toN f).compPath_map _ _ _ _
    ((Hom.toN f).compPath_map _ _ _ _ rfl rfl) rfl).symm

/-- **Transport of the recipe track.** The recipe track at `D`, carried by a strict map and then
transported along the boundary path equalities, is the recipe track at the transported data. -/
lemma MixedData.vmap_track (f : K ⟶ L) :
    NKan.transportTrack (D.trackSrc_map f) (D.trackTgt_map f)
      ((Hom.toN f).vmap (VerticalClasses.ofPath2 _ D.track)) =
      VerticalClasses.ofPath2 _ (D.map f).track := by
  rw [NKan.Hom.vmap_ofPath2]
  exact NKan.transportTrack_ofPath2 _ _ _ _ ((Hom.toN f).symmPath2_map _ _ rfl
    ((Hom.toN f).compPath_map _ _ _ _ ((Hom.toN f).compPath_map _ _ _ _ rfl rfl) rfl)
    ((Hom.toN f).associatorPath2_map _ _ _ _ _ _ rfl rfl rfl)).symm

/-- Mixed track criterion after transport. This restates `track_criterion` at the transported
data `D.map f`, with the recipe track there written, via `vmap_track`, as the transport of the
recipe track at `D`. -/
theorem MixedData.track_criterion_map (f : K ⟶ L)
    (θ : L.toNKan.Path2 (L.toNKan.compPath (D.map f).α (L.toNKan.compPath (D.map f).γ (D.map f).δ))
      (L.toNKan.compPath (L.toNKan.compPath (D.map f).α (D.map f).γ) (D.map f).δ)) :
    Nonempty (L.toNKan.Tetrahedron
      (L.toNKan.reflPath2 (L.toNKan.reflPath (D.map f).d)).toTriangle θ.toTriangle
      (L.toNKan.whiskerRightPath2 (L.toNKan.whiskerLeftPath2 (D.map f).α (D.map f).η)
        (D.map f).δ).toTriangle
      (L.toNKan.whiskerLeftWhiskerRightMidPath2 (D.map f).α (D.map f).η
        (D.map f).δ).toTriangle) ↔
      NKan.transportTrack (D.trackSrc_map f) (D.trackTgt_map f)
        ((Hom.toN f).vmap (VerticalClasses.ofPath2 _ D.track)) = VerticalClasses.ofPath2 _ θ := by
  rw [MixedData.vmap_track]
  exact (D.map f).track_criterion θ

/-- **The mixed tracks agree.** At arbitrary native data, the track read off from the recipe faces
`d₀, d₂, d₃` is the recipe track `symmPath2 (associatorPath2 α γ δ)` of the face `d₁`. -/
theorem MixedData.hornTrack_eq (D : MixedData K) :
    VerticalClasses.ofPath2 _ (TrackCriterion.hornTrack _
      (K.toNKan.reflPath2 (K.toNKan.reflPath D.d))
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).toTriangle
      (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).toTriangle) =
      VerticalClasses.ofPath2 _ D.track :=
  (TrackCriterion.nonempty_tetrahedron_iff_hornTrack _).1
    ⟨K.toNKan.mixedNormalizedBoundary_native D.α D.η D.δ⟩

end Mixed

section Pentagon

variable (D : PentagonData K)

/-- **The pentagon front track is trivial**, at arbitrary data of every `K`: its class equals the
identity track of `q · (r · s)`. -/
theorem PentagonData.front_track :
    VerticalClasses.ofPath2 _ (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s) =
      VerticalClasses.identity _ (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s)) :=
  (VerticalClasses.equal_iff_path3 _ _ _).2 ⟨K.toNKan.frontSeedFS2_native D.p D.q D.r D.s⟩

/-- **Pentagon track criterion.** A `3`-cell from the front `2`-cell to a prescribed `2`-cell `θ`
exists iff `θ` has the identity track. -/
theorem PentagonData.track_criterion
    (θ : K.toNKan.Path2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s))
      (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s))) :
    Nonempty (K.toNKan.Path3 (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s) θ) ↔
      VerticalClasses.ofPath2 _ θ =
        VerticalClasses.identity _ (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s)) := by
  rw [← VerticalClasses.equal_iff_path3, D.front_track]
  exact eq_comm

lemma PentagonData.frontPath_map (f : K ⟶ L) :
    (Hom.toN f).path (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s)) =
      L.toNKan.compPath (D.map f).q (L.toNKan.compPath (D.map f).r (D.map f).s) :=
  NKan.pathSpace_ext ((Hom.toN f).compPath_map _ _ _ _ rfl
    ((Hom.toN f).compPath_map _ _ _ _ rfl rfl)).symm

/-- The front track, carried by a strict map and transported along the boundary path equality, is
the front track at the transported data. -/
lemma PentagonData.vmap_front_track (f : K ⟶ L) :
    NKan.transportTrack (D.frontPath_map f) (D.frontPath_map f) ((Hom.toN f).vmap
      (VerticalClasses.ofPath2 _ (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s))) =
      VerticalClasses.ofPath2 _
        (L.toNKan.pentagonInnerRightFrontPath2 (D.map f).p (D.map f).q (D.map f).r
          (D.map f).s) := by
  rw [NKan.Hom.vmap_ofPath2]
  exact NKan.transportTrack_ofPath2 _ _ _ _
    ((Hom.toN f).pentagonInnerRightFrontPath2_map D.p D.q D.r D.s _ _ _ _ rfl rfl rfl rfl rfl).symm

/-- **The pentagon tracks agree.** The track read off from the faces `d₀, d₂, d₃` of the pentagon
boundary is the identity track. -/
theorem PentagonData.hornTrack_eq (D : PentagonData K) :
    VerticalClasses.ofPath2 _ (TrackCriterion.hornTrack _
      (K.toNKan.reflPath2 (K.toNKan.reflPath D.e))
      (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s).toTriangle
      (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s))).toTriangle) =
      VerticalClasses.identity _ (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s)) :=
  (TrackCriterion.nonempty_tetrahedron_iff_hornTrack _).1
    ⟨(K.toNKan.frontSeedFS2_native D.p D.q D.r D.s).toTetrahedron⟩

end Pentagon

end ChosenKan

end NaturalCoherence
