import NaturalCoherence.FixedDim
import AutomaticCoherence.NativeMixedShells
import AutomaticCoherence.NativePentagonShells

/-!
# Bridge to the repository's native Kan interface, and natural fixed-recipe tetrahedra

The repository's fixed recipes (`compPath`, `compTriangle`, `reflPath2`, `symmPath2`,
`trianglePath2`, `assocTriangle`, `associatorPath2`, `whiskerRightPath2`, `whiskerLeftPath2`,
`whiskerLeftWhiskerRightMidPath2`, the inner-right pentagon recipes, …) are written against the
native interface `HigherLambdaModel.Lambda.ExtensionalKan.KanComplex` (`NKan` here): `Nat`-indexed
faces, degeneracies and a chosen filler for every native horn.

* `ChosenKan.toNKan`: every chosen Kan complex (Mathlib simplicial sets, `Fin`-indexed horns) is a
  native Kan complex. Faces/degeneracies are `δ`/`σ` (clamped out of range); a native horn is glued
  into a Mathlib horn (`hornFamily_isCompatible`) and filled by the chosen filler.
* `NKan.Hom`: maps commuting with faces, degeneracies and the chosen fillers, and
  `ChosenKan.Hom.toN`: every strict map of chosen Kan complexes is one.
* `NKan.Hom.*_map`: every recipe above commutes with such a map, stated with arbitrary
  arguments in the target whose simplices are the images (so no transport of dependent types is
  needed). Hence `NKan.Hom.mixedTet` and `NKan.Hom.pentagonPath3` carry tetrahedra with the exact
  recipe boundaries, face by face in the order `d₀, d₁, d₂, d₃`.
* For data in the free chosen Kan complex `U F A` of any `A`:
  - `mixedFiller K x`: a tetrahedron of `K` with faces
    `reflPath2 (reflPath d)`, `symmPath2 (associatorPath2 α γ δ)`,
    `whiskerRightPath2 (whiskerLeftPath2 α η) δ`, `whiskerLeftWhiskerRightMidPath2 α η δ` at the
    transported data; `mixedFiller_strict`: strictly natural in `(K, x)`;
    `mixedBoundary_naturalFiller`: the corresponding uniform `3`-boundary has a strictly natural
    filler (`IsNaturalFiller`), realized by `mixedFiller`.
  - the same for the inner-right pentagon 3-cell: `pentagonFiller`, `pentagonFiller_strict`,
    `pentagonBoundary_naturalFiller`, with faces `reflPath2 (reflPath e)`,
    `reflPath2 (compPath q (compPath r s))`, `pentagonInnerRightFrontPath2 p q r s`,
    `reflPath2 (compPath q (compPath r s))`.

The filler in `U F A` is the repository's own native tetrahedron (`mixedNormalizedBoundary_native`,
resp. `frontSeedFS2_native`, which uses choice) computed once in `U F A`; strictness of the
extensions `lift K x` and the preservation lemmas then compare actual tetrahedra in every `K`.
The chosen composite faces are unchanged: they are the recipes of `K` itself.

Not done here: the data are arbitrary simplices of `U F A`; no representing shape `A` (e.g. the
wedge carrying `α, η, δ`) is constructed, so the statement that these fillers are natural in
arbitrary data of every `K` is obtained only after choosing such `A` and `x`.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence

open HigherLambdaModel.Lambda

/-- The repository's native Kan complexes (`Nat`-indexed faces, degeneracies and chosen fillers). -/
abbrev NKan := ExtensionalKan.KanComplex

lemma yoneda_δ_comp {X : SSet.{0}} {n : ℕ} (j : Fin (n + 2)) (b : Δ[n + 1] ⟶ X) :
    yonedaEquiv (stdSimplex.δ j ≫ b) = X.δ j (yonedaEquiv b) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply b, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

namespace ChosenKan

variable (K : ChosenKan.{0})

/-- The `Nat`-indexed face operator; out-of-range indices are clamped. -/
def nface (n i : ℕ) (σ : K.X _⦋n + 1⦌) : K.X _⦋n⦌ :=
  K.X.δ ⟨min i (n + 1), by omega⟩ σ

/-- The `Nat`-indexed degeneracy operator; out-of-range indices are clamped. -/
def ndegen (n i : ℕ) (σ : K.X _⦋n⦌) : K.X _⦋n + 1⦌ :=
  K.X.σ ⟨min i n, by omega⟩ σ

lemma nface_eq {n i : ℕ} (h : i ≤ n + 1) (σ : K.X _⦋n + 1⦌) :
    K.nface n i σ = K.X.δ ⟨i, by omega⟩ σ := by
  unfold nface; congr; omega

lemma ndegen_eq {n i : ℕ} (h : i ≤ n) (σ : K.X _⦋n⦌) :
    K.ndegen n i σ = K.X.σ ⟨i, by omega⟩ σ := by
  unfold ndegen; congr; omega

variable {K}

lemma δδ {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) (σ : K.X _⦋n + 2⦌) :
    K.X.δ i (K.X.δ j.succ σ) = K.X.δ j (K.X.δ i.castSucc σ) := by
  have := ConcreteCategory.congr_hom (K.X.δ_comp_δ H) σ
  simpa using this

lemma δσ_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc)
    (σ : K.X _⦋n + 1⦌) : K.X.δ i.castSucc (K.X.σ j.succ σ) = K.X.σ j (K.X.δ i σ) := by
  have := ConcreteCategory.congr_hom (K.X.δ_comp_σ_of_le H) σ
  simpa using this

lemma δσ_self {n : ℕ} {i : Fin (n + 1)} (σ : K.X _⦋n⦌) : K.X.δ i.castSucc (K.X.σ i σ) = σ := by
  simp

lemma δσ_succ {n : ℕ} {i : Fin (n + 1)} (σ : K.X _⦋n⦌) : K.X.δ i.succ (K.X.σ i σ) = σ := by
  simp

lemma δσ_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i)
    (σ : K.X _⦋n + 1⦌) : K.X.δ i.succ (K.X.σ j.castSucc σ) = K.X.σ j (K.X.δ i σ) := by
  have := ConcreteCategory.congr_hom (K.X.δ_comp_σ_of_gt H) σ
  simpa using this

lemma σσ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) (σ : K.X _⦋n⦌) :
    K.X.σ i.castSucc (K.X.σ j σ) = K.X.σ j.succ (K.X.σ i σ) := by
  have := ConcreteCategory.congr_hom (K.X.σ_comp_σ H) σ
  simpa using this

variable (K)

/-- The underlying native simplicial set of a chosen Kan complex. -/
abbrev toNSSet : ExtensionalKan.SimplicialSet where
  Simplex n := K.X _⦋n⦌
  face := K.nface
  degen := K.ndegen
  face_degen0_eq σ := by
    rw [K.nface_eq (by omega), K.ndegen_eq (by omega)]
    exact δσ_self (i := 0) σ
  face_degen0_succ σ := by
    rw [K.nface_eq (by omega), K.ndegen_eq (by omega)]
    exact δσ_succ (i := 0) σ
  face_face n σ {i j} hij hj := by
    rw [K.nface_eq (by omega), K.nface_eq (by omega), K.nface_eq (by omega),
      K.nface_eq (by omega)]
    exact δδ (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (Fin.mk_le_mk.2 hij) σ
  face_degen_lt n σ {i j} hij hj := by
    rw [K.ndegen_eq (by omega), K.nface_eq (by omega), K.nface_eq (by omega),
      K.ndegen_eq (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact δσ_of_le (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
      (by rw [Fin.le_def]; simp; omega) σ
  face_degen_eq n σ {i} hi := by
    rw [K.ndegen_eq (by omega), K.nface_eq (by omega)]
    exact δσ_self (i := ⟨i, by omega⟩) σ
  face_degen_succ n σ {i} hi := by
    rw [K.ndegen_eq (by omega), K.nface_eq (by omega)]
    exact δσ_succ (i := ⟨i, by omega⟩) σ
  face_degen_gt n σ {i j} hij hi := by
    rw [K.ndegen_eq (by omega), K.nface_eq (by omega), K.nface_eq (by omega),
      K.ndegen_eq (by omega)]
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact δσ_of_gt (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
      (by rw [Fin.lt_def]; simp; omega) σ
  degen_degen n σ {i j} hij hj := by
    rw [K.ndegen_eq (by omega), K.ndegen_eq (by omega), K.ndegen_eq (by omega),
      K.ndegen_eq (by omega)]
    exact (σσ (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (Fin.mk_le_mk.2 hij) σ).symm

/-- The missing index of a native horn, as an element of `Fin (n + 2)`. -/
def hornMissing {n m : ℕ} (Λ : ExtensionalKan.Horn K.toNSSet n m) : Fin (n + 2) :=
  ⟨m, by have := Λ.missing_le; omega⟩

/-- The faces of a native horn, as maps from standard simplices. -/
def hornFamily {n m : ℕ} (Λ : ExtensionalKan.Horn K.toNSSet n m) :
    ∀ j : Fin (n + 2), j ≠ K.hornMissing Λ → (Δ[n] ⟶ K.X) :=
  fun j hj => yonedaEquiv.symm (Λ.facet j.val (fun h => hj (Fin.ext h)))

lemma hornFamily_isCompatible {n m : ℕ} (Λ : ExtensionalKan.Horn K.toNSSet n m) :
    horn.IsCompatible (K.hornFamily Λ) := by
  cases n with
  | zero => trivial
  | succ k =>
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    change stdSimplex.δ _ ≫ yonedaEquiv.symm _ = stdSimplex.δ _ ≫ yonedaEquiv.symm _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    have hc := Λ.compatibility (i := j.val) (j := l.val) (by omega) (by omega)
      (fun h => hj (Fin.ext h)) (fun h => hl (Fin.ext h)) hjl
    change K.nface k j.val _ = K.nface k (l.val - 1) _ at hc
    rw [K.nface_eq (by omega), K.nface_eq (by omega)] at hc
    convert hc.symm using 3 <;> ext <;> simp

/-- The chosen filler of a native horn. -/
noncomputable def nfill {n m : ℕ} (Λ : ExtensionalKan.Horn K.toNSSet n m) : K.X _⦋n + 1⦌ :=
  yonedaEquiv (K.fill (K.hornFamily_isCompatible Λ).desc)

lemma nfill_spec {n m : ℕ} (Λ : ExtensionalKan.Horn K.toNSSet n m) {i : ℕ} (hi : i ≤ n + 1)
    (hmi : i ≠ m) : K.nface n i (K.nfill Λ) = Λ.facet i hmi := by
  rw [K.nface_eq hi, nfill, ← yoneda_δ_comp]
  have hne : (⟨i, by omega⟩ : Fin (n + 2)) ≠ K.hornMissing Λ := fun h => hmi (congrArg Fin.val h)
  rw [← horn.ι_ι _ _ hne, Category.assoc, K.fill_spec, horn.IsCompatible.ι_desc]
  simp only [hornFamily, Equiv.apply_symm_apply]

/-- **The bridge.** A chosen Kan complex (in Mathlib's `SSet`, at universe `0`) is a native Kan
complex of the repository: the same simplices, faces and degeneracies, and the chosen filler of a
native horn is the chosen filler of the glued Mathlib horn. -/
noncomputable abbrev toNKan : NKan where
  toSimplicialSet := K.toNSSet
  fill := K.nfill
  fill_spec := @fun _ _ Λ _ hi hmi => K.nfill_spec Λ hi hmi

end ChosenKan


/-! ### Strict maps of native Kan complexes -/

namespace NKan

open ExtensionalKan

variable {K L : NKan}

/-- Transport of a native horn along a face-preserving map. -/
def hornMap (f : ∀ n, K.Simplex n → L.Simplex n)
    (hf : ∀ n i (σ : K.Simplex (n + 1)), i ≤ n + 1 → f n (K.face n i σ) = L.face n i (f (n + 1) σ))
    {n m : ℕ} (Λ : Horn K.toSimplicialSet n m) : Horn L.toSimplicialSet n m where
  missing_le := Λ.missing_le
  facet i h := f n (Λ.facet i h)
  compatibility := by
    cases n with
    | zero => trivial
    | succ k =>
      intro i j hi hj hmi hmj hij
      rw [← hf k i _ (by omega), ← hf k (j - 1) _ (by omega)]
      exact congrArg _ (Λ.compatibility hi hj hmi hmj hij)

lemma horn_ext {S : SimplicialSet} {n m : ℕ} {Λ Λ' : Horn S n m}
    (h : ∀ i hi, Λ.facet i hi = Λ'.facet i hi) : Λ = Λ' := by
  cases Λ; cases Λ'
  congr
  funext i hi
  exact h i hi

/-- A strict map of native Kan complexes: it commutes with faces and degeneracies (in range) and
with the chosen fillers. -/
structure Hom (K L : NKan) where
  map : ∀ n, K.Simplex n → L.Simplex n
  map_face : ∀ n i (σ : K.Simplex (n + 1)), i ≤ n + 1 →
    map n (K.face n i σ) = L.face n i (map (n + 1) σ)
  map_degen : ∀ n i (σ : K.Simplex n), i ≤ n →
    map (n + 1) (K.degen n i σ) = L.degen n i (map n σ)
  map_fill : ∀ {n m : ℕ} (Λ : Horn K.toSimplicialSet n m),
    map (n + 1) (K.fill Λ) = L.fill (hornMap map map_face Λ)

lemma pathSpace_ext {K : NKan} {a b : K.Obj} {p q : K.PathSpace a b}
    (h : p.simplex = q.simplex) : p = q := by
  cases p; cases q; cases h; rfl

lemma path2_ext {K : NKan} {a b : K.Obj} {p q : K.PathSpace a b} {α β : K.Path2 p q}
    (h : α.simplex = β.simplex) : α = β := by
  cases α; cases β; cases h; rfl

lemma triangle_ext {K : NKan} {a b c : K.Obj} {p : K.PathSpace a b} {m : K.PathSpace a c}
    {q : K.PathSpace b c} {τ τ' : K.Triangle p m q} (h : τ.simplex = τ'.simplex) : τ = τ' := by
  cases τ; cases τ'; cases h; rfl

namespace Hom

variable (F : Hom K L)

/-- The image of a vertex. -/
abbrev obj (a : K.Obj) : L.Obj := F.map 0 a

/-- Transport of a path. -/
def path {a b : K.Obj} (p : K.PathSpace a b) : L.PathSpace (F.obj a) (F.obj b) where
  simplex := F.map 1 p.simplex
  source := by rw [← F.map_face 0 1 _ (by omega), p.source]
  target := by rw [← F.map_face 0 0 _ (by omega), p.target]

/-- Transport of a triangle. -/
def tri {a b c : K.Obj} {p : K.PathSpace a b} {m : K.PathSpace a c} {q : K.PathSpace b c}
    (τ : K.Triangle p m q) : L.Triangle (F.path p) (F.path m) (F.path q) where
  simplex := F.map 2 τ.simplex
  face0 := by rw [← F.map_face 1 0 _ (by omega), τ.face0]; rfl
  face1 := by rw [← F.map_face 1 1 _ (by omega), τ.face1]; rfl
  face2 := by rw [← F.map_face 1 2 _ (by omega), τ.face2]; rfl

lemma path_refl (a : K.Obj) : F.path (K.reflPath a) = L.reflPath (F.obj a) :=
  pathSpace_ext (F.map_degen 0 0 a (by omega))

/-- Transport of a 2-cell. -/
def path2 {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    L.Path2 (F.path p) (F.path q) where
  simplex := F.map 2 α.simplex
  face0 := by
    rw [← F.map_face 1 0 _ (by omega), α.face0]
    exact congrArg KanComplex.PathSpace.simplex (F.path_refl b)
  face1 := by rw [← F.map_face 1 1 _ (by omega), α.face1]; rfl
  face2 := by rw [← F.map_face 1 2 _ (by omega), α.face2]; rfl

/-- Transport of a tetrahedron. -/
def tet {a b c d : K.Obj}
    {p01 : K.PathSpace a b} {p02 : K.PathSpace a c} {p03 : K.PathSpace a d}
    {p12 : K.PathSpace b c} {p13 : K.PathSpace b d} {p23 : K.PathSpace c d}
    {τ0 : K.Triangle p12 p13 p23} {τ1 : K.Triangle p02 p03 p23}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω : K.Tetrahedron τ0 τ1 τ2 τ3) :
    L.Tetrahedron (F.tri τ0) (F.tri τ1) (F.tri τ2) (F.tri τ3) where
  simplex := F.map 3 ω.simplex
  face0 := by rw [← F.map_face 2 0 _ (by omega), ω.face0]; rfl
  face1 := by rw [← F.map_face 2 1 _ (by omega), ω.face1]; rfl
  face2 := by rw [← F.map_face 2 2 _ (by omega), ω.face2]; rfl
  face3 := by rw [← F.map_face 2 3 _ (by omega), ω.face3]; rfl

lemma path2_refl {a b : K.Obj} (p : K.PathSpace a b) :
    F.path2 (K.reflPath2 p) = L.reflPath2 (F.path p) :=
  path2_ext (F.map_degen 1 1 p.simplex (by omega))

/-! #### Preservation of the fixed recipes

Each lemma states: if the arguments of a recipe in `L` have, as simplices, the images of the
arguments of the same recipe in `K`, then so does the result. -/

section Recipes

variable {a b c d e : K.Obj} {a' b' c' d' e' : L.Obj}

lemma compSimplex_map (p : K.PathSpace a b) (q : K.PathSpace b c)
    (p' : L.PathSpace a' b') (q' : L.PathSpace b' c')
    (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex) :
    L.compSimplex p' q' = F.map 2 (K.compSimplex p q) := by
  unfold KanComplex.compSimplex
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.compHorn]
  split_ifs <;> assumption

lemma compPath_map (p : K.PathSpace a b) (q : K.PathSpace b c)
    (p' : L.PathSpace a' b') (q' : L.PathSpace b' c')
    (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex) :
    (L.compPath p' q').simplex = F.map 1 (K.compPath p q).simplex := by
  change L.face 1 1 (L.compSimplex p' q') = F.map 1 (K.face 1 1 (K.compSimplex p q))
  rw [F.map_face 1 1 _ (by omega), F.compSimplex_map p q p' q' hp hq]

lemma compTriangle_map (p : K.PathSpace a b) (q : K.PathSpace b c)
    (p' : L.PathSpace a' b') (q' : L.PathSpace b' c')
    (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex) :
    (L.compTriangle p' q').simplex = F.map 2 (K.compTriangle p q).simplex :=
  F.compSimplex_map p q p' q' hp hq

lemma reflPath_map (x : K.Obj) (x' : L.Obj) (hx : x' = F.map 0 x) :
    (L.reflPath x').simplex = F.map 1 (K.reflPath x).simplex := by
  subst hx
  exact (F.map_degen 0 0 x (by omega)).symm

lemma reflPath2_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hp : p'.simplex = F.map 1 p.simplex) :
    (L.reflPath2 p').simplex = F.map 2 (K.reflPath2 p).simplex := by
  change L.degen 1 1 p'.simplex = F.map 2 (K.degen 1 1 p.simplex)
  rw [hp, F.map_degen 1 1 _ (by omega)]

lemma symmPath2_map {p q : K.PathSpace a b} (α : K.Path2 p q)
    {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q') (hb : b' = F.map 0 b)
    (hp : p'.simplex = F.map 1 p.simplex) (hα : α'.simplex = F.map 2 α.simplex) :
    (L.symmPath2 α').simplex = F.map 2 (K.symmPath2 α).simplex := by
  dsimp only [KanComplex.symmPath2]
  rw [F.map_face 2 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath2_map _ _ (F.reflPath_map b b' hb)
  · exact F.reflPath2_map _ _ hp
  · exact hα

lemma sourceDegenerateTriangle_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hp : p'.simplex = F.map 1 p.simplex) :
    (L.sourceDegenerateTriangle p').simplex = F.map 2 (K.sourceDegenerateTriangle p).simplex := by
  change L.degen 1 0 p'.simplex = F.map 2 (K.degen 1 0 p.simplex)
  rw [hp, F.map_degen 1 0 _ (by omega)]

lemma triangleComparisonSimplex_map {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' m' q') (τ₂' : L.Triangle p' n' q')
    (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex) :
    L.triangleComparisonSimplex τ₁' τ₂' = F.map 3 (K.triangleComparisonSimplex τ₁ τ₂) := by
  unfold KanComplex.triangleComparisonSimplex
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.triangleComparisonHorn]
  split_ifs
  · exact F.reflPath2_map _ _ hq
  · exact h₂
  · exact h₁

lemma trianglePath2_map {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q)
    {p' : L.PathSpace a' b'} {m' n' : L.PathSpace a' c'} {q' : L.PathSpace b' c'}
    (τ₁' : L.Triangle p' m' q') (τ₂' : L.Triangle p' n' q')
    (hq : q'.simplex = F.map 1 q.simplex)
    (h₁ : τ₁'.simplex = F.map 2 τ₁.simplex) (h₂ : τ₂'.simplex = F.map 2 τ₂.simplex) :
    (L.trianglePath2 τ₁' τ₂').simplex = F.map 2 (K.trianglePath2 τ₁ τ₂).simplex := by
  change L.face 2 1 (L.triangleComparisonSimplex τ₁' τ₂') =
    F.map 2 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂))
  rw [F.map_face 2 1 _ (by omega), F.triangleComparisonSimplex_map τ₁ τ₂ τ₁' τ₂' hq h₁ h₂]

lemma assocTriangle_map (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d)
    (p' : L.PathSpace a' b') (q' : L.PathSpace b' c') (r' : L.PathSpace c' d')
    (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex)
    (hr : r'.simplex = F.map 1 r.simplex) :
    (L.assocTriangle p' q' r').simplex = F.map 2 (K.assocTriangle p q r).simplex := by
  dsimp only [KanComplex.assocTriangle]
  rw [F.map_face 2 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.compTriangle_map _ _ _ _ hq hr
  · exact F.compTriangle_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr
  · exact F.compTriangle_map _ _ _ _ hp hq

lemma associatorPath2_map (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d)
    (p' : L.PathSpace a' b') (q' : L.PathSpace b' c') (r' : L.PathSpace c' d')
    (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex)
    (hr : r'.simplex = F.map 1 r.simplex) :
    (L.associatorPath2 p' q' r').simplex = F.map 2 (K.associatorPath2 p q r).simplex :=
  F.trianglePath2_map _ _ _ _ (F.compPath_map _ _ _ _ hq hr)
    (F.assocTriangle_map _ _ _ _ _ _ hp hq hr)
    (F.compTriangle_map _ _ _ _ hp (F.compPath_map _ _ _ _ hq hr))

lemma whiskerRightTriangle_map {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c)
    {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q') (r' : L.PathSpace b' c')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex)
    (hα : α'.simplex = F.map 2 α.simplex) (hr : r'.simplex = F.map 1 r.simplex) :
    (L.whiskerRightTriangle α' r').simplex = F.map 2 (K.whiskerRightTriangle α r).simplex := by
  dsimp only [KanComplex.whiskerRightTriangle]
  rw [F.map_face 2 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.sourceDegenerateTriangle_map _ _ hr
  · exact F.compTriangle_map _ _ _ _ hp hr
  · exact F.symmPath2_map _ _ hb hp hα

lemma whiskerRightPath2_map {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c)
    {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q') (r' : L.PathSpace b' c')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex)
    (hq : q'.simplex = F.map 1 q.simplex)
    (hα : α'.simplex = F.map 2 α.simplex) (hr : r'.simplex = F.map 1 r.simplex) :
    (L.whiskerRightPath2 α' r').simplex = F.map 2 (K.whiskerRightPath2 α r).simplex :=
  F.trianglePath2_map _ _ _ _ hr (F.whiskerRightTriangle_map _ _ _ _ hb hp hα hr)
    (F.compTriangle_map _ _ _ _ hq hr)

lemma whiskerLeftSimplex_map (r : K.PathSpace c a) {p q : K.PathSpace a b} (α : K.Path2 p q)
    (r' : L.PathSpace c' a') {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q')
    (hr : r'.simplex = F.map 1 r.simplex) (hp : p'.simplex = F.map 1 p.simplex)
    (hq : q'.simplex = F.map 1 q.simplex) (hα : α'.simplex = F.map 2 α.simplex) :
    L.whiskerLeftSimplex r' α' = F.map 3 (K.whiskerLeftSimplex r α) := by
  unfold KanComplex.whiskerLeftSimplex
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftHorn]
  split_ifs
  · exact hα
  · exact F.compTriangle_map _ _ _ _ hr hq
  · exact F.compTriangle_map _ _ _ _ hr hp

lemma whiskerLeftPath2_map (r : K.PathSpace c a) {p q : K.PathSpace a b} (α : K.Path2 p q)
    (r' : L.PathSpace c' a') {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q')
    (hr : r'.simplex = F.map 1 r.simplex) (hp : p'.simplex = F.map 1 p.simplex)
    (hq : q'.simplex = F.map 1 q.simplex) (hα : α'.simplex = F.map 2 α.simplex) :
    (L.whiskerLeftPath2 r' α').simplex = F.map 2 (K.whiskerLeftPath2 r α).simplex := by
  change L.face 2 1 (L.whiskerLeftSimplex r' α') = F.map 2 (K.face 2 1 (K.whiskerLeftSimplex r α))
  rw [F.map_face 2 1 _ (by omega), F.whiskerLeftSimplex_map r α r' α' hr hp hq hα]

lemma whiskerLeftWhiskerRightMidPath2_map (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d)
    (α' : L.PathSpace a' b') {β' γ' : L.PathSpace b' c'} (η' : L.Path2 β' γ')
    (δ' : L.PathSpace c' d') (hc : c' = F.map 0 c)
    (hα : α'.simplex = F.map 1 α.simplex) (hβ : β'.simplex = F.map 1 β.simplex)
    (hγ : γ'.simplex = F.map 1 γ.simplex) (hη : η'.simplex = F.map 2 η.simplex)
    (hδ : δ'.simplex = F.map 1 δ.simplex) :
    (L.whiskerLeftWhiskerRightMidPath2 α' η' δ').simplex =
      F.map 2 (K.whiskerLeftWhiskerRightMidPath2 α η δ).simplex := by
  dsimp only [KanComplex.whiskerLeftWhiskerRightMidPath2]
  rw [F.map_face 2 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftWhiskerRightMidHorn]
  split_ifs
  · exact F.whiskerRightPath2_map _ _ _ _ hc hβ hγ hη hδ
  · exact F.compTriangle_map _ _ _ _ hα (F.compPath_map _ _ _ _ hγ hδ)
  · exact F.assocTriangle_map _ _ _ _ _ _ hα hβ hδ

lemma transPath2_map {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r)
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

lemma invSimplex_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hp : p'.simplex = F.map 1 p.simplex) :
    L.invSimplex p' = F.map 2 (K.invSimplex p) := by
  unfold KanComplex.invSimplex
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.invHorn]
  split_ifs
  · exact F.reflPath_map a a' ha
  · exact hp

lemma invPath_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.invPath p').simplex = F.map 1 (K.invPath p).simplex := by
  change L.face 1 0 (L.invSimplex p') = F.map 1 (K.face 1 0 (K.invSimplex p))
  rw [F.map_face 1 0 _ (by omega), F.invSimplex_map p p' ha hp]

lemma rightInverseTriangle_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.rightInverseTriangle p').simplex = F.map 2 (K.rightInverseTriangle p).simplex :=
  F.invSimplex_map p p' ha hp

lemma rightInversePath2_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.rightInversePath2 p').simplex = F.map 2 (K.rightInversePath2 p).simplex :=
  F.symmPath2_map _ _ ha (F.reflPath_map a a' ha)
    (F.trianglePath2_map _ _ _ _ (F.invPath_map p p' ha hp)
      (F.rightInverseTriangle_map p p' ha hp)
      (F.compTriangle_map _ _ _ _ hp (F.invPath_map p p' ha hp)))

lemma reflPath3_map {p q : K.PathSpace a b} (α : K.Path2 p q)
    {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q') (hα : α'.simplex = F.map 2 α.simplex) :
    (L.reflPath3 α').simplex = F.map 3 (K.reflPath3 α).simplex := by
  change L.degen 2 1 α'.simplex = F.map 3 (K.degen 2 1 α.simplex)
  rw [hα, F.map_degen 2 1 _ (by omega)]

lemma transPath3_map {p q : K.PathSpace a b} {α β γ : K.Path2 p q}
    (η : K.Path3 α β) (θ : K.Path3 β γ)
    {p' q' : L.PathSpace a' b'} {α' β' γ' : L.Path2 p' q'}
    (η' : L.Path3 α' β') (θ' : L.Path3 β' γ')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex)
    (hη : η'.simplex = F.map 3 η.simplex) (hθ : θ'.simplex = F.map 3 θ.simplex) :
    (L.transPath3 η' θ').simplex = F.map 3 (K.transPath3 η θ).simplex := by
  dsimp only [KanComplex.transPath3]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath3_map _ _ (F.reflPath2_map _ _ (F.reflPath_map b b' hb))
  · exact hθ
  · exact hη
  · exact F.reflPath3_map _ _ (F.reflPath2_map _ _ hp)

lemma symmPath3_map {p q : K.PathSpace a b} {α β : K.Path2 p q} (η : K.Path3 α β)
    {p' q' : L.PathSpace a' b'} {α' β' : L.Path2 p' q'} (η' : L.Path3 α' β')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex)
    (hα : α'.simplex = F.map 2 α.simplex) (hη : η'.simplex = F.map 3 η.simplex) :
    (L.symmPath3 η').simplex = F.map 3 (K.symmPath3 η).simplex := by
  dsimp only [KanComplex.symmPath3]
  rw [F.map_face 3 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath3_map _ _ (F.reflPath2_map _ _ (F.reflPath_map b b' hb))
  · exact F.reflPath3_map _ _ hα
  · exact hη
  · exact F.reflPath3_map _ _ (F.reflPath2_map _ _ hp)

section Pentagon

variable (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e)
  (p' : L.PathSpace a' b') (q' : L.PathSpace b' c') (r' : L.PathSpace c' d')
  (s' : L.PathSpace d' e')
  (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex)
  (hr : r'.simplex = F.map 1 r.simplex) (hs : s'.simplex = F.map 1 s.simplex)
include hp hq hr hs

omit hp in
lemma whiskerLeftCompTriangle_map :
    (L.whiskerLeftCompTriangle q' r' s').simplex =
      F.map 2 (K.whiskerLeftCompTriangle q r s).simplex := by
  dsimp only [KanComplex.whiskerLeftCompTriangle]
  rw [F.map_face 2 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftCompHorn]
  split_ifs
  · exact F.compTriangle_map _ _ _ _ hr hs
  · exact F.compTriangle_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs)
  · exact F.compTriangle_map _ _ _ _ hq hr

lemma pentagonRightBackTriangle_map :
    (L.pentagonRightBackTriangle p' q' r' s').simplex =
      F.map 2 (K.pentagonRightBackTriangle p q r s).simplex := by
  dsimp only [KanComplex.pentagonRightBackTriangle]
  rw [F.map_face 2 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonRightBackHorn]
  split_ifs
  · exact F.compTriangle_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs)
  · exact F.assocTriangle_map _ _ _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr hs
  · exact F.compTriangle_map _ _ _ _ hp hq

lemma pentagonInnerBackTriangle_map (hd : d' = F.map 0 d) :
    (L.pentagonInnerBackTriangle p' q' r' s').simplex =
      F.map 2 (K.pentagonInnerBackTriangle p q r s).simplex := by
  dsimp only [KanComplex.pentagonInnerBackTriangle]
  rw [F.map_face 2 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonInnerBackHorn]
  split_ifs
  · exact F.whiskerLeftCompTriangle_map q r s q' r' s' hq hr hs
  · exact F.whiskerRightTriangle_map _ _ _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr)
      (F.associatorPath2_map _ _ _ _ _ _ hp hq hr) hs
  · exact F.compTriangle_map _ _ _ _ hp (F.compPath_map _ _ _ _ hq hr)

lemma pentagonInnerRightReflSimplex_map (hd : d' = F.map 0 d) :
    L.pentagonInnerRightReflSimplex p' q' r' s' =
      F.map 3 (K.pentagonInnerRightReflSimplex p q r s) := by
  unfold KanComplex.pentagonInnerRightReflSimplex
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonInnerRightReflHorn]
  split_ifs
  · exact F.reflPath2_map _ _ (F.compPath_map _ _ _ _
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hp hq) hr) hs)
  · exact F.pentagonRightBackTriangle_map p q r s p' q' r' s' hp hq hr hs
  · exact F.pentagonInnerBackTriangle_map p q r s p' q' r' s' hp hq hr hs hd

lemma pentagonInnerRightFrontPath2_map (hd : d' = F.map 0 d) :
    (L.pentagonInnerRightFrontPath2 p' q' r' s').simplex =
      F.map 2 (K.pentagonInnerRightFrontPath2 p q r s).simplex := by
  dsimp only [KanComplex.pentagonInnerRightFrontPath2]
  rw [F.map_face 2 0 _ (by omega),
    F.pentagonInnerRightReflSimplex_map p q r s p' q' r' s' hp hq hr hs hd]

end Pentagon

end Recipes

/-! #### Transported fixed-recipe tetrahedra -/

/-- A tetrahedron with the mixed-whiskering normalized boundary is carried by a strict map to a
tetrahedron with the same recipe boundary at the transported data, in the same face order. -/
def mixedTet {a b c d : K.Obj} (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d)
    (T : K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
      (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle) :
    L.Tetrahedron (L.reflPath2 (L.reflPath (F.obj d))).toTriangle
      (L.symmPath2 (L.associatorPath2 (F.path α) (F.path γ) (F.path δ))).toTriangle
      (L.whiskerRightPath2 (L.whiskerLeftPath2 (F.path α) (F.path2 η)) (F.path δ)).toTriangle
      (L.whiskerLeftWhiskerRightMidPath2 (F.path α) (F.path2 η) (F.path δ)).toTriangle where
  simplex := F.map 3 T.simplex
  face0 := by
    rw [← F.map_face 2 0 _ (by omega), T.face0]
    exact (F.reflPath2_map _ _ (F.reflPath_map _ _ rfl)).symm
  face1 := by
    rw [← F.map_face 2 1 _ (by omega), T.face1]
    exact (F.symmPath2_map _ _ rfl
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ rfl rfl) rfl)
      (F.associatorPath2_map _ _ _ _ _ _ rfl rfl rfl)).symm
  face2 := by
    rw [← F.map_face 2 2 _ (by omega), T.face2]
    exact (F.whiskerRightPath2_map _ _ _ _ rfl (F.compPath_map _ _ _ _ rfl rfl)
      (F.compPath_map _ _ _ _ rfl rfl) (F.whiskerLeftPath2_map _ _ _ _ rfl rfl rfl rfl) rfl).symm
  face3 := by
    rw [← F.map_face 2 3 _ (by omega), T.face3]
    exact (F.whiskerLeftWhiskerRightMidPath2_map _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).symm

/-- A 3-cell contracting the inner-right pentagon front 2-cell is carried by a strict map to such a
3-cell at the transported data, with all four faces the recipe faces in the same order. -/
def pentagonPath3 {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (T : K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) :
    L.Path3 (L.pentagonInnerRightFrontPath2 (F.path p) (F.path q) (F.path r) (F.path s))
      (L.reflPath2 (L.compPath (F.path q) (L.compPath (F.path r) (F.path s)))) where
  simplex := F.map 3 T.simplex
  face0 := by
    rw [← F.map_face 2 0 _ (by omega), T.face0]
    exact (F.reflPath2_map _ _ (F.reflPath_map _ _ rfl)).symm
  face1 := by
    rw [← F.map_face 2 1 _ (by omega), T.face1]
    exact (F.reflPath2_map _ _
      (F.compPath_map _ _ _ _ rfl (F.compPath_map _ _ _ _ rfl rfl))).symm
  face2 := by
    rw [← F.map_face 2 2 _ (by omega), T.face2]
    exact (F.pentagonInnerRightFrontPath2_map p q r s _ _ _ _ rfl rfl rfl rfl rfl).symm
  face3 := by
    rw [← F.map_face 2 3 _ (by omega), T.face3]
    exact (F.reflPath2_map _ _
      (F.compPath_map _ _ _ _ rfl (F.compPath_map _ _ _ _ rfl rfl))).symm

end Hom

end NKan

namespace ChosenKan

variable {K L : ChosenKan.{0}}

/-- **Strict maps are strict for the native interface.** -/
noncomputable def Hom.toN (f : K ⟶ L) : NKan.Hom K.toNKan L.toNKan where
  map n σ := f.hom.app _ σ
  map_face n i σ hi := by
    change f.hom.app _ (K.nface n i σ) = L.nface n i (f.hom.app _ σ)
    rw [K.nface_eq hi, L.nface_eq hi]
    exact NatTrans.naturality_apply f.hom _ σ
  map_degen n i σ hi := by
    change f.hom.app _ (K.ndegen n i σ) = L.ndegen n i (f.hom.app _ σ)
    rw [K.ndegen_eq hi, L.ndegen_eq hi]
    exact NatTrans.naturality_apply f.hom _ σ
  map_fill {n m} Λ := by
    change f.hom.app _ (K.nfill Λ) = L.nfill _
    unfold nfill
    rw [← SSet.yonedaEquiv_comp, f.strict]
    congr 2
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, horn.IsCompatible.ι_desc]
    erw [horn.IsCompatible.ι_desc]
    simp only [hornFamily, NaturalCoherence.yonedaEquiv_symm_comp]
    rfl


/-! ### Strictly natural fixed-recipe tetrahedra -/

section NaturalTetrahedra

variable {A : SSet.{0}}

/-- The strict extension `U F A ⟶ U K` of `x`, in the native interface. -/
noncomputable abbrev liftN (K : ChosenKan.{0}) (x : A ⟶ K.X) :
    NKan.Hom (free A).toNKan K.toNKan :=
  Hom.toN (lift K x)

section Mixed

variable {a b c d : (free A).toNKan.Obj} (α : (free A).toNKan.PathSpace a b)
  {β γ : (free A).toNKan.PathSpace b c} (η : (free A).toNKan.Path2 β γ)
  (δ : (free A).toNKan.PathSpace c d)

/-- **The natural mixed-whiskering tetrahedron.** At every chosen Kan complex `K` and every
`x : A ⟶ U K`, a tetrahedron of `K` whose four faces, in the order `d₀, d₁, d₂, d₃`, are the
fixed-recipe triangles of the normalized mixed-whiskering boundary at the transported data. -/
noncomputable def mixedFiller (K : ChosenKan.{0}) (x : A ⟶ K.X) :
    K.toNKan.Tetrahedron
      (K.toNKan.reflPath2 (K.toNKan.reflPath ((liftN K x).obj d))).toTriangle
      (K.toNKan.symmPath2 (K.toNKan.associatorPath2 ((liftN K x).path α) ((liftN K x).path γ)
        ((liftN K x).path δ))).toTriangle
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 ((liftN K x).path α)
        ((liftN K x).path2 η)) ((liftN K x).path δ)).toTriangle
      (K.toNKan.whiskerLeftWhiskerRightMidPath2 ((liftN K x).path α) ((liftN K x).path2 η)
        ((liftN K x).path δ)).toTriangle :=
  (liftN K x).mixedTet α η δ ((free A).toNKan.mixedNormalizedBoundary_native α η δ)

/-- Strict naturality of `mixedFiller`. -/
lemma mixedFiller_strict {K L : ChosenKan.{0}} (f : K ⟶ L) (x : A ⟶ K.X) :
    f.hom.app _ (mixedFiller α η δ K x).simplex = (mixedFiller α η δ L (x ≫ f.hom)).simplex := by
  change f.hom.app _ ((lift K x).hom.app _ _) = (lift L (x ≫ f.hom)).hom.app _ _
  rw [← lift_comp_strict]
  rfl

/-- The uniform 3-boundary in `U F A` of the mixed-whiskering recipe faces. -/
noncomputable def mixedBoundary : UniformBoundary A 3 :=
  ∂Δ[3].ι ≫ yonedaEquiv.symm ((free A).toNKan.mixedNormalizedBoundary_native α η δ).simplex

lemma mixedBoundary_eval (K : ChosenKan.{0}) (x : A ⟶ K.X) :
    (mixedBoundary α η δ).eval K x =
      ∂Δ[3].ι ≫ yonedaEquiv.symm (mixedFiller α η δ K x).simplex := by
  simp only [UniformBoundary.eval, mixedBoundary, Category.assoc]
  congr 1
  apply yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- **The mixed-whiskering boundary has a strictly natural filler** (via the universal filler
theorem `exists_naturalFiller_iff`), and at each `(K, x)` the filler is the tetrahedron
`mixedFiller`, whose faces are the unchanged chosen recipe triangles in order. -/
theorem mixedBoundary_naturalFiller :
    ∃ ω : NatOp A (Δ[3] : SSet.{0}), IsNaturalFiller (mixedBoundary α η δ) ω ∧
      ∀ (K : ChosenKan.{0}) (x : A ⟶ K.X),
        yonedaEquiv (ω.op K x) = (mixedFiller α η δ K x).simplex := by
  refine ⟨(NatOp.equiv A _).symm
    (yonedaEquiv.symm ((free A).toNKan.mixedNormalizedBoundary_native α η δ).simplex),
    fun K x => ?_, fun K x => ?_⟩
  · rw [NatOp.equiv_symm_op, mixedBoundary_eval]
    congr 1
    apply yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · rw [NatOp.equiv_symm_op, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end Mixed

section Pentagon

variable {a b c d e : (free A).toNKan.Obj} (p : (free A).toNKan.PathSpace a b)
  (q : (free A).toNKan.PathSpace b c) (r : (free A).toNKan.PathSpace c d)
  (s : (free A).toNKan.PathSpace d e)

/-- **The natural inner-right pentagon 3-cell.** At every `K` and `x : A ⟶ U K`, a 3-cell of `K`
contracting the chosen inner-right pentagon front 2-cell at the transported paths, with faces
`d₀ = reflPath2 (reflPath _)`, `d₁ = reflPath2 (q · (r · s))`, `d₂ =` the front 2-cell and
`d₃ = reflPath2 (q · (r · s))`, all at the unchanged chosen composites. -/
noncomputable def pentagonFiller (K : ChosenKan.{0}) (x : A ⟶ K.X) :
    K.toNKan.Path3
      (K.toNKan.pentagonInnerRightFrontPath2 ((liftN K x).path p) ((liftN K x).path q)
        ((liftN K x).path r) ((liftN K x).path s))
      (K.toNKan.reflPath2 (K.toNKan.compPath ((liftN K x).path q)
        (K.toNKan.compPath ((liftN K x).path r) ((liftN K x).path s)))) :=
  (liftN K x).pentagonPath3 p q r s ((free A).toNKan.frontSeedFS2_native p q r s)

lemma pentagonFiller_strict {K L : ChosenKan.{0}} (f : K ⟶ L) (x : A ⟶ K.X) :
    f.hom.app _ (pentagonFiller p q r s K x).simplex =
      (pentagonFiller p q r s L (x ≫ f.hom)).simplex := by
  change f.hom.app _ ((lift K x).hom.app _ _) = (lift L (x ≫ f.hom)).hom.app _ _
  rw [← lift_comp_strict]
  rfl

/-- The uniform 3-boundary in `U F A` of the inner-right pentagon recipe faces. -/
noncomputable def pentagonBoundary : UniformBoundary A 3 :=
  ∂Δ[3].ι ≫ yonedaEquiv.symm ((free A).toNKan.frontSeedFS2_native p q r s).simplex

lemma pentagonBoundary_eval (K : ChosenKan.{0}) (x : A ⟶ K.X) :
    (pentagonBoundary p q r s).eval K x =
      ∂Δ[3].ι ≫ yonedaEquiv.symm (pentagonFiller p q r s K x).simplex := by
  simp only [UniformBoundary.eval, pentagonBoundary, Category.assoc]
  congr 1
  apply yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- **The inner-right pentagon boundary has a strictly natural filler**, realized at every
`(K, x)` by the 3-cell `pentagonFiller`. -/
theorem pentagonBoundary_naturalFiller :
    ∃ ω : NatOp A (Δ[3] : SSet.{0}), IsNaturalFiller (pentagonBoundary p q r s) ω ∧
      ∀ (K : ChosenKan.{0}) (x : A ⟶ K.X),
        yonedaEquiv (ω.op K x) = (pentagonFiller p q r s K x).simplex := by
  refine ⟨(NatOp.equiv A _).symm
    (yonedaEquiv.symm ((free A).toNKan.frontSeedFS2_native p q r s).simplex),
    fun K x => ?_, fun K x => ?_⟩
  · rw [NatOp.equiv_symm_op, pentagonBoundary_eval]
    congr 1
    apply yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · rw [NatOp.equiv_symm_op, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end Pentagon

end NaturalTetrahedra

end ChosenKan

end NaturalCoherence
