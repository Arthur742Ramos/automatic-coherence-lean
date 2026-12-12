import NaturalCoherence.Circle

/-!
# The universal cover of the circle and the vanishing of higher homotopy

This file proves that every uniform boundary of dimension `≥ 3` over the simplicial `circle` has a
strictly natural filler (`forall_exists_naturalFiller_circle_three`, `exists_naturalFiller_circle`),
i.e. the higher homotopy classes of the free chosen Kan replacement `U F circle` vanish
(`subsingleton_homotopyClasses_circle`). It does **not** use a comparison of `circle ⟶ BZ` as a weak
equivalence. It uses the universal cover instead.

* `Cover.P φ`: for `φ : B ⟶ BZ`, the pullback of the path fibration `EZ ⟶ BZ` along `φ`, written
  concretely. An `n`-simplex is `(σ, c)` with `σ` a simplex of `B` and `c : ℤ` the value of the
  potential at the vertex `0`. `Cover.fibration_pr`, `Cover.kanComplex_P`: it is a Kan fibration
  over `B`, so a Kan complex if `B` is one.
* `Cover.M φ π h`: for a Kan fibration `π : E ⟶ Y` and `h : P φ ⟶ Y`, the twisted mapping object
  over `B`, whose sections are maps `P φ ⟶ E` over `Y` (`Cover.ofSection`). `Cover.fibration_Mpr`:
  it is a Kan fibration over `B`.
* `Cover.anodyne_basePt`: if `j : circle ⟶ B` is anodyne and the loop has winding number one, the
  base point `Δ[0] ⟶ P φ` is anodyne. A section of `M` over the circle is built by walking along
  the fiber `ℤ` (`Cover.walkV`, `Cover.walkE`) and extended along `j`.
  `Cover.isContractibleKan_P`: then `P φ` is a contractible Kan complex.
* `Cover.glue_boundary`: integer cocycles on all faces of `∂Δ[k + 3]` glue. `BZ_extends`,
  `subsingleton_homotopyClasses_BZ`: the higher homotopy classes of `BZ` vanish.
* `Cover.extends_of_isContractibleKan_P`: if `P φ` is contractible, every map `∂Δ[k + 3] ⟶ B`
  extends. Lift it to `P φ`, extend there and project.
* For `B = U F circle` and `φ = circleCoc` (the strict extension of `circle.toBZ`):
  `isContractibleKan_circleCover`, `circle_extends`, `exists_naturalFiller_circle`.

Not proved here: that `circleCoc` induces a bijection on `π₁` (so that it is a weak equivalence in
the combinatorial sense), and any comparison with topological realization.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace NaturalCoherence

open Cocycle

lemma yonedaEquiv_δ_comp {X : SSet.{u}} {n : ℕ} (j : Fin (n + 2)) (b : Δ[n + 1] ⟶ X) :
    yonedaEquiv (stdSimplex.δ j ≫ b) = X.δ j (yonedaEquiv b) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply b, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

/-- The faces of a compatible horn family, as simplices, satisfy the simplicial identities. -/
lemma horn_compat_elem {X : SSet.{u}} {m : ℕ} {i : Fin (m + 3)}
    {f : ∀ j : Fin (m + 3), j ≠ i → (Δ[m + 1] ⟶ X)} (hf : horn.IsCompatible f)
    (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (yonedaEquiv (f j hj)) =
      X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (yonedaEquiv (f k hk)) := by
  rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp]
  exact congrArg _ (hf j k hj hk hjk)

/-- A relative horn-filling criterion for Kan fibrations. -/
lemma fibration_of_horn {X Y : SSet.{u}} (p : X ⟶ Y)
    (H : ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (f : ∀ j, j ≠ i → (Δ[n] ⟶ X)), horn.IsCompatible f →
      ∀ b : Δ[n + 1] ⟶ Y, (∀ j hj, f j hj ≫ p = stdSimplex.δ j ≫ b) →
      ∃ ψ : Δ[n + 1] ⟶ X, (∀ j hj, stdSimplex.δ j ≫ ψ = f j hj) ∧ ψ ≫ p = b) :
    Fibration p := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hf
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := H _ (horn.IsCompatible.of_hom t) b (fun j hj => by
    rw [Category.assoc, sq.w, ← Category.assoc, horn.ι_ι])
  exact ⟨⟨{ l := ψ
            fac_left := horn.hom_ext' (fun j hj => by rw [← Category.assoc, horn.ι_ι, h1])
            fac_right := h2 }⟩⟩

namespace Cover

variable {B : SSet.{u}} (φ : B ⟶ BZ.{u})

/-- The integer cocycle of a simplex of `B`, through `φ : B ⟶ BZ`. -/
def coc {n : SimplexCategoryᵒᵖ} (σ : B.obj n) (p q : Fin (n.unop.len + 1)) : ℤ :=
  (φ.app n σ).down.1 p q

lemma coc_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (σ : B.obj m) (p q : Fin (n.unop.len + 1)) :
    coc φ (B.map θ σ) p q = coc φ σ (θ.unop.toOrderHom p) (θ.unop.toOrderHom q) := by
  unfold coc
  rw [NatTrans.naturality_apply]
  rfl

lemma coc_add {n : SimplexCategoryᵒᵖ} (σ : B.obj n) (p q r : Fin (n.unop.len + 1)) :
    coc φ σ p q + coc φ σ q r = coc φ σ p r :=
  (φ.app n σ).down.2 p q r

lemma coc_self {n : SimplexCategoryᵒᵖ} (σ : B.obj n) (p : Fin (n.unop.len + 1)) :
    coc φ σ p p = 0 := C.diag _ _

/-- The pulled-back universal cover `P = B ×_BZ EZ`. An `n`-simplex is a simplex `σ` of `B`
together with the value `c` of the potential at the vertex `0`; the potential at the vertex `q`
is `c + coc σ 0 q`. -/
def P : SSet.{u} where
  obj n := B.obj n × ULift.{u} ℤ
  map θ := ↾fun x => (B.map θ x.1, ⟨x.2.down + coc φ x.1 0 (θ.unop.toOrderHom 0)⟩)
  map_id n := by
    ext x
    · simp
    · change x.2.down + coc φ x.1 0 0 = x.2.down
      rw [coc_self]; simp
  map_comp {l m n} θ ψ := by
    ext x
    · simp
    · change x.2.down + coc φ x.1 0 ((θ ≫ ψ).unop.toOrderHom 0) =
        x.2.down + coc φ x.1 0 (θ.unop.toOrderHom 0) +
          coc φ (B.map θ x.1) 0 (ψ.unop.toOrderHom 0)
      rw [coc_map]
      have h := coc_add φ x.1 0 (θ.unop.toOrderHom 0)
        (θ.unop.toOrderHom (ψ.unop.toOrderHom 0))
      have : (θ ≫ ψ).unop.toOrderHom 0 = θ.unop.toOrderHom (ψ.unop.toOrderHom 0) := rfl
      rw [this]
      omega

@[simp]
lemma P_map_fst {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : (P φ).obj m) :
    ((P φ).map θ x).1 = B.map θ x.1 := rfl

@[simp]
lemma P_map_snd {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : (P φ).obj m) :
    ((P φ).map θ x).2.down = x.2.down + coc φ x.1 0 (θ.unop.toOrderHom 0) := rfl

/-- A simplex of `P`. -/
abbrev Pmk {n : SimplexCategoryᵒᵖ} (σ : B.obj n) (c : ℤ) : (P φ).obj n := (σ, ⟨c⟩)

/-- The covering projection. -/
def pr : P φ ⟶ B where
  app _ := ↾fun x => x.1

@[simp]
lemma pr_app {n : SimplexCategoryᵒᵖ} (x : (P φ).obj n) : (pr φ).app n x = x.1 := rfl

lemma coc_δ {n : ℕ} (σ : B _⦋n + 1⦌) (j : Fin (n + 2)) (p q : Fin (n + 1)) :
    coc φ (B.δ j σ) p q = coc φ σ (j.succAbove p) (j.succAbove q) :=
  coc_map φ (SimplexCategory.δ j).op σ p q

lemma P_δ_snd {n : ℕ} (j : Fin (n + 2)) (x : (P φ) _⦋n + 1⦌) :
    ((P φ).δ j x).2.down = x.2.down + coc φ x.1 0 (j.succAbove 0) := rfl

lemma P_δ_fst {n : ℕ} (j : Fin (n + 2)) (x : (P φ) _⦋n + 1⦌) :
    ((P φ).δ j x).1 = B.δ j x.1 := rfl

/-- The shifts of two faces of a simplex agree on their common face. -/
lemma shift_compat {m : ℕ} (σ : B _⦋m + 2⦌) (j k : Fin (m + 3)) (hjk : j < k) :
    coc φ σ 0 (j.succAbove 0) +
        coc φ (B.δ j σ) 0 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove 0) =
      coc φ σ 0 (k.succAbove 0) +
        coc φ (B.δ k σ) 0 ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove 0) := by
  rw [coc_δ, coc_δ, succAbove_succAbove j k hjk]
  have h1 := coc_add φ σ 0 (j.succAbove 0)
    (k.succAbove ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove 0))
  have h2 := coc_add φ σ 0 (k.succAbove 0)
    (k.succAbove ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove 0))
  omega

/-- In a horn of `P` over a simplex `σ` of `B`, all faces have the same normalized potential. -/
lemma P_horn_const {n : ℕ} {i : Fin (n + 2)} {f : ∀ j, j ≠ i → (Δ[n] ⟶ P φ)}
    (hf : horn.IsCompatible f) (σ : B _⦋n + 1⦌)
    (hx : ∀ j hj, (yonedaEquiv (f j hj)).1 = B.δ j σ) (j k : Fin (n + 2)) (hj : j ≠ i)
    (hk : k ≠ i) :
    (yonedaEquiv (f j hj)).2.down - coc φ σ 0 (j.succAbove 0) =
      (yonedaEquiv (f k hk)).2.down - coc φ σ 0 (k.succAbove 0) := by
  cases n with
  | zero =>
    obtain rfl : j = k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rfl
  | succ m =>
    have key : ∀ j k (hj : j ≠ i) (hk : k ≠ i), j < k →
        (yonedaEquiv (f j hj)).2.down - coc φ σ 0 (j.succAbove 0) =
          (yonedaEquiv (f k hk)).2.down - coc φ σ 0 (k.succAbove 0) := by
      intro j k hj hk hjk
      have e := congrArg (fun x : (P φ) _⦋m⦌ => x.2.down) (horn_compat_elem hf j k hj hk hjk)
      simp only [P_δ_snd, hx] at e
      have := shift_compat φ σ j k hjk
      omega
    rcases lt_trichotomy j k with h | rfl | h
    · exact key j k hj hk h
    · rfl
    · exact (key k j hk hj h).symm

instance fibration_pr : Fibration (pr φ) := by
  apply fibration_of_horn
  intro n i f hf b hb
  have hx : ∀ j hj, (yonedaEquiv (f j hj)).1 = B.δ j (yonedaEquiv b) := by
    intro j hj
    have := congrArg yonedaEquiv (hb j hj)
    rwa [yonedaEquiv_comp, yonedaEquiv_δ_comp] at this
  let j₀ := i.succAbove 0
  have hj₀ : j₀ ≠ i := Fin.succAbove_ne i 0
  let z : (P φ) _⦋n + 1⦌ := Pmk φ (yonedaEquiv b)
    ((yonedaEquiv (f j₀ hj₀)).2.down - coc φ (yonedaEquiv b) 0 (j₀.succAbove 0))
  refine ⟨yonedaEquiv.symm z, fun j hj => ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    refine Prod.ext (hx j hj).symm (ULift.ext ?_)
    rw [P_δ_snd]
    have := P_horn_const φ hf (yonedaEquiv b) hx j₀ j hj₀ hj
    change (yonedaEquiv (f j₀ hj₀)).2.down - coc φ (yonedaEquiv b) 0 (j₀.succAbove 0) +
      coc φ (yonedaEquiv b) 0 (j.succAbove 0) = _
    omega
  · rw [yonedaEquiv_symm_comp]
    exact yonedaEquiv.injective (by simp [z])

/-- Over a Kan complex, the cover is a Kan complex. -/
lemma kanComplex_P [KanComplex B] : KanComplex (P φ) := by
  have : Fibration (pr φ ≫ terminal.from B) := inferInstance
  have h2 : IsFibrant (P φ) := by
    rw [isFibrant_iff]
    convert this
    exact terminal.hom_ext _ _
  exact h2

section Twisted

variable {E Y : SSet.{u}} (π : E ⟶ Y) (h : P φ ⟶ Y)

/-- The twisted mapping object: an `n`-simplex over `σ` is a `ℤ`-family of `n`-simplices of `E`,
the `c`-th lying over `h (σ, c)`. Maps `P ⟶ E` over `Y` are its sections over `B`. -/
def M : SSet.{u} where
  obj n := {s : B.obj n × (ℤ → E.obj n) // ∀ c, π.app n (s.2 c) = h.app n (Pmk φ s.1 c)}
  map {m n} θ := ↾fun s => ⟨(B.map θ s.1.1,
      fun c => E.map θ (s.1.2 (c - coc φ s.1.1 0 (θ.unop.toOrderHom 0)))), fun c => by
    dsimp only
    rw [NatTrans.naturality_apply, s.2, ← NatTrans.naturality_apply]
    congr 1
    exact Prod.ext rfl (ULift.ext (by simp))⟩
  map_id n := by
    ext s
    · simp
    · rename_i c
      change E.map (𝟙 n) (s.1.2 (c - coc φ s.1.1 0 0)) = s.1.2 c
      rw [coc_self, sub_zero]; simp
  map_comp {l m n} θ ψ := by
    ext s
    · simp
    · rename_i c
      change E.map (θ ≫ ψ) (s.1.2 (c - coc φ s.1.1 0 ((θ ≫ ψ).unop.toOrderHom 0))) =
        E.map ψ (E.map θ (s.1.2 (c - coc φ (B.map θ s.1.1) 0 (ψ.unop.toOrderHom 0) -
          coc φ s.1.1 0 (θ.unop.toOrderHom 0))))
      rw [coc_map]; simp only [Functor.map_comp, types_comp_apply]
      have h := coc_add φ s.1.1 0 (θ.unop.toOrderHom 0)
        (θ.unop.toOrderHom (ψ.unop.toOrderHom 0))
      have : (θ ≫ ψ).unop.toOrderHom 0 = θ.unop.toOrderHom (ψ.unop.toOrderHom 0) := rfl
      rw [this]
      exact congrArg (fun c' => E.map ψ (E.map θ (s.1.2 c'))) (by omega)

lemma M_δ_snd {n : ℕ} (j : Fin (n + 2)) (s : (M φ π h) _⦋n + 1⦌) (c : ℤ) :
    ((M φ π h).δ j s).1.2 c = E.δ j (s.1.2 (c - coc φ s.1.1 0 (j.succAbove 0))) := rfl

lemma M_δ_fst {n : ℕ} (j : Fin (n + 2)) (s : (M φ π h) _⦋n + 1⦌) :
    ((M φ π h).δ j s).1.1 = B.δ j s.1.1 := rfl

/-- The projection of the twisted mapping object. -/
def Mpr : M φ π h ⟶ B where
  app _ := ↾fun s => s.1.1

@[simp]
lemma Mpr_app {n : SimplexCategoryᵒᵖ} (s : (M φ π h).obj n) : (Mpr φ π h).app n s = s.1.1 := rfl

lemma M_app_eq {n : SimplexCategoryᵒᵖ} (s : (M φ π h).obj n) (c : ℤ) :
    π.app n (s.1.2 c) = h.app n (Pmk φ s.1.1 c) := s.2 c

instance fibration_Mpr [Fibration π] : Fibration (Mpr φ π h) := by
  apply fibration_of_horn
  intro n i f hf b hb
  set σ := yonedaEquiv b with hσ
  set x : ∀ j, j ≠ i → (M φ π h) _⦋n⦌ := fun j hj => yonedaEquiv (f j hj) with hxdef
  have hx : ∀ j hj, (x j hj).1.1 = B.δ j σ := by
    intro j hj
    have := congrArg yonedaEquiv (hb j hj)
    rwa [yonedaEquiv_comp, yonedaEquiv_δ_comp] at this
  let β : Fin (n + 2) → ℤ := fun j => coc φ σ 0 (j.succAbove 0)
  let g : ℤ → ∀ j, j ≠ i → (Δ[n] ⟶ E) := fun c j hj =>
    yonedaEquiv.symm ((x j hj).1.2 (c + β j))
  have hg : ∀ c, horn.IsCompatible (g c) := by
    intro c
    cases n with
    | zero => trivial
    | succ m =>
      intro j k hj hk hjk
      simp only [g, stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      have e := congrArg (fun s : (M φ π h) _⦋m⦌ =>
        s.1.2 (c + β j + coc φ (x j hj).1.1 0 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove 0)))
        (horn_compat_elem hf j k hj hk hjk)
      simp only [M_δ_snd] at e
      have e1 : c + β j + coc φ (x j hj).1.1 0 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove 0) -
          coc φ (yonedaEquiv (f j hj)).1.1 0 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove 0) =
          c + β j := by
        simp only [x]; omega
      have e2 : c + β j + coc φ (x j hj).1.1 0 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove 0) -
          coc φ (yonedaEquiv (f k hk)).1.1 0 ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove 0) =
          c + β k := by
        have h1 := hx j hj
        have h2 := hx k hk
        simp only [x] at h1 h2 ⊢
        rw [h1, h2]
        have := shift_compat φ σ j k hjk
        simp only [β]
        omega
      rw [e1, e2] at e
      exact e
  have hcomm : ∀ c j hj, g c j hj ≫ π = stdSimplex.δ j ≫
      yonedaEquiv.symm (h.app _ (Pmk φ σ c)) := by
    intro c j hj
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp, M_app_eq, hx j hj]
    exact congrArg _ (NatTrans.naturality_apply h (SimplexCategory.δ j).op (Pmk φ σ c))
  have hlift : ∀ c, ∃ ψ : Δ[n + 1] ⟶ E, (∀ j hj, stdSimplex.δ j ≫ ψ = g c j hj) ∧
      ψ ≫ π = yonedaEquiv.symm (h.app _ (Pmk φ σ c)) :=
    fun c => (hg c).exists_lift π _ (hcomm c)
  choose L hL1 hL2 using hlift
  let z : (M φ π h) _⦋n + 1⦌ := ⟨(σ, fun c => yonedaEquiv (L c)), fun c => by
    dsimp only
    rw [← SSet.yonedaEquiv_comp, hL2, Equiv.apply_symm_apply]⟩
  refine ⟨yonedaEquiv.symm z, fun j hj => ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    apply Subtype.ext
    refine Prod.ext (hx j hj).symm ?_
    funext c
    rw [M_δ_snd]
    change E.δ j (yonedaEquiv (L (c - β j))) = (x j hj).1.2 c
    rw [← yonedaEquiv_δ_comp, hL1 _ j hj, Equiv.apply_symm_apply]
    simp only [β, sub_add_cancel]
  · rw [yonedaEquiv_symm_comp]
    exact yonedaEquiv.injective (by simp only [Equiv.apply_symm_apply]; rfl)

/-- A section of `M` over `B` gives a map `P ⟶ E` over `Y`. -/
def ofSection (v : B ⟶ M φ π h) (hv : v ≫ Mpr φ π h = 𝟙 B) : P φ ⟶ E where
  app n := ↾fun x => (v.app n x.1).1.2 x.2.down
  naturality m n θ := by
    ext x
    have h1 : (v.app m x.1).1.1 = x.1 := congrArg (fun g => g.app m x.1) hv
    change (v.app n (B.map θ x.1)).1.2 (x.2.down + coc φ x.1 0 (θ.unop.toOrderHom 0)) =
      E.map θ ((v.app m x.1).1.2 x.2.down)
    rw [NatTrans.naturality_apply]
    change E.map θ ((v.app m x.1).1.2 (x.2.down + coc φ x.1 0 (θ.unop.toOrderHom 0) -
      coc φ (v.app m x.1).1.1 0 (θ.unop.toOrderHom 0))) = _
    rw [h1, add_sub_cancel_right]

lemma ofSection_app {n : SimplexCategoryᵒᵖ} (v : B ⟶ M φ π h) (hv : v ≫ Mpr φ π h = 𝟙 B)
    (x : (P φ).obj n) : (ofSection φ π h v hv).app n x = (v.app n x.1).1.2 x.2.down := rfl

lemma ofSection_comp (v : B ⟶ M φ π h) (hv : v ≫ Mpr φ π h = 𝟙 B) :
    ofSection φ π h v hv ≫ π = h := by
  ext n x
  have h1 : (v.app n x.1).1.1 = x.1 := congrArg (fun g => g.app n x.1) hv
  change π.app n ((v.app n x.1).1.2 x.2.down) = h.app n x
  rw [M_app_eq, h1]; rfl

end Twisted

/-! ### Lifting edges along a Kan fibration, over a prescribed edge -/

section EdgeLift

variable {E Y : SSet.{u}} (π : E ⟶ Y) [Fibration π]

lemma lift_edge_src (e : E _⦋0⦌) (β : Y _⦋1⦌) (hβ : Y.δ 1 β = π.app _ e) :
    ∃ x : E _⦋1⦌, π.app _ x = β ∧ E.δ 1 x = e := by
  have hf : horn.IsCompatible (i := (0 : Fin 2))
      (fun (_ : Fin 2) _ => (yonedaEquiv.symm e : Δ[0] ⟶ E)) := trivial
  obtain ⟨ψ, hψ, hψp⟩ := hf.exists_lift π (yonedaEquiv.symm β) (fun j hj => by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hβ])
  refine ⟨yonedaEquiv ψ, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hψp, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_δ_comp, hψ 1 (by decide), Equiv.apply_symm_apply]

lemma lift_edge_tgt (e : E _⦋0⦌) (β : Y _⦋1⦌) (hβ : Y.δ 0 β = π.app _ e) :
    ∃ x : E _⦋1⦌, π.app _ x = β ∧ E.δ 0 x = e := by
  have hf : horn.IsCompatible (i := (1 : Fin 2))
      (fun (_ : Fin 2) _ => (yonedaEquiv.symm e : Δ[0] ⟶ E)) := trivial
  obtain ⟨ψ, hψ, hψp⟩ := hf.exists_lift π (yonedaEquiv.symm β) (fun j hj => by
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hβ])
  refine ⟨yonedaEquiv ψ, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hψp, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_δ_comp, hψ 0 (by decide), Equiv.apply_symm_apply]

/-- A lift of `β` starting at `e`. -/
noncomputable def edgeSrc (e : E _⦋0⦌) (β : Y _⦋1⦌) (hβ : Y.δ 1 β = π.app _ e) : E _⦋1⦌ :=
  (lift_edge_src π e β hβ).choose

lemma edgeSrc_spec (e : E _⦋0⦌) (β : Y _⦋1⦌) (hβ : Y.δ 1 β = π.app _ e) :
    π.app _ (edgeSrc π e β hβ) = β ∧ E.δ 1 (edgeSrc π e β hβ) = e :=
  (lift_edge_src π e β hβ).choose_spec

/-- A lift of `β` ending at `e`. -/
noncomputable def edgeTgt (e : E _⦋0⦌) (β : Y _⦋1⦌) (hβ : Y.δ 0 β = π.app _ e) : E _⦋1⦌ :=
  (lift_edge_tgt π e β hβ).choose

lemma edgeTgt_spec (e : E _⦋0⦌) (β : Y _⦋1⦌) (hβ : Y.δ 0 β = π.app _ e) :
    π.app _ (edgeTgt π e β hβ) = β ∧ E.δ 0 (edgeTgt π e β hβ) = e :=
  (lift_edge_tgt π e β hβ).choose_spec

end EdgeLift

/-! ### Sections over the circle: walking along the fiber `ℤ` -/

section Walk

variable {E Y : SSet.{u}} (π : E ⟶ Y) [Fibration π] (h : P φ ⟶ Y)
  (σℓ : B _⦋1⦌) (b₀ : B _⦋0⦌) (hσ1 : B.δ 1 σℓ = b₀) (hσ0 : B.δ 0 σℓ = b₀)
  (hcoc : coc φ σℓ 0 1 = 1) (e₀ : E _⦋0⦌) (he₀ : π.app _ e₀ = h.app _ (Pmk φ b₀ 0))

omit [Fibration π] in
lemma π_δ {n : ℕ} (i : Fin (n + 2)) (x : E _⦋n + 1⦌) :
    π.app _ (E.δ i x) = Y.δ i (π.app _ x) :=
  NatTrans.naturality_apply π (SimplexCategory.δ i).op x

lemma h_δ {n : ℕ} (i : Fin (n + 2)) (σ : B _⦋n + 1⦌) (c : ℤ) :
    Y.δ i (h.app _ (Pmk φ σ c)) = h.app _ (Pmk φ (B.δ i σ) (c + coc φ σ 0 (i.succAbove 0))) :=
  (NatTrans.naturality_apply h (SimplexCategory.δ i).op (Pmk φ σ c)).symm

include hσ1 in
lemma src_ok (c : ℤ) : Y.δ 1 (h.app _ (Pmk φ σℓ c)) = h.app _ (Pmk φ b₀ c) := by
  rw [h_δ, hσ1]
  congr 3
  change c + coc φ σℓ 0 0 = c
  rw [coc_self, add_zero]

include hσ0 hcoc in
lemma tgt_ok (c : ℤ) : Y.δ 0 (h.app _ (Pmk φ σℓ c)) = h.app _ (Pmk φ b₀ (c + 1)) := by
  rw [h_δ, hσ0]
  congr 3

/-- Walking forward along the fiber. -/
noncomputable def posV : ∀ n : ℕ, {y : E _⦋0⦌ // π.app _ y = h.app _ (Pmk φ b₀ n)}
  | 0 => ⟨e₀, by simpa using he₀⟩
  | n + 1 => ⟨E.δ 0 (edgeSrc π (posV n).1 (h.app _ (Pmk φ σℓ n))
      (by rw [src_ok φ h σℓ b₀ hσ1, (posV n).2])), by
    rw [π_δ, (edgeSrc_spec π _ _ _).1, tgt_ok φ h σℓ b₀ hσ0 hcoc]
    push_cast
    rfl⟩

/-- Walking backward along the fiber. -/
noncomputable def negV : ∀ n : ℕ, {y : E _⦋0⦌ // π.app _ y = h.app _ (Pmk φ b₀ (-(n : ℤ)))}
  | 0 => ⟨e₀, by simpa using he₀⟩
  | n + 1 => ⟨E.δ 1 (edgeTgt π (negV n).1 (h.app _ (Pmk φ σℓ (-(n : ℤ) - 1)))
      (by rw [tgt_ok φ h σℓ b₀ hσ0 hcoc, (negV n).2, sub_add_cancel])), by
    rw [π_δ, (edgeTgt_spec π _ _ _).1, src_ok φ h σℓ b₀ hσ1]
    congr 3
    push_cast
    omega⟩

lemma posV_ok (n : ℕ) : Y.δ 1 (h.app _ (Pmk φ σℓ n)) =
    π.app _ (posV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n).1 := by
  rw [src_ok φ h σℓ b₀ hσ1, (posV _ _ _ _ _ _ _ _ _ _ n).2]

lemma negV_ok (n : ℕ) : Y.δ 0 (h.app _ (Pmk φ σℓ (-(n : ℤ) - 1))) =
    π.app _ (negV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n).1 := by
  rw [tgt_ok φ h σℓ b₀ hσ0 hcoc, (negV _ _ _ _ _ _ _ _ _ _ n).2, sub_add_cancel]

/-- The vertices of the walk. -/
noncomputable def walkV : ℤ → E _⦋0⦌
  | Int.ofNat n => (posV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n).1
  | Int.negSucc n => (negV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ (n + 1)).1

/-- The edges of the walk. -/
noncomputable def walkE : ℤ → E _⦋1⦌
  | Int.ofNat n => edgeSrc π (posV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n).1
      (h.app _ (Pmk φ σℓ n)) (posV_ok φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n)
  | Int.negSucc n => edgeTgt π (negV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n).1
      (h.app _ (Pmk φ σℓ (-(n : ℤ) - 1))) (negV_ok φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n)

lemma walkV_zero : walkV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ 0 = e₀ := rfl

lemma π_walkV (c : ℤ) :
    π.app _ (walkV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ c) = h.app _ (Pmk φ b₀ c) := by
  cases c with
  | ofNat n => exact (posV _ _ _ _ _ _ _ _ _ _ n).2
  | negSucc n =>
    rw [Int.negSucc_eq]
    exact ((negV _ _ _ _ _ _ _ _ _ _ (n + 1)).2).trans (by congr 3)

lemma π_walkE (c : ℤ) :
    π.app _ (walkE φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ c) = h.app _ (Pmk φ σℓ c) := by
  cases c with
  | ofNat n => exact (edgeSrc_spec π _ _ (posV_ok φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n)).1
  | negSucc n =>
    exact (edgeTgt_spec π _ _ (negV_ok φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n)).1.trans
      (by rw [Int.negSucc_eq]; congr 3; omega)

lemma δ₁_walkE (c : ℤ) :
    E.δ 1 (walkE φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ c) = walkV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ c := by
  cases c with
  | ofNat n => exact (edgeSrc_spec π _ _ (posV_ok φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n)).2
  | negSucc n => rfl

lemma δ₀_walkE (c : ℤ) :
    E.δ 0 (walkE φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ c) =
      walkV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ (c + 1) := by
  cases c with
  | ofNat n => rfl
  | negSucc n =>
    exact (edgeTgt_spec π _ _ (negV_ok φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ n)).2.trans
      (by cases n <;> rfl)

/-- The vertex of `M` over `b₀` given by the walk. -/
noncomputable def walkVM : (M φ π h) _⦋0⦌ :=
  ⟨(b₀, walkV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀), π_walkV φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀⟩

/-- The edge of `M` over `σℓ` given by the walk. -/
noncomputable def walkEM : (M φ π h) _⦋1⦌ :=
  ⟨(σℓ, walkE φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀), π_walkE φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀⟩

lemma δ_walkEM (i : Fin 2) :
    (M φ π h).δ i (walkEM φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀) =
      walkVM φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ := by
  apply Subtype.ext
  fin_cases i
  · refine Prod.ext hσ0 ?_
    funext c
    rw [M_δ_snd]
    change E.δ 0 (walkE φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ (c - coc φ σℓ 0 1)) = _
    rw [hcoc, δ₀_walkE, sub_add_cancel]
    rfl
  · refine Prod.ext hσ1 ?_
    funext c
    rw [M_δ_snd]
    change E.δ 1 (walkE φ π h σℓ b₀ hσ1 hσ0 hcoc e₀ he₀ (c - coc φ σℓ 0 0)) = _
    rw [coc_self, sub_zero, δ₁_walkE]
    rfl

end Walk

/-! ### The basepoint of the cover is an anodyne extension -/

section Basepoint

variable (j : circle.{u} ⟶ B)

/-- The image of the loop. -/
noncomputable abbrev loopσ : B _⦋1⦌ := yonedaEquiv (circle.loop ≫ j)

/-- The image of the base point. -/
noncomputable abbrev baseσ : B _⦋0⦌ := yonedaEquiv (circle.base ≫ j)

lemma δ_loopσ (i : Fin 2) : B.δ i (loopσ j) = baseσ j := by
  rw [← yonedaEquiv_δ_comp, ← Category.assoc, circle.δ_loop]

/-- The base point `(b₀, 0)` of the cover. -/
noncomputable abbrev basePt : Δ[0] ⟶ P φ := yonedaEquiv.symm (Pmk φ (baseσ j) 0)

instance : Mono (basePt φ j) := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- **The base point of the cover is anodyne**, provided `j : circle ⟶ B` is anodyne and the loop
has winding number one under `φ`. The proof walks along the fiber `ℤ` over the circle (a section of
the twisted mapping object `M` over the circle) and then extends along `j`. -/
theorem anodyne_basePt (hj : anodyneExtensions j) (hcoc : coc φ (loopσ j) 0 1 = 1) :
    anodyneExtensions (basePt φ j) := by
  intro E Y π hπ
  rw [← HomotopicalAlgebra.fibration_iff] at hπ
  refine ⟨fun {t b} sq => ?_⟩
  have he₀ : π.app _ (yonedaEquiv t) = b.app _ (Pmk φ (baseσ j) 0) := by
    have := congrArg yonedaEquiv sq.w
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this
  let vM := walkVM φ π b (loopσ j) (baseσ j) (δ_loopσ j 1) (δ_loopσ j 0) hcoc (yonedaEquiv t) he₀
  let eM := walkEM φ π b (loopσ j) (baseσ j) (δ_loopσ j 1) (δ_loopσ j 0) hcoc (yonedaEquiv t) he₀
  let v : circle.{u} ⟶ M φ π b := pushout.desc (yonedaEquiv.symm eM) (yonedaEquiv.symm vM) (by
    apply SSet.boundary.hom_ext
    intro i
    rw [← Category.assoc, SSet.boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
      ← Category.assoc, show SSet.boundary.ι i ≫ toPt _ = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    exact congrArg _ (δ_walkEM φ π b _ _ _ _ hcoc _ he₀ i))
  have hloop : circle.loop ≫ v = yonedaEquiv.symm eM := pushout.inl_desc _ _ _
  have hbase : circle.base ≫ v = yonedaEquiv.symm vM := pushout.inr_desc _ _ _
  have hv : v ≫ Mpr φ π b = j ≫ 𝟙 B := by
    rw [Category.comp_id]
    apply pushout.hom_ext
    · change circle.loop ≫ v ≫ _ = circle.loop ≫ j
      rw [← Category.assoc, hloop, yonedaEquiv_symm_comp]
      exact yonedaEquiv.symm_apply_apply _
    · change circle.base ≫ v ≫ _ = circle.base ≫ j
      rw [← Category.assoc, hbase, yonedaEquiv_symm_comp]
      exact yonedaEquiv.symm_apply_apply _
  have sq₂ : CommSq v j (Mpr φ π b) (𝟙 B) := ⟨hv⟩
  have := hj _ ((HomotopicalAlgebra.fibration_iff _).1 (fibration_Mpr φ π b))
  have hu := sq₂.fac_right
  have key : (sq₂.lift.app _ (baseσ j)) = vM := by
    have e : yonedaEquiv (circle.base ≫ j ≫ sq₂.lift) = yonedaEquiv (circle.base ≫ v) := by
      rw [sq₂.fac_left]
    rw [hbase, Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp] at e
    exact e
  refine ⟨⟨{ l := ofSection φ π b sq₂.lift hu, fac_left := ?_, fac_right := ofSection_comp _ _ _ _ _ }⟩⟩
  rw [yonedaEquiv_symm_comp, ← yonedaEquiv.symm_apply_apply t]
  congr 1
  rw [ofSection_app]
  change (sq₂.lift.app _ (baseσ j)).1.2 0 = _
  rw [key]
  rfl

/-- **The cover is contractible.** -/
theorem isContractibleKan_P [KanComplex B] (hj : anodyneExtensions j)
    (hcoc : coc φ (loopσ j) 0 1 = 1) : IsContractibleKan (P φ) := by
  have := kanComplex_P φ
  exact isContractibleKan_of_anodyne (basePt φ j) (anodyne_basePt φ j hj hcoc)
    (weaklyContractible_stdSimplex 0)

end Basepoint

/-! ### Lifting spheres of dimension at least two to the cover -/

section Spheres

lemma exists_third {k : ℕ} (x y : Fin (k + 4)) : ∃ r : Fin (k + 4), r ≠ 0 ∧ r ≠ x ∧ r ≠ y := by
  by_contra hc
  push Not at hc
  have h1 := hc ⟨1, by omega⟩
  have h2 := hc ⟨2, by omega⟩
  have h3 := hc ⟨3, by omega⟩
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at h1 h2 h3
  omega

/-- **Cocycles on all faces of `∂Δ[k + 3]` glue.** A compatible family of integer cocycles on all
the codimension-one faces of `Δ[k + 3]` is the restriction of a cocycle on `Δ[k + 3]`. -/
lemma glue_boundary {k : ℕ} (a : Fin (k + 4) → C (k + 3))
    (hall : ∀ (j l : Fin (k + 4)) (hjl : j < l) (p q : Fin (k + 2)),
      (a j).1 ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove p)
          ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove q) =
        (a l).1 ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove p)
          ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove q)) :
    ∃ A : C (k + 4), ∀ (j : Fin (k + 4)) (p q : Fin (k + 3)),
      A.1 (j.succAbove p) (j.succAbove q) = (a j).1 p q := by
  obtain ⟨A, hA⟩ := glue (m := k + 1) (i := 0) (fun j _ => a j)
    (fun j l _ _ hjl p q => hall j l hjl p q)
  refine ⟨A, fun j p q => ?_⟩
  by_cases hj : j = 0
  · subst hj
    set x := (0 : Fin (k + 4)).succAbove p
    set y := (0 : Fin (k + 4)).succAbove q
    have hx : x ≠ 0 := Fin.succAbove_ne _ _
    have hy : y ≠ 0 := Fin.succAbove_ne _ _
    obtain ⟨r, hr0, hrx, hry⟩ := exists_third x y
    have e1 : A.1 x y = (a r).1 (pos r x hrx.symm) (pos r y hry.symm) := by
      rw [← hA r hr0, succAbove_pos, succAbove_pos]
    have e2 := indep (m := k + 1) (i := other 0 r) (fun j _ => a j)
      (fun j l _ _ hjl p q => hall j l hjl p q) r 0 (other_ne_right 0 r).symm
      (other_ne_left 0 r).symm x y hrx.symm hx hry.symm hy
    rw [e1, e2, pos_succAbove, pos_succAbove]
  · exact hA j hj p q

variable (hP : IsContractibleKan (P φ))

include hP in
/-- **Spheres of dimension `≥ 2` bound.** If the cover `P` of a Kan complex `B` is contractible,
every map `∂Δ[k + 3] ⟶ B` extends to `Δ[k + 3]`: lift it to `P` (possible because integer cocycles
on `∂Δ[k + 3]` glue), extend in `P`, and project. -/
theorem extends_of_isContractibleKan_P {k : ℕ} (s : (∂Δ[k + 3] : SSet.{u}) ⟶ B) :
    ∃ τ : Δ[k + 3] ⟶ B, ∂Δ[k + 3].ι ≫ τ = s := by
  let σ : Fin (k + 4) → B _⦋k + 2⦌ := fun j => yonedaEquiv (SSet.boundary.ι j ≫ s)
  have hσ : ∀ (j l : Fin (k + 4)) (hjl : j < l),
      B.δ (l.pred (Fin.ne_zero_of_lt hjl)) (σ j) =
        B.δ (j.castPred (Fin.ne_last_of_lt hjl)) (σ l) := by
    intro j l hjl
    simp only [σ]
    rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp]
    exact congrArg _ (boundary.isCompatible_of_hom s j l hjl)
  obtain ⟨A, hA⟩ := glue_boundary (k := k) (fun j => (φ.app _ (σ j)).down) (by
    intro j l hjl p q
    have h1 := coc_δ φ (σ j) (l.pred (Fin.ne_zero_of_lt hjl)) p q
    have h2 := coc_δ φ (σ l) (j.castPred (Fin.ne_last_of_lt hjl)) p q
    rw [hσ j l hjl] at h1
    exact h1.symm.trans h2)
  have hcoc : ∀ (j : Fin (k + 4)) (p q : Fin (k + 3)),
      coc φ (σ j) p q = A.1 (j.succAbove p) (j.succAbove q) := fun j p q => (hA j p q).symm
  let F : Fin (k + 4) → (Δ[k + 2] ⟶ P φ) := fun j =>
    yonedaEquiv.symm (Pmk φ (σ j) (A.1 0 (j.succAbove 0)))
  have hF : boundary.IsCompatible F := by
    rw [boundary.isCompatible_iff]
    intro j l hjl
    simp only [F, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    refine Prod.ext (hσ j l hjl) (ULift.ext ?_)
    rw [P_δ_snd, P_δ_snd]
    change A.1 0 (j.succAbove 0) + coc φ (σ j) 0 _ = A.1 0 (l.succAbove 0) + coc φ (σ l) 0 _
    rw [hcoc, hcoc, succAbove_succAbove j l hjl]
    have h1 := A.2 0 (j.succAbove 0) (l.succAbove ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove 0))
    have h2 := A.2 0 (l.succAbove 0) (l.succAbove ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove 0))
    omega
  obtain ⟨ρ, hρ⟩ := (isContractibleKan_iff_forall_extends.1 hP) (k + 3) hF.desc
  refine ⟨ρ ≫ pr φ, SSet.boundary.hom_ext fun j => ?_⟩
  rw [← Category.assoc, ← Category.assoc, Category.assoc (SSet.boundary.ι j), hρ,
    boundary.IsCompatible.ι_desc]
  simp only [F, yonedaEquiv_symm_comp, pr_app, σ, Equiv.symm_apply_apply]

end Spheres

end Cover

/-- **Higher spheres in `BZ` bound.** Every map `∂Δ[k + 3] ⟶ BZ` extends to `Δ[k + 3]`, so the
higher homotopy classes of `BZ` are trivial (`subsingleton_homotopyClasses_BZ`). -/
theorem BZ_extends {k : ℕ} (s : (∂Δ[k + 3] : SSet.{u}) ⟶ BZ.{u}) :
    ∃ τ : Δ[k + 3] ⟶ BZ.{u}, ∂Δ[k + 3].ι ≫ τ = s := by
  let σ : Fin (k + 4) → BZ.{u} _⦋k + 2⦌ := fun j => yonedaEquiv (SSet.boundary.ι j ≫ s)
  have hσ : ∀ (j l : Fin (k + 4)) (hjl : j < l),
      BZ.δ (l.pred (Fin.ne_zero_of_lt hjl)) (σ j) =
        BZ.δ (j.castPred (Fin.ne_last_of_lt hjl)) (σ l) := by
    intro j l hjl
    simp only [σ]
    rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp]
    exact congrArg _ (boundary.isCompatible_of_hom s j l hjl)
  obtain ⟨A, hA⟩ := Cover.glue_boundary (k := k) (fun j => (σ j).down) (by
    intro j l hjl p q
    exact congrArg (fun x : BZ.{u} _⦋k + 1⦌ => x.down.1 p q) (hσ j l hjl))
  refine ⟨yonedaEquiv.symm (BZ.mk A), SSet.boundary.hom_ext fun j => ?_⟩
  rw [← Category.assoc, SSet.boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
    ← yonedaEquiv.symm_apply_apply (SSet.boundary.ι j ≫ s)]
  congr 1
  exact BZ.ext' fun p q => hA j p q

theorem subsingleton_homotopyClasses_BZ (k : ℕ) (x : BZ.{u} _⦋0⦌) :
    Subsingleton (HomotopyClasses BZ.{u} (k + 2) x) :=
  forall_extends_iff_subsingleton.1 (fun b => BZ_extends b) x

open Cover

/-! ### The circle -/

/-- The comparison `U F circle ⟶ BZ`: the strict extension of `circle.toBZ`. -/
noncomputable def circleCoc : (free circle.{u}).X ⟶ BZ.{u} :=
  (lift (ChosenKan.ofKanComplex BZ.{u}) circle.toBZ).hom

lemma unit_circleCoc : unit circle.{u} ≫ circleCoc = circle.toBZ := unit_lift _ _

/-- The loop has winding number one. -/
lemma coc_loop : coc circleCoc.{u} (loopσ (unit circle.{u})) 0 1 = 1 := by
  unfold coc loopσ
  rw [← SSet.yonedaEquiv_comp, Category.assoc, unit_circleCoc, circle.loop_toBZ,
    Equiv.apply_symm_apply]
  rfl

/-- **The universal cover of `U F circle` is contractible.** -/
theorem isContractibleKan_circleCover : IsContractibleKan (P circleCoc.{u}) :=
  isContractibleKan_P circleCoc (unit circle) (unit_anodyne _) coc_loop

/-- Every map `∂Δ[k + 3] ⟶ U F circle` extends to `Δ[k + 3]`. -/
theorem circle_extends {k : ℕ} (s : (∂Δ[k + 3] : SSet.{u}) ⟶ (free circle.{u}).X) :
    ∃ τ : Δ[k + 3] ⟶ (free circle.{u}).X, ∂Δ[k + 3].ι ≫ τ = s :=
  extends_of_isContractibleKan_P circleCoc isContractibleKan_circleCover s

/-- **All uniform boundaries of dimension `≥ 3` over the circle have strictly natural
fillers.** -/
theorem exists_naturalFiller_circle {k : ℕ} (b : UniformBoundary circle.{u} (k + 3)) :
    ∃ ω, IsNaturalFiller b ω :=
  (exists_naturalFiller_iff b).2 (circle_extends b)

/-- **The circle theorem.** Every uniform `3`-boundary over the simplicial circle admits a strictly
natural filler. -/
theorem forall_exists_naturalFiller_circle_three :
    ∀ b : UniformBoundary circle.{u} 3, ∃ ω, IsNaturalFiller b ω :=
  fun b => exists_naturalFiller_circle (k := 0) b

/-- The higher homotopy classes of the free Kan replacement of the circle vanish:
`HomotopyClasses (U F circle) (k + 2) x` is trivial at every vertex `x` of the circle. -/
theorem subsingleton_homotopyClasses_circle (k : ℕ) (a : circle.{u} _⦋0⦌) :
    Subsingleton (HomotopyClasses (free circle.{u}).X (k + 2) ((unit _).app _ a)) :=
  forall_exists_naturalFiller_iff_homotopyClasses_unit.1
    (fun b => exists_naturalFiller_circle (k := k) b) a

/-- In particular `π₂` vanishes, i.e. the right-hand side of
`forall_exists_naturalFiller_circle_three_iff` holds. -/
theorem subsingleton_homotopyClasses_two_circle (a : circle.{u} _⦋0⦌) :
    Subsingleton (HomotopyClasses (free circle.{u}).X 2 ((unit _).app _ a)) :=
  subsingleton_homotopyClasses_circle 0 a

end NaturalCoherence
