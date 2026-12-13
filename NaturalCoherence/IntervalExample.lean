import NaturalCoherence.GeometricExamples
import NaturalCoherence.ChosenKan

/-!
# A concrete composite in the based singular interval

Everything here lives in the based-vertex singular subcomplex `S([0, 1], 0)` of Mathlib's
singular simplicial set `Sing [0, 1] = TopCat.toSSet.obj (TopCat.of unitInterval)`
(`Geometric.basedSingular`). Singular simplices are continuous maps out of Mathlib's
topological simplex `StdSimplex ℝ (Fin (n + 1))`; we write `x₀, x₁, x₂` for the barycentric
weights `w.weights 0, w.weights 1, w.weights 2`.

* The edge `e` is the loop `x₀ x₁` at `0` (`eFun`). It is **not** the degenerate edge
  (`e_ne_degenerate`): it takes the value `1/4` at the midpoint.
* The triangle `σ` is `x₀ x₁ + x₁ x₂ + 2 x₀ x₂` (`tFun`). It has all three vertices at `0`, and
  its faces are computed exactly:
  `d₀ σ = e` (`δ₀_tri`), `d₂ σ = e` (`δ₂_tri`), `d₁ σ = 2 x₀ x₁` (`δ₁_tri`).
  So `σ` fills the `(2, 1)`-horn `(d₀, d₂) = (e, e)` (`hornEE`, `tri_fills`), and the composite it
  chooses, `e ⋆ e := d₁ σ = 2 x₀ x₁` (`ee`), is **different** from `e` (`ee_ne_e`): at the
  midpoint it is `1/2`, while `e` is `1/4`.
* `chosenKan`: a full chosen Kan structure (`ChosenKan`, one chosen filler for every horn
  `Λ[n + 1, i]` of every dimension) on `S([0, 1], 0)` whose chosen filler of `hornEE` is
  exactly `σ` (`chosenKan_fill_hornEE`). All other horns use an arbitrary filler
  (`ChosenKan.ofKanComplex`, from `basedSingular_kanComplex`).
* `chosenKan_composite`: in this structure, the composite `d₁ (fill (e, e))` is `ee ≠ e`.

So in a fixed-filler path structure on an actual geometric Kan complex, the chosen composite of
a nonconstant loop with itself need not be the loop itself, even though `[0, 1]` is contractible.
-/

open CategoryTheory Simplicial SSet TopCat Convexity

noncomputable section

namespace NaturalCoherence

namespace IntervalExample

open Geometric Based

/-- The unit interval as an object of `TopCat`. -/
abbrev Iv : TopCat.{0} := TopCat.of unitInterval

/-- The base point `0`. -/
def o : Iv := (0 : unitInterval)

/-! ### Barycentric weights -/

lemma sum_weights {k : ℕ} (w : StdSimplex ℝ (Fin k)) : ∑ i, w.weights i = 1 := by
  have := w.total
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

lemma weights_two (w : StdSimplex ℝ (Fin 2)) : w.weights 0 + w.weights 1 = 1 := by
  have := sum_weights w
  rwa [Fin.sum_univ_two] at this

lemma weights_three (w : StdSimplex ℝ (Fin 3)) :
    w.weights 0 + w.weights 1 + w.weights 2 = 1 := by
  have := sum_weights w
  rwa [Fin.sum_univ_three] at this

lemma map_weights_succAbove {n : ℕ} (i : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : (StdSimplex.map i.succAbove w).weights (i.succAbove j) = w.weights j :=
  Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

lemma map_weights_self {n : ℕ} (i : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))) :
    (StdSimplex.map i.succAbove w).weights i = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

lemma continuous_w {k : ℕ} (i : Fin k) : Continuous fun w : StdSimplex ℝ (Fin k) => w.weights i :=
  StdSimplex.continuous_weights_apply ℝ i

/-! ### The edge, the triangle and the composite -/

/-- The loop `x₀ x₁`. -/
def eFun (w : StdSimplex ℝ (Fin 2)) : ℝ := w.weights 0 * w.weights 1

/-- The composite `2 x₀ x₁`. -/
def eeFun (w : StdSimplex ℝ (Fin 2)) : ℝ := 2 * (w.weights 0 * w.weights 1)

/-- The triangle `x₀ x₁ + x₁ x₂ + 2 x₀ x₂`. -/
def tFun (w : StdSimplex ℝ (Fin 3)) : ℝ :=
  w.weights 0 * w.weights 1 + w.weights 1 * w.weights 2 + 2 * (w.weights 0 * w.weights 2)

lemma eFun_mem (w : StdSimplex ℝ (Fin 2)) : eFun w ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := w.weights_nonneg 0; have h1 := w.weights_nonneg 1; have hs := weights_two w
  unfold eFun; constructor <;> nlinarith

lemma eeFun_mem (w : StdSimplex ℝ (Fin 2)) : eeFun w ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := w.weights_nonneg 0; have h1 := w.weights_nonneg 1; have hs := weights_two w
  unfold eeFun; constructor <;> nlinarith [sq_nonneg (w.weights 0 - w.weights 1)]

lemma tFun_mem (w : StdSimplex ℝ (Fin 3)) : tFun w ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := w.weights_nonneg 0; have h1 := w.weights_nonneg 1; have h2 := w.weights_nonneg 2
  have hs := weights_three w
  unfold tFun; constructor
  · positivity
  · nlinarith [sq_nonneg (w.weights 0 - w.weights 1), sq_nonneg (w.weights 1 - w.weights 2),
      sq_nonneg (w.weights 0 - w.weights 2), sq_nonneg (w.weights 0 + w.weights 2 - w.weights 1)]

/-- The loop `e` as a continuous map. -/
def eC : C(StdSimplex ℝ (Fin 2), Iv) :=
  ⟨fun w => ⟨eFun w, eFun_mem w⟩, by unfold eFun; fun_prop⟩

/-- The composite `e ⋆ e` as a continuous map. -/
def eeC : C(StdSimplex ℝ (Fin 2), Iv) :=
  ⟨fun w => ⟨eeFun w, eeFun_mem w⟩, by unfold eeFun; fun_prop⟩

/-- The triangle `σ` as a continuous map. -/
def tC : C(StdSimplex ℝ (Fin 3), Iv) :=
  ⟨fun w => ⟨tFun w, tFun_mem w⟩, by unfold tFun; fun_prop⟩


/-! ### The singular simplices and their exact faces -/

/-- The singular `1`-simplex `e`. -/
def eS : (toSSet.obj Iv) _⦋1⦌ := (Iv.toSSetObjEquiv _).symm eC

/-- The singular `1`-simplex `e ⋆ e`. -/
def eeS : (toSSet.obj Iv) _⦋1⦌ := (Iv.toSSetObjEquiv _).symm eeC

/-- The singular `2`-simplex `σ`. -/
def tS : (toSSet.obj Iv) _⦋2⦌ := (Iv.toSSetObjEquiv _).symm tC

lemma tS_face_apply (i : Fin 3) (w : StdSimplex ℝ (Fin 2)) :
    ((Iv.toSSetObjEquiv _ ((toSSet.obj Iv).δ i tS) w : unitInterval) : ℝ) =
      tFun (StdSimplex.map i.succAbove w) := rfl

lemma eS_apply (w : StdSimplex ℝ (Fin 2)) :
    ((Iv.toSSetObjEquiv _ eS w : unitInterval) : ℝ) = eFun w := by
  simp [eS, eC]

lemma eeS_apply (w : StdSimplex ℝ (Fin 2)) :
    ((Iv.toSSetObjEquiv _ eeS w : unitInterval) : ℝ) = eeFun w := by
  simp [eeS, eeC]

lemma ext_one {s t : (toSSet.obj Iv) _⦋1⦌}
    (h : ∀ w, ((Iv.toSSetObjEquiv _ s w : unitInterval) : ℝ) = (Iv.toSSetObjEquiv _ t w : ℝ)) :
    s = t := by
  apply (Iv.toSSetObjEquiv _).injective
  ext w
  exact h w

/-- `d₀ σ = e`. -/
theorem δ₀_tri : (toSSet.obj Iv).δ 0 tS = eS := by
  refine ext_one fun w => ?_
  rw [tS_face_apply, eS_apply]
  have a0 : (StdSimplex.map (Fin.succAbove (0 : Fin 3)) w).weights 0 = 0 := map_weights_self _ _
  have a1 : (StdSimplex.map (Fin.succAbove (0 : Fin 3)) w).weights 1 = w.weights 0 :=
    map_weights_succAbove (0 : Fin 3) w 0
  have a2 : (StdSimplex.map (Fin.succAbove (0 : Fin 3)) w).weights 2 = w.weights 1 :=
    map_weights_succAbove (0 : Fin 3) w 1
  simp only [tFun, eFun, a0, a1, a2]
  ring

/-- `d₂ σ = e`. -/
theorem δ₂_tri : (toSSet.obj Iv).δ 2 tS = eS := by
  refine ext_one fun w => ?_
  rw [tS_face_apply, eS_apply]
  have a0 : (StdSimplex.map (Fin.succAbove (2 : Fin 3)) w).weights 0 = w.weights 0 :=
    map_weights_succAbove (2 : Fin 3) w 0
  have a1 : (StdSimplex.map (Fin.succAbove (2 : Fin 3)) w).weights 1 = w.weights 1 :=
    map_weights_succAbove (2 : Fin 3) w 1
  have a2 : (StdSimplex.map (Fin.succAbove (2 : Fin 3)) w).weights 2 = 0 := map_weights_self _ _
  simp only [tFun, eFun, a0, a1, a2]
  ring

/-- `d₁ σ = e ⋆ e = 2 x₀ x₁`. -/
theorem δ₁_tri : (toSSet.obj Iv).δ 1 tS = eeS := by
  refine ext_one fun w => ?_
  rw [tS_face_apply, eeS_apply]
  have a0 : (StdSimplex.map (Fin.succAbove (1 : Fin 3)) w).weights 0 = w.weights 0 :=
    map_weights_succAbove (1 : Fin 3) w 0
  have a1 : (StdSimplex.map (Fin.succAbove (1 : Fin 3)) w).weights 1 = 0 := map_weights_self _ _
  have a2 : (StdSimplex.map (Fin.succAbove (1 : Fin 3)) w).weights 2 = w.weights 1 :=
    map_weights_succAbove (1 : Fin 3) w 1
  simp only [tFun, eeFun, a0, a1, a2]
  ring

/-- The barycentre of the `1`-simplex. -/
def mid : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

lemma mid_weights (i : Fin 2) : mid.weights i = 1 / 2 := by
  fin_cases i <;> simp [mid, StdSimplex.duple]

lemma eFun_mid : eFun mid = 1 / 4 := by
  simp only [eFun, mid_weights]; norm_num

lemma eeFun_mid : eeFun mid = 1 / 2 := by
  simp only [eeFun, mid_weights]; norm_num

/-- **The chosen composite is not the loop**: `e ⋆ e ≠ e` as singular `1`-simplices. -/
theorem eeS_ne_eS : eeS ≠ eS := by
  intro h
  have h1 := eeS_apply mid
  rw [h, eS_apply, eFun_mid, eeFun_mid] at h1
  norm_num at h1

/-! ### The simplices in the based subcomplex `S([0, 1], 0)` -/

/-- The based singular interval `S([0, 1], 0)`. -/
abbrev SI : SSet.{0} := basedSingular Iv o

lemma toSSetObjEquiv_pt_apply {n : ℕ} (z : StdSimplex ℝ (Fin (n + 1))) (x : Iv) :
    Iv.toSSetObjEquiv _ ((toSSet.obj Iv).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (pt x)) z =
      x := rfl

/-- A singular simplex all of whose vertices are at `0` lies in `S([0, 1], 0)`. -/
lemma mem_SI {n : ℕ} (s : (toSSet.obj Iv) _⦋n⦌)
    (h : ∀ j : Fin (n + 1), Iv.toSSetObjEquiv _ s (StdSimplex.single j) = o) :
    s ∈ (basedSubcomplex (pt o)).obj (Opposite.op ⦋n⦌) := by
  intro j
  apply toSSetObj₀Equiv.injective
  rw [pt, Equiv.apply_symm_apply, toSSetObj₀Equiv_apply]
  change Iv.toSSetObjEquiv _ s (StdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) default) = o
  rw [Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) (.single 0), StdSimplex.map_single]
  exact h j

lemma eS_vertex (j : Fin 2) : Iv.toSSetObjEquiv _ eS (StdSimplex.single j) = o := by
  apply Subtype.ext
  rw [eS_apply]
  fin_cases j <;> simp [eFun, StdSimplex.single, o]

lemma eeS_vertex (j : Fin 2) : Iv.toSSetObjEquiv _ eeS (StdSimplex.single j) = o := by
  apply Subtype.ext
  rw [eeS_apply]
  fin_cases j <;> simp [eeFun, StdSimplex.single, o]

lemma tS_vertex (j : Fin 3) : Iv.toSSetObjEquiv _ tS (StdSimplex.single j) = o := by
  apply Subtype.ext
  change tFun _ = _
  fin_cases j <;> simp [tFun, StdSimplex.single, o]

/-- The nonconstant loop `e` in `S([0, 1], 0)`. -/
def eB : SI _⦋1⦌ := ⟨eS, mem_SI eS eS_vertex⟩

/-- The composite `e ⋆ e` in `S([0, 1], 0)`. -/
def eeB : SI _⦋1⦌ := ⟨eeS, mem_SI eeS eeS_vertex⟩

/-- The triangle `σ` in `S([0, 1], 0)`. -/
def tB : SI _⦋2⦌ := ⟨tS, mem_SI tS tS_vertex⟩

theorem δ₀_tB : SI.δ 0 tB = eB := Subtype.ext δ₀_tri

theorem δ₂_tB : SI.δ 2 tB = eB := Subtype.ext δ₂_tri

theorem δ₁_tB : SI.δ 1 tB = eeB := Subtype.ext δ₁_tri

/-- **`e ⋆ e ≠ e`** in `S([0, 1], 0)`. -/
theorem eeB_ne_eB : eeB ≠ eB := fun h => eeS_ne_eS (congrArg Subtype.val h)

/-- **`e` is nonconstant**: it is not the degenerate edge at the unique vertex. -/
theorem eB_ne_degenerate : eB ≠ SI.σ 0 default := by
  intro h
  have h1 := eS_apply mid
  have h2 : ((Iv.toSSetObjEquiv _ (SI.σ 0 default).1 mid : unitInterval) : ℝ) = 0 := rfl
  rw [← h] at h2
  change ((Iv.toSSetObjEquiv _ eS mid : unitInterval) : ℝ) = 0 at h2
  rw [h1, eFun_mid] at h2
  norm_num at h2

/-! ### The horn `(e, e)` and its chosen filler -/

/-- The triangle as a map `Δ[2] ⟶ S([0, 1], 0)`. -/
def triMap : Δ[2] ⟶ SI := SSet.yonedaEquiv.symm tB

/-- The `(2, 1)`-horn with `d₀ = d₂ = e`, read off from `σ`. -/
def hornEE : (Λ[2, 1] : SSet.{0}) ⟶ SI := Λ[2, 1].ι ≫ triMap

lemma hornEE_face₀ :
    horn.ι (1 : Fin 3) 0 (by decide) ≫ hornEE = SSet.yonedaEquiv.symm eB := by
  rw [hornEE, horn.ι_ι_assoc, triMap, stdSimplex.δ_comp_yonedaEquiv_symm, δ₀_tB]

lemma hornEE_face₂ :
    horn.ι (1 : Fin 3) 2 (by decide) ≫ hornEE = SSet.yonedaEquiv.symm eB := by
  rw [hornEE, horn.ι_ι_assoc, triMap, stdSimplex.δ_comp_yonedaEquiv_symm, δ₂_tB]

/-- `σ` fills the horn `(e, e)`. -/
theorem tri_fills : Λ[2, 1].ι ≫ triMap = hornEE := rfl

/-- The composite chosen by `σ`. -/
theorem tri_composite : stdSimplex.δ 1 ≫ triMap = SSet.yonedaEquiv.symm eeB := by
  rw [triMap, stdSimplex.δ_comp_yonedaEquiv_symm, δ₁_tB]

/-! ### Extending the choice to a full chosen Kan structure -/

section Override

/-- Override the filler of a single `(2, 1)`-horn `h₀` of a chosen Kan complex by a given filler
`τ`; every other horn keeps its old filler. -/
def overrideFill (K : ChosenKan.{0}) (h₀ : (Λ[2, 1] : SSet.{0}) ⟶ K.X) (τ : Δ[2] ⟶ K.X) :
    ∀ {n : ℕ} {i : Fin (n + 2)}, ((Λ[n + 1, i] : SSet.{0}) ⟶ K.X) → (Δ[n + 1] ⟶ K.X) :=
  fun {n} {i} h => match n, i, h with
  | 1, ⟨1, _⟩, h => by classical exact if h = h₀ then τ else K.fill h
  | _, _, h => K.fill h

/-- The overridden chosen Kan complex. -/
def overrideKan (K : ChosenKan.{0}) (h₀ : (Λ[2, 1] : SSet.{0}) ⟶ K.X) (τ : Δ[2] ⟶ K.X)
    (hτ : Λ[2, 1].ι ≫ τ = h₀) : ChosenKan.{0} where
  X := K.X
  fill h := overrideFill K h₀ τ h
  fill_spec {n i} h := by
    match n, i, h with
    | 1, ⟨1, _⟩, h =>
      simp only [overrideFill]
      split_ifs with e
      · subst e; exact hτ
      · exact K.fill_spec h
    | 0, _, h => exact K.fill_spec h
    | 1, ⟨0, _⟩, h => exact K.fill_spec h
    | 1, ⟨2, _⟩, h => exact K.fill_spec h
    | n + 2, _, h => exact K.fill_spec h

@[simp] lemma overrideKan_X (K : ChosenKan.{0}) (h₀ : (Λ[2, 1] : SSet.{0}) ⟶ K.X)
    (τ : Δ[2] ⟶ K.X) (hτ : Λ[2, 1].ι ≫ τ = h₀) : (overrideKan K h₀ τ hτ).X = K.X := rfl

lemma overrideKan_fill_self (K : ChosenKan.{0}) (h₀ : (Λ[2, 1] : SSet.{0}) ⟶ K.X)
    (τ : Δ[2] ⟶ K.X) (hτ : Λ[2, 1].ι ≫ τ = h₀) : (overrideKan K h₀ τ hτ).fill h₀ = τ := by
  classical
  change (if h₀ = h₀ then τ else K.fill h₀) = τ
  exact ite_eq_left rfl

end Override

/-- **A full chosen Kan structure on `S([0, 1], 0)` extending the choice `σ`**: every horn of
every dimension has a chosen filler, and the chosen filler of the horn `(e, e)` is `σ`. -/
def chosenKan : ChosenKan.{0} :=
  overrideKan (ChosenKan.ofKanComplex SI) hornEE triMap tri_fills

theorem chosenKan_X : chosenKan.X = SI := rfl

/-- The chosen filler of the horn `(e, e)` is exactly the triangle `σ`. -/
theorem chosenKan_fill_hornEE : chosenKan.fill hornEE = triMap :=
  overrideKan_fill_self _ _ _ _

/-- **In this chosen Kan structure, `e ⋆ e := d₁ (fill (e, e))` is `2 x₀ x₁ ≠ e`.** -/
theorem chosenKan_composite :
    stdSimplex.δ 1 ≫ chosenKan.fill hornEE = SSet.yonedaEquiv.symm eeB ∧ eeB ≠ eB ∧
      eB ≠ SI.σ 0 default :=
  ⟨by
    rw [chosenKan_fill_hornEE]
    exact tri_composite, eeB_ne_eB, eB_ne_degenerate⟩

/-! ### The literal filler `x₀ x₂` of the degenerate horn

The triangle `π = x₀ x₂` has `d₀ π = d₂ π = c` (the degenerate edge at `0`) and `d₁ π = e`. A chosen
Kan structure may pick `π` as the filler of the degenerate `(2, 1)`-horn `(c, c)`; then the chosen
composite `c ⋆ c` is the nonconstant edge `e ≠ c`. -/

/-- The triangle `x₀ x₂`. -/
def pFun (w : StdSimplex ℝ (Fin 3)) : ℝ := w.weights 0 * w.weights 2

lemma pFun_mem (w : StdSimplex ℝ (Fin 3)) : pFun w ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := w.weights_nonneg 0; have h1 := w.weights_nonneg 1; have h2 := w.weights_nonneg 2
  have hs := weights_three w
  unfold pFun; constructor <;> nlinarith

/-- The triangle `x₀ x₂` as a continuous map. -/
def pC : C(StdSimplex ℝ (Fin 3), Iv) :=
  ⟨fun w => ⟨pFun w, pFun_mem w⟩, by unfold pFun; fun_prop⟩

/-- The singular `2`-simplex `x₀ x₂`. -/
def pS : (toSSet.obj Iv) _⦋2⦌ := (Iv.toSSetObjEquiv _).symm pC

lemma pS_face_apply (i : Fin 3) (w : StdSimplex ℝ (Fin 2)) :
    ((Iv.toSSetObjEquiv _ ((toSSet.obj Iv).δ i pS) w : unitInterval) : ℝ) =
      pFun (StdSimplex.map i.succAbove w) := rfl

/-- The degenerate edge at `0`. -/
def cB : SI _⦋1⦌ := SI.σ 0 default

lemma cB_apply (w : StdSimplex ℝ (Fin 2)) :
    ((Iv.toSSetObjEquiv _ cB.1 w : unitInterval) : ℝ) = 0 := rfl

lemma pS_vertex (j : Fin 3) : Iv.toSSetObjEquiv _ pS (StdSimplex.single j) = o := by
  apply Subtype.ext
  change pFun _ = _
  fin_cases j <;> simp [pFun, StdSimplex.single, o]

/-- The triangle `x₀ x₂` in `S([0, 1], 0)`. -/
def pB : SI _⦋2⦌ := ⟨pS, mem_SI pS pS_vertex⟩

/-- `d₀ (x₀ x₂) = c`. -/
theorem δ₀_pB : SI.δ 0 pB = cB := by
  apply Subtype.ext
  change (toSSet.obj Iv).δ 0 pS = cB.1
  refine ext_one fun w => ?_
  rw [pS_face_apply, cB_apply]
  have a0 : (StdSimplex.map (Fin.succAbove (0 : Fin 3)) w).weights 0 = 0 := map_weights_self _ _
  simp only [pFun, a0, zero_mul]

/-- `d₂ (x₀ x₂) = c`. -/
theorem δ₂_pB : SI.δ 2 pB = cB := by
  apply Subtype.ext
  change (toSSet.obj Iv).δ 2 pS = cB.1
  refine ext_one fun w => ?_
  rw [pS_face_apply, cB_apply]
  have a2 : (StdSimplex.map (Fin.succAbove (2 : Fin 3)) w).weights 2 = 0 := map_weights_self _ _
  simp only [pFun, a2, mul_zero]

/-- `d₁ (x₀ x₂) = e = x₀ x₁`. -/
theorem δ₁_pB : SI.δ 1 pB = eB := by
  apply Subtype.ext
  change (toSSet.obj Iv).δ 1 pS = eS
  refine ext_one fun w => ?_
  rw [pS_face_apply, eS_apply]
  have a0 : (StdSimplex.map (Fin.succAbove (1 : Fin 3)) w).weights 0 = w.weights 0 :=
    map_weights_succAbove (1 : Fin 3) w 0
  have a2 : (StdSimplex.map (Fin.succAbove (1 : Fin 3)) w).weights 2 = w.weights 1 :=
    map_weights_succAbove (1 : Fin 3) w 1
  simp only [pFun, eFun, a0, a2]

/-- `x₀ x₂` as a map `Δ[2] ⟶ S([0, 1], 0)`. -/
def pMap : Δ[2] ⟶ SI := SSet.yonedaEquiv.symm pB

/-- The composite chosen by `x₀ x₂`. -/
theorem p_composite : stdSimplex.δ 1 ≫ pMap = SSet.yonedaEquiv.symm eB := by
  rw [pMap, stdSimplex.δ_comp_yonedaEquiv_symm, δ₁_pB]

/-- The degenerate `(2, 1)`-horn `(c, c)`, read off from `x₀ x₂`. -/
def hornCC : (Λ[2, 1] : SSet.{0}) ⟶ SI := Λ[2, 1].ι ≫ pMap

lemma hornCC_face₀ :
    horn.ι (1 : Fin 3) 0 (by decide) ≫ hornCC = SSet.yonedaEquiv.symm cB := by
  rw [hornCC, horn.ι_ι_assoc, pMap, stdSimplex.δ_comp_yonedaEquiv_symm, δ₀_pB]

lemma hornCC_face₂ :
    horn.ι (1 : Fin 3) 2 (by decide) ≫ hornCC = SSet.yonedaEquiv.symm cB := by
  rw [hornCC, horn.ι_ι_assoc, pMap, stdSimplex.δ_comp_yonedaEquiv_symm, δ₂_pB]

/-- A full chosen Kan structure on `S([0, 1], 0)` whose filler of `(c, c)` is `x₀ x₂`. -/
def chosenKanP : ChosenKan.{0} :=
  overrideKan (ChosenKan.ofKanComplex SI) hornCC pMap rfl

theorem chosenKanP_fill_hornCC : chosenKanP.fill hornCC = pMap :=
  overrideKan_fill_self _ _ _ _

/-- **With the filler `x₀ x₂`, the composite `c ⋆ c` of the degenerate edge is `e ≠ c`.** -/
theorem chosenKanP_composite :
    stdSimplex.δ 1 ≫ chosenKanP.fill hornCC = SSet.yonedaEquiv.symm eB ∧ eB ≠ cB := by
  refine ⟨?_, eB_ne_degenerate⟩
  rw [chosenKanP_fill_hornCC]
  exact p_composite

end IntervalExample

end NaturalCoherence
