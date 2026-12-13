import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Homotopy.Basic

/-!
# Low-dimensional maps into a sphere are null-homotopic relative to a set

Let `E` be a finite-dimensional real inner product space and `S = sphere (0 : E) 1`. Let `X` be a
compact space with a continuous injection `π : X → V` into a finite-dimensional real normed space
with `finrank V + 1 < finrank E`. Then every continuous map `f : X → S` that is constant (equal to
`t₀`) on a set `B ⊆ X` is homotopic to the constant map `t₀` **relative to `B`**
(`nullHomotopyRel_of_finrank_lt`).

The proof uses only Mathlib, in three steps:

1. **Smoothing** (`exists_differentiable_near`). Stone–Weierstrass
   (`exists_mem_subalgebra_near_continuous_of_separatesPoints`) for the subalgebra of functions
   `F ∘ π` with `F : V → ℝ` differentiable (it separates points because `π` is injective and `V`
   has a separating dual) gives a differentiable `G : V → E` with `‖G (π x) - f x‖ < 1/4`.
2. **Missing a point** (`exists_missed`). The cone `(v, s) ↦ s • G v` is a differentiable map
   `V × ℝ → E` with `finrank (V × ℝ) < finrank E`, so its range has dense complement
   (`Differentiable.dense_compl_range_of_finrank_lt_finrank`, a case of Sard's theorem). A point
   `y` off the cone near `-t₀` gives a point `p = y / ‖y‖` of the sphere, far from `t₀`, that is
   not the direction of any `G v`.
3. **Two homotopies.** Cut the smoothing off near `B` with `ρ = clamp (8 ‖f x - t₀‖ - 1)` and
   normalize: `f ≃ f₁` relative to `B`, where `f₁` misses `p`. Then the stereographic projection
   from `p` (Mathlib's `stereographic`, a homeomorphism `S \ {p} ≃ (ℝ ∙ p)ᗮ`) and the straight
   line to the image of `t₀` give `f₁ ≃ const t₀` relative to `B` (`homotopyRel_const_of_ne`).

No homotopy group of a sphere is assumed or computed.
-/

open Metric Set Module
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace SphereApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### A homotopy relative to a set from a continuous function -/

/-- A continuous `H : I × X → Y` with the right ends, constant in `t` on `S`, is a `HomotopyRel`. -/
def homotopyRelOf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)}
    {S : Set X} (H : I × X → Y) (hH : Continuous H) (h0 : ∀ x, H (0, x) = f₀ x)
    (h1 : ∀ x, H (1, x) = f₁ x) (hS : ∀ t, ∀ x ∈ S, H (t, x) = f₀ x) :
    f₀.HomotopyRel f₁ S where
  toFun := H
  continuous_toFun := hH
  map_zero_left := h0
  map_one_left := h1
  prop' t x hx := hS t x hx

/-! ### Normalization -/

/-- Radial normalization `y ↦ y / ‖y‖`. -/
def nrm (y : E) : E := ‖y‖⁻¹ • y

lemma norm_nrm {y : E} (hy : y ≠ 0) : ‖nrm y‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

lemma nrm_of_norm_eq_one {y : E} (hy : ‖y‖ = 1) : nrm y = y := by
  rw [nrm, hy, inv_one, one_smul]

/-- Normalizing moves a vector by at most its distance to the unit sphere. -/
lemma norm_nrm_sub_self_le {y t : E} (ht : ‖t‖ = 1) : ‖nrm y - y‖ ≤ ‖y - t‖ := by
  by_cases hy : y = 0
  · simp [hy, nrm]
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have : nrm y - y = (‖y‖⁻¹ - 1) • y := by rw [nrm, sub_smul, one_smul]
  rw [this, norm_smul, Real.norm_eq_abs]
  calc |‖y‖⁻¹ - 1| * ‖y‖ = |1 - ‖y‖| := by
        rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, inv_mul_cancel₀ hpos.ne',
          one_mul]
    _ = |‖t‖ - ‖y‖| := by rw [ht]
    _ ≤ ‖t - y‖ := abs_norm_sub_norm_le t y
    _ = ‖y - t‖ := norm_sub_rev t y

lemma norm_nrm_sub_le {y t : E} (ht : ‖t‖ = 1) : ‖nrm y - t‖ ≤ 2 * ‖y - t‖ := by
  calc ‖nrm y - t‖ = ‖(nrm y - y) + (y - t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖nrm y - y‖ + ‖y - t‖ := norm_add_le _ _
    _ ≤ ‖y - t‖ + ‖y - t‖ := by gcongr; exact norm_nrm_sub_self_le ht
    _ = 2 * ‖y - t‖ := by ring

lemma continuousAt_nrm {y : E} (hy : y ≠ 0) : ContinuousAt nrm y :=
  ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hy)).smul continuousAt_id

/-! ### Step 1: smoothing by Stone–Weierstrass -/

section Smoothing

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous real functions on `X` of the form `F ∘ π` with `F` differentiable on `V`. -/
def diffSubalgebra (π : X → V) : Subalgebra ℝ C(X, ℝ) where
  carrier := {h | ∃ F : V → ℝ, Differentiable ℝ F ∧ ∀ x, h x = F (π x)}
  mul_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F * G, hF.mul hG, fun x => by simp [ha, hb]⟩
  add_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F + G, hF.add hG, fun x => by simp [ha, hb]⟩
  algebraMap_mem' r := ⟨fun _ => r, differentiable_const r, fun x => rfl⟩

omit [CompactSpace X] in
lemma diffSubalgebra_separatesPoints (π : X → V) (hπ : Continuous π)
    (hinj : Function.Injective π) : (diffSubalgebra π).SeparatesPoints := by
  intro x y hxy
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) (hinj.ne hxy)
  refine ⟨_, ⟨⟨fun z => ℓ (π z), ℓ.continuous.comp hπ⟩, ⟨ℓ, ℓ.differentiable, fun z => rfl⟩,
    rfl⟩, hℓ⟩

/-- Real-valued approximation by `F ∘ π`, `F` differentiable. -/
lemma exists_differentiable_near_real (π : X → V) (hπ : Continuous π)
    (hinj : Function.Injective π) (h : X → ℝ) (hc : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : V → ℝ, Differentiable ℝ F ∧ ∀ x, |F (π x) - h x| < ε := by
  obtain ⟨⟨g, F, hF, hg⟩, hgε⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (diffSubalgebra π) (diffSubalgebra_separatesPoints π hπ hinj) h hc ε hε
  refine ⟨F, hF, fun x => ?_⟩
  have := hgε x
  simp only [Real.norm_eq_abs] at this
  rwa [← hg x]

variable [FiniteDimensional ℝ E]

/-- **Smoothing.** A continuous `g : X → E` is uniformly within `ε` of `G ∘ π` with `G : V → E`
differentiable. -/
lemma exists_differentiable_near (π : X → V) (hπ : Continuous π) (hinj : Function.Injective π)
    (g : X → E) (hc : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : V → E, Differentiable ℝ G ∧ ∀ x, ‖G (π x) - g x‖ < ε := by
  let b := stdOrthonormalBasis ℝ E
  set d := finrank ℝ E
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hcoord : ∀ i, ∃ F : V → ℝ, Differentiable ℝ F ∧
      ∀ x, |F (π x) - inner ℝ (b i) (g x)| < ε / (d + 1) := fun i =>
    exists_differentiable_near_real π hπ hinj _ (continuous_const.inner hc) (div_pos hε hd)
  choose F hF hFε using hcoord
  refine ⟨fun v => ∑ i, F i v • b i, Differentiable.fun_sum fun i _ => (hF i).smul_const _,
    fun x => ?_⟩
  have hgx : g x = ∑ i, inner ℝ (b i) (g x) • b i := (b.sum_repr' (g x)).symm
  calc ‖∑ i, F i (π x) • b i - g x‖
      = ‖∑ i, (F i (π x) - inner ℝ (b i) (g x)) • b i‖ := by
        conv_lhs => rw [hgx]
        rw [← Finset.sum_sub_distrib]
        simp_rw [sub_smul]
    _ ≤ ∑ i, ‖(F i (π x) - inner ℝ (b i) (g x)) • b i‖ := norm_sum_le _ _
    _ = ∑ i, |F i (π x) - inner ℝ (b i) (g x)| := by
        simp_rw [norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin d, ε / (d + 1) := Finset.sum_le_sum fun i _ => (hFε i x).le
    _ = d * (ε / (d + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hd]
        nlinarith

end Smoothing

/-! ### Step 2: a point off every direction of a low-dimensional map -/

section Missed

variable [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
/-- **A missed direction.** If `finrank V + 1 < finrank E`, then for every differentiable
`G : V → E` and every unit vector `t₀` there is a unit vector `p` with `‖p - t₀‖ > 1` which is not
the direction of any nonzero value of `G`. -/
lemma exists_missed (G : V → E) (hG : Differentiable ℝ G) (hdim : finrank ℝ V + 1 < finrank ℝ E)
    (t₀ : E) (ht₀ : ‖t₀‖ = 1) :
    ∃ p : E, ‖p‖ = 1 ∧ 1 < ‖p - t₀‖ ∧ ∀ v, G v ≠ 0 → nrm (G v) ≠ p := by
  let C : V × ℝ → E := fun vs => vs.2 • G vs.1
  have hC : Differentiable ℝ C := differentiable_snd.smul (hG.comp differentiable_fst)
  have hdimC : finrank ℝ (V × ℝ) < finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self]; exact hdim
  have hdense := hC.dense_compl_range_of_finrank_lt_finrank hdimC
  obtain ⟨y, hyb, hyC⟩ := hdense.inter_open_nonempty (ball (-t₀) (1 / 4)) isOpen_ball
    ⟨-t₀, mem_ball_self (by norm_num)⟩
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hyb
  have hnt : ‖-t₀‖ = 1 := by rw [norm_neg, ht₀]
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_add, ht₀] at hyb
    norm_num at hyb
  refine ⟨nrm y, norm_nrm hy0, ?_, ?_⟩
  · have h1 : ‖nrm y - -t₀‖ ≤ 2 * ‖y - -t₀‖ := norm_nrm_sub_le hnt
    rw [sub_neg_eq_add, sub_neg_eq_add] at h1
    have h2 : ‖(2 : ℝ) • t₀‖ ≤ ‖nrm y - t₀‖ + ‖nrm y + t₀‖ := by
      calc ‖(2 : ℝ) • t₀‖ = ‖(nrm y + t₀) - (nrm y - t₀)‖ := by
            congr 1; rw [two_smul]; abel
        _ ≤ ‖nrm y + t₀‖ + ‖nrm y - t₀‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    rw [norm_smul, ht₀, Real.norm_two, mul_one] at h2
    linarith
  · intro v hv hvy
    apply hyC
    refine ⟨(v, ‖y‖ * ‖G v‖⁻¹), ?_⟩
    change (‖y‖ * ‖G v‖⁻¹) • G v = y
    rw [mul_smul, ← nrm, hvy, nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), one_smul]

end Missed

/-! ### Step 3a: a map that misses a point is null relative to `B` -/

section Stereo

variable [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]

/-- **Stereographic contraction.** A map `f : X → S` that misses the point `p` and equals
`t₀ ≠ p` on `B` is homotopic to the constant map `t₀` relative to `B`. -/
def homotopyRelConstOfMissed (f : C(X, sphere (0 : E) 1)) (p t₀ : sphere (0 : E) 1)
    (hf : ∀ x, f x ≠ p) (ht₀ : t₀ ≠ p) (B : Set X) (hB : ∀ x ∈ B, f x = t₀) :
    f.HomotopyRel (ContinuousMap.const X t₀) B := by
  have hp : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  let sg := stereographic hp
  have hsrc : ∀ y : sphere (0 : E) 1, y ≠ p → y ∈ sg.source := fun y hy => by
    rw [stereographic_source]
    intro h
    exact hy (by rw [Set.mem_singleton_iff] at h; exact h)
  have hsgf : Continuous fun x => sg (f x) :=
    sg.continuousOn.comp_continuous f.continuous fun x => hsrc _ (hf x)
  have hsgs : Continuous sg.symm := by
    rw [← continuousOn_univ]
    have := sg.continuousOn_symm
    rwa [stereographic_target] at this
  refine homotopyRelOf (fun tx => sg.symm ((1 - (tx.1 : ℝ)) • sg (f tx.2) + (tx.1 : ℝ) • sg t₀))
    (hsgs.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hsgf.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const))) ?_ ?_ ?_
  · intro x
    simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact sg.left_inv (hsrc _ (hf x))
  · intro x
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, ContinuousMap.const_apply]
    exact sg.left_inv (hsrc _ ht₀)
  · intro t x hx
    rw [hB x hx, ← add_smul, sub_add_cancel, one_smul]
    exact sg.left_inv (hsrc _ ht₀)

end Stereo

/-! ### Step 3b: the main theorem -/

section Cutoff

variable {F : Type*} [NormedAddCommGroup F]

/-- The cut-off `ρ = clamp₀¹ (8 ‖y - t₀‖ - 1)`: `0` near `t₀`, `1` at distance `≥ 1/4`. -/
def cutoff (t₀ y : F) : ℝ := min 1 (max 0 (8 * ‖y - t₀‖ - 1))

lemma continuous_cutoff (t₀ : F) : Continuous (cutoff t₀) := by
  unfold cutoff; fun_prop

lemma cutoff_nonneg (t₀ y : F) : 0 ≤ cutoff t₀ y := le_min zero_le_one (le_max_left _ _)

lemma cutoff_le_one (t₀ y : F) : cutoff t₀ y ≤ 1 := min_le_left _ _

lemma cutoff_self (t₀ : F) : cutoff t₀ t₀ = 0 := by simp [cutoff]

lemma cutoff_eq_one {t₀ y : F} (h : 1 / 4 ≤ ‖y - t₀‖) : cutoff t₀ y = 1 := by
  unfold cutoff
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

end Cutoff

section Main

variable [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Low-dimensional maps into a sphere are null-homotopic relative to `B`.** If `X` is compact
and injects continuously into `V` with `finrank V + 1 < finrank E`, every continuous
`f : X → sphere (0 : E) 1` equal to `t₀` on `B` is homotopic to the constant map `t₀` relative to
`B`. -/
theorem nullHomotopyRel_of_finrank_lt (π : X → V) (hπ : Continuous π)
    (hinj : Function.Injective π) (hdim : finrank ℝ V + 1 < finrank ℝ E)
    (f : C(X, sphere (0 : E) 1)) (t₀ : sphere (0 : E) 1) (B : Set X)
    (hB : ∀ x ∈ B, f x = t₀) :
    Nonempty (f.HomotopyRel (ContinuousMap.const X t₀) B) := by
  have ht₀ : ‖(t₀ : E)‖ = 1 := norm_eq_of_mem_sphere t₀
  have hfn : ∀ x, ‖(f x : E)‖ = 1 := fun x => norm_eq_of_mem_sphere (f x)
  have hfc : Continuous fun x => (f x : E) := continuous_subtype_val.comp f.continuous
  obtain ⟨G, hG, hGf⟩ := exists_differentiable_near π hπ hinj (fun x => (f x : E)) hfc
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨p, hp1, hpt, hpG⟩ := exists_missed G hG hdim t₀ ht₀
  let ρ : X → ℝ := fun x => cutoff (t₀ : E) (f x : E)
  have hρ : Continuous ρ := (continuous_cutoff _).comp hfc
  -- the deformation `F t x = f x + t ρ x (G (π x) - f x)`
  let F : ℝ → X → E := fun t x => (f x : E) + (t * ρ x) • (G (π x) - f x)
  have hFnear : ∀ t : I, ∀ x, ‖F t x - f x‖ < 1 / 4 := by
    intro t x
    have h0 : 0 ≤ (t : ℝ) * ρ x := mul_nonneg t.2.1 (cutoff_nonneg _ _)
    have h1 : (t : ℝ) * ρ x ≤ 1 := by
      calc (t : ℝ) * ρ x ≤ 1 * 1 :=
            mul_le_mul t.2.2 (cutoff_le_one _ _) (cutoff_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    calc (t : ℝ) * ρ x * ‖G (π x) - f x‖ ≤ 1 * ‖G (π x) - f x‖ := by gcongr
      _ < 1 / 4 := by rw [one_mul]; exact hGf x
  have hFne : ∀ t : I, ∀ x, F t x ≠ 0 := by
    intro t x h
    have := hFnear t x
    rw [h, zero_sub, norm_neg, hfn] at this
    norm_num at this
  have hFc : Continuous fun tx : I × X => F tx.1 tx.2 := by
    have hGc : Continuous fun x => G (π x) := hG.continuous.comp hπ
    exact (hfc.comp continuous_snd).add
      (((continuous_subtype_val.comp continuous_fst).mul (hρ.comp continuous_snd)).smul
        ((hGc.comp continuous_snd).sub (hfc.comp continuous_snd)))
  have hNc : Continuous fun tx : I × X => nrm (F tx.1 tx.2) :=
    continuous_iff_continuousAt.2 fun tx =>
      ContinuousAt.comp (g := nrm) (f := fun tx : I × X => F tx.1 tx.2)
        (continuousAt_nrm (hFne tx.1 tx.2)) hFc.continuousAt
  let N : I × X → sphere (0 : E) 1 := fun tx =>
    ⟨nrm (F tx.1 tx.2), mem_sphere_zero_iff_norm.2 (norm_nrm (hFne tx.1 tx.2))⟩
  have hN : Continuous N := hNc.subtype_mk _
  let f₁ : C(X, sphere (0 : E) 1) := ⟨fun x => N (1, x), hN.comp (Continuous.prodMk_right 1)⟩
  have hB0 : ∀ x ∈ B, ρ x = 0 := fun x hx => by simp only [ρ, hB x hx, cutoff_self]
  let H₁ : f.HomotopyRel f₁ B := homotopyRelOf N hN
    (fun x => by
      apply Subtype.ext
      change nrm (F (0 : I) x) = f x
      simp only [F, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
      exact nrm_of_norm_eq_one (hfn x))
    (fun x => rfl)
    (fun t x hx => by
      apply Subtype.ext
      change nrm (F t x) = f x
      simp only [F, hB0 x hx, mul_zero, zero_smul, add_zero]
      exact nrm_of_norm_eq_one (hfn x))
  -- `f₁` misses `p`
  let pS : sphere (0 : E) 1 := ⟨p, mem_sphere_zero_iff_norm.2 hp1⟩
  have hmiss : ∀ x, f₁ x ≠ pS := by
    intro x h
    have hval : nrm (F 1 x) = p := congrArg Subtype.val h
    by_cases hx : ‖(f x : E) - t₀‖ < 1 / 4
    · have h1 : ‖F 1 x - t₀‖ < 1 / 2 := by
        calc ‖F 1 x - t₀‖ = ‖(F 1 x - f x) + ((f x : E) - t₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖F 1 x - f x‖ + ‖(f x : E) - t₀‖ := norm_add_le _ _
          _ < 1 / 4 + 1 / 4 := add_lt_add (hFnear 1 x) hx
          _ = 1 / 2 := by norm_num
      have h2 := norm_nrm_sub_le (y := F 1 x) ht₀
      rw [hval] at h2
      linarith
    · have hρ1 : ρ x = 1 := cutoff_eq_one (not_lt.1 hx)
      have hF1 : F 1 x = G (π x) := by
        simp only [F, hρ1, one_mul, one_smul, add_sub_cancel]
      have hG0 : G (π x) ≠ 0 := hF1 ▸ hFne 1 x
      exact hpG (π x) hG0 (by rw [← hF1]; exact hval)
  have ht₀p : t₀ ≠ pS := by
    intro h
    have : (t₀ : E) = p := congrArg Subtype.val h
    rw [this, sub_self, norm_zero] at hpt
    norm_num at hpt
  have hB₁ : ∀ x ∈ B, f₁ x = t₀ := fun x hx => by
    rw [← H₁.eq_snd 1 hx, H₁.eq_fst 1 hx, hB x hx]
  exact ⟨H₁.trans (homotopyRelConstOfMissed f₁ pS t₀ hmiss ht₀p B hB₁)⟩

end Main

end SphereApprox

end NaturalCoherence
