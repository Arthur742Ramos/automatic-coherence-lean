import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# No retraction of the ball onto the sphere; Brouwer; spheres are not contractible

A self-contained, analytic proof, in every dimension `N`, for `E = EuclideanSpace ℝ (Fin N)`
(`B` the closed unit ball, `S` the unit sphere). Nothing is assumed: the only inputs are Mathlib's
change of variables formula (`integral_image_eq_integral_abs_det_fderiv_smul`), its smoothing by
convolution (`Continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le`), Lagrange
interpolation, the degree bound `Polynomial.natDegree_det_X_add_C_le` and the Banach fixed point
theorem.

## The argument (Kannai's proof of the no-retraction theorem)

Let `r` be `C¹` on a neighbourhood of `B`, with `‖r‖ = 1` on `B` and `r = id` on `S`, and put
`g = r - id` on `B`, `g = 0` outside. Then `g` is Lipschitz (constant `C`), and for `0 < t < 1/(C+1)`
the map `f_t = id + t • g` is:

* injective on `E` and onto the open ball (Banach fixed point theorem for `y - t • g`), so by
  change of variables `∫_{ball} |det Df_t| = vol (ball)`;
* with `det Df_t = det (id + t (Dr - id)) > 0` (`det_pos_of_norm_lt`).

For each `x`, `t ↦ det (id + t (Dr x - id))` is a polynomial of degree `≤ N` (`exists_poly_det`),
so Lagrange interpolation at `N + 1` nodes in `(0, 1/(C+1))` (`interp`) carries the identity
`∫ det Df_t = vol (ball)` to `t = 1`: `∫_{ball} det Dr = vol (ball) > 0`. But `det Dr = 0`, since
`Dr` is orthogonal to `r ≠ 0` (`det_fderiv_eq_zero_of_norm_eq_one`). Contradiction:
`no_C1_retraction`.

## Main results (namespace `NaturalCoherence.BallNoRetraction`)

* `no_C1_retraction`: there is no `C¹` retraction of `B` onto `S`.
* `exists_fixedPoint_of_C1`: Brouwer for `C¹` self-maps of `B` (the explicit retraction along the
  ray from `h x` through `x`, a quadratic root which is smooth near `B`).
* `exists_fixedPoint`: **Brouwer's fixed point theorem** for continuous self-maps of `B`
  (smoothing on the compact ball, with a uniform margin).
* **`not_contractibleSpace_sphere`**: `S` is not contractible. A contraction `H` of `S` factors
  through the cone quotient `I × S → B`, `(s, y) ↦ (1 - s) • y`, giving a retraction `R : B → S`;
  `x ↦ -R (radial x)` is then a fixed-point-free self-map of `B`.
-/

open Polynomial Metric MeasureTheory Filter Topology

noncomputable section

namespace NaturalCoherence

namespace BallNoRetraction

variable {N : ℕ}

/-- The Euclidean space `ℝᴺ`. -/
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `t ↦ det (id + t • A)` is a real polynomial of degree at most `N`. -/
lemma exists_poly_det (A : E →L[ℝ] E) :
    ∃ P : ℝ[X], P.natDegree ≤ N ∧
      ∀ t : ℝ, P.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  classical
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let M : Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix b.toBasis b.toBasis (A : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin N) (Fin N) ℝ).map C), ?_, ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M 1
  · intro t
    have h1 := RingHom.map_det (Polynomial.evalRingHom t)
      ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin N) (Fin N) ℝ).map C)
    rw [coe_evalRingHom] at h1
    rw [h1, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    simp [M, Matrix.one_apply, LinearMap.toMatrix_apply]
    split_ifs <;> simp [*, add_comm, mul_comm]

/-- Lagrange interpolation at `N + 1` nodes in `(0, ε)`: the value at `1` of any polynomial of
degree `≤ N` is a fixed linear combination of its values at the nodes. -/
lemma interp (ε : ℝ) (hε : 0 < ε) :
    ∃ (t c : Fin (N + 1) → ℝ), (∀ i, 0 < t i ∧ t i < ε) ∧
      ∀ P : ℝ[X], P.natDegree ≤ N → P.eval 1 = ∑ i, c i * P.eval (t i) := by
  classical
  let t : Fin (N + 1) → ℝ := fun i => ε / ((i : ℝ) + 2)
  have hinj : Set.InjOn t (Finset.univ : Finset (Fin (N + 1))) := by
    intro i _ j _ hij
    simp only [t] at hij
    have h1 : (0:ℝ) < (i:ℝ) + 2 := by positivity
    have h2 : (0:ℝ) < (j:ℝ) + 2 := by positivity
    rw [div_eq_div_iff h1.ne' h2.ne'] at hij
    have : ((i : ℕ) : ℝ) = (j : ℕ) := by nlinarith
    exact Fin.ext (by exact_mod_cast this)
  refine ⟨t, fun i => (Lagrange.basis Finset.univ t i).eval 1, fun i => ⟨by positivity, ?_⟩, ?_⟩
  · simp only [t]
    rw [div_lt_iff₀ (by positivity)]
    have : (0:ℝ) ≤ i := by positivity
    nlinarith
  · intro P hP
    have hdeg : P.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, mul_comm]

/-- `det (id + M) > 0` when `‖M‖ < 1` (the path `id + s • M`, `s ∈ [0, 1]`, stays invertible). -/
lemma det_pos_of_norm_lt (M : E →L[ℝ] E) (h : ‖M‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + M).det := by
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (fun s : ℝ => (ContinuousLinearMap.id ℝ E + s • M).det)
      (Set.Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont
    ⟨by simpa using hle, by simp [ContinuousLinearMap.det]⟩
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ E + s • M) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : v = -(s • M v) := by
      simp at hv; exact eq_neg_of_add_eq_zero_left hv
    by_contra hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
    have : ‖v‖ ≤ s * ‖M‖ * ‖v‖ := by
      calc ‖v‖ = ‖-(s • M v)‖ := congrArg _ hv'
        _ = ‖s • M v‖ := norm_neg _
        _ = |s| * ‖M v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ s * (‖M‖ * ‖v‖) := by
          rw [abs_of_nonneg hs.1]
          exact mul_le_mul_of_nonneg_left (M.le_opNorm v) hs.1
        _ = s * ‖M‖ * ‖v‖ := by ring
    have : s * ‖M‖ < 1 := by
      calc s * ‖M‖ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact h
    nlinarith
  have hunit : IsUnit ((ContinuousLinearMap.id ℝ E + s • M : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    rw [Module.End.isUnit_iff]
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  rw [LinearMap.isUnit_iff_isUnit_det] at hunit
  exact hunit.ne_zero hs0
/-- Radial projection onto the ball does not increase distances to points of the ball. -/
lemma norm_sub_radial_le {x y : E} (hx : ‖x‖ ≤ 1) (hy : 1 < ‖y‖) :
    ‖x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  set a := ‖y‖ with ha_def
  have ha : 0 < a := by linarith
  have hia : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  set p := inner ℝ x y
  have hp : p ≤ a := (real_inner_le_norm x y).trans (by nlinarith [norm_nonneg y, norm_nonneg x])
  have h1 : ‖x - a⁻¹ • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (a⁻¹ * p) + 1 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ha), mul_pow, ← ha_def]
    field_simp
    rfl
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * p + a ^ 2 := by
    rw [norm_sub_sq_real]
  have hia' : 0 < a⁻¹ := inv_pos.2 ha
  have hle : ‖x - a⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [h1, h2]
    -- 2 p (1 - a⁻¹) ≤ 2 a (1 - a⁻¹) = 2 a - 2 ≤ a ^ 2 - 1
    have hq : 0 ≤ 1 - a⁻¹ := by
      rw [sub_nonneg, inv_le_one₀ ha]; linarith
    have := mul_le_mul_of_nonneg_right hp hq
    nlinarith [sq_nonneg (a - 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

/-- The derivative of a map into the unit sphere is never invertible. -/
lemma det_fderiv_eq_zero_of_norm_eq_one {r : E → E} {D : E →L[ℝ] E} {x : E} {V : Set E}
    (hV : IsOpen V) (hx : x ∈ V) (hr : HasFDerivAt r D x) (h1 : ∀ y ∈ V, ‖r y‖ = 1) :
    D.det = 0 := by
  by_contra hne
  have hunit : IsUnit (D : E →ₗ[ℝ] E) := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 hunit).2 (r x)
  have hv' : D v = r x := hv
  let γ : ℝ → E := fun s => x + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hrγ : HasDerivAt (r ∘ γ) (D v) 0 := by
    rw [← hγ0] at hr
    exact hr.comp_hasDerivAt 0 hγ
  have hφ := hrγ.inner ℝ hrγ
  simp only [Function.comp_apply, hγ0, hv'] at hφ
  have hev : (fun s => inner ℝ (r (γ s)) (r (γ s))) =ᶠ[𝓝 0] fun _ => (1:ℝ) := by
    have hcont : Continuous γ := by fun_prop
    have : γ ⁻¹' V ∈ 𝓝 (0:ℝ) := hcont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hV.mem_nhds hx)
    filter_upwards [this] with s hs
    simp [h1 _ hs]
  have h0 : HasDerivAt (fun s => inner ℝ (r (γ s)) (r (γ s))) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq hev
  have := hφ.unique h0
  rw [real_inner_self_eq_norm_sq, h1 x hx] at this
  norm_num at this

/-- The identity of `E` as a continuous linear map. -/
local notation "Id" => ContinuousLinearMap.id ℝ E

/-- **No `C¹` retraction of the closed unit ball onto the unit sphere.** -/
theorem no_C1_retraction {r : E → E} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall (0 : E) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hr1 : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hr2 : ∀ x : E, ‖x‖ = 1 → r x = x) :
    False := by
  classical
  set B := closedBall (0 : E) 1 with hB
  set D := fderiv ℝ r
  have hD : ∀ x ∈ U, HasFDerivAt r (D x) x := fun x hx =>
    (((hr.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hDc : ContinuousOn D U := hr.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((hDc.mono hBU).sub (continuousOn_const (c := Id)))
  set C := max C0 0 with hC
  have hC0' : 0 ≤ C := le_max_right _ _
  have hCb : ∀ x ∈ B, ‖D x - Id‖ ≤ C := fun x hx => (hC0 x hx).trans (le_max_left _ _)
  -- `G = r - id`, Lipschitz on `B`, zero on the sphere
  set G : E → E := fun x => r x - x
  have hG : ∀ x ∈ U, HasFDerivAt G (D x - Id) x := fun x hx => (hD x hx).sub (hasFDerivAt_id x)
  have hGlip : ∀ x ∈ B, ∀ y ∈ B, ‖G x - G y‖ ≤ C * ‖x - y‖ := fun x hx y hy =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hG z (hBU hz)).hasFDerivWithinAt) hCb (convex_closedBall 0 1) hy hx
  have hGs : ∀ x : E, ‖x‖ = 1 → G x = 0 := fun x hx => by simp [G, hr2 x hx]
  -- the zero extension
  set g : E → E := fun x => if ‖x‖ ≤ 1 then G x else 0
  have hmix : ∀ x y : E, ‖x‖ ≤ 1 → ¬ ‖y‖ ≤ 1 → ‖G x‖ ≤ C * ‖x - y‖ := by
    intro x y hx hy
    push Not at hy
    have hz : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have := hGlip x (mem_closedBall_zero_iff.2 hx) (‖y‖⁻¹ • y)
      (by rw [mem_closedBall_zero_iff, hz])
    rw [hGs _ hz, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_sub_radial_le hx hy) hC0')
  have hglip : ∀ x y : E, ‖g x - g y‖ ≤ C * ‖x - y‖ := by
    intro x y
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1 <;> simp only [g, hx, hy, ite_true, ite_false]
    · exact hGlip x (by simpa [B] using hx) y (by simpa [B] using hy)
    · rw [sub_zero]; exact hmix x y hx hy
    · have h := hmix y x hy hx
      rw [norm_sub_rev y x] at h
      rw [zero_sub, norm_neg]
      exact h
    · simp only [sub_self, norm_zero]; positivity
  -- the deformations `f t = id + t • g`, for small `t`
  set ε : ℝ := 1 / (C + 1)
  have hε : 0 < ε := by positivity
  have hvol : ∀ t : ℝ, 0 < t → t < ε →
      ∫ x in ball (0 : E) 1, (Id + t • (D x - Id)).det = volume.real (ball (0 : E) 1) := by
    intro t ht htε
    have htC : t * C < 1 := by
      have : t * (C + 1) < 1 := by
        rw [lt_div_iff₀ (by positivity)] at htε; exact htε
      nlinarith
    have ht1 : t < 1 := by
      have : ε ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    set f : E → E := fun x => x + t • g x
    have hfb : ∀ x ∈ ball (0 : E) 1, f x = x + t • G x := fun x hx => by
      have : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
      simp [f, g, this]
    have hf' : ∀ x ∈ ball (0 : E) 1,
        HasFDerivWithinAt f (Id + t • (D x - Id)) (ball (0 : E) 1) x := by
      intro x hx
      have h1 : HasFDerivAt (fun y => y + t • G y) (Id + t • (D x - Id)) x :=
        (hasFDerivAt_id x).add ((hG x (hBU (ball_subset_closedBall hx))).const_smul t)
      refine (h1.congr_of_eventuallyEq ?_).hasFDerivWithinAt
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hfb y hy
    have hinj : Function.Injective f := by
      intro x y hxy
      have hxy' : x - y = t • (g y - g x) := by
        simp only [f] at hxy
        calc x - y = (x + t • g x) - (y + t • g y) + t • (g y - g x) := by
              simp only [smul_sub]; abel
          _ = t • (g y - g x) := by rw [hxy, sub_self, zero_add]
      by_contra hne
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have : ‖x - y‖ ≤ t * C * ‖x - y‖ := by
        calc ‖x - y‖ = t * ‖g y - g x‖ := by
              rw [hxy', norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          _ ≤ t * (C * ‖y - x‖) := mul_le_mul_of_nonneg_left (hglip y x) ht.le
          _ = t * C * ‖x - y‖ := by rw [norm_sub_rev]; ring
      nlinarith
    have himage : f '' ball (0 : E) 1 = ball (0 : E) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hfb x hx]
        have hx1 := mem_ball_zero_iff.1 hx
        have hrx := hr1 x (ball_subset_closedBall hx)
        rw [mem_ball_zero_iff]
        have : x + t • G x = (1 - t) • x + t • r x := by
          simp only [G, smul_sub, sub_smul, one_smul]; abel
        rw [this]
        calc ‖(1 - t) • x + t • r x‖ ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
          _ = (1 - t) * ‖x‖ + t := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
              abs_of_pos (by linarith), hrx, mul_one]
          _ < 1 := by nlinarith
      · intro hy
        let K : NNReal := ⟨t * C, by positivity⟩
        have hT : ContractingWith K (fun x => y - t • g x) := by
          refine ⟨by rw [← NNReal.coe_lt_coe]; exact htC, LipschitzWith.of_dist_le_mul ?_⟩
          intro a b
          rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht, norm_sub_rev (g b)]
          calc t * ‖g a - g b‖ ≤ t * (C * ‖a - b‖) := mul_le_mul_of_nonneg_left (hglip a b) ht.le
            _ = K * ‖a - b‖ := by show t * (C * ‖a - b‖) = (t * C) * ‖a - b‖; ring
        set x := ContractingWith.fixedPoint _ hT
        have hx : y - t • g x = x := ContractingWith.fixedPoint_isFixedPt hT
        have hxb : ‖x‖ < 1 := by
          by_contra hge
          push Not at hge
          have hg0 : g x = 0 := by
            rcases hge.lt_or_eq with h | h
            · simp [g, not_le.2 h]
            · simp [g, ← h, hGs x h.symm]
          rw [hg0, smul_zero, sub_zero] at hx
          rw [← hx] at hge
          exact absurd (mem_ball_zero_iff.1 hy) (not_lt.2 hge)
        refine ⟨x, mem_ball_zero_iff.2 hxb, ?_⟩
        exact eq_sub_iff_add_eq.1 hx.symm
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hf'
      hinj.injOn (fun _ => (1 : ℝ))
    rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hpos : 0 < (Id + t • (D x - Id)).det := by
      apply det_pos_of_norm_lt
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hCb x (ball_subset_closedBall hx)) ht.le)
        htC
    simp [abs_of_pos hpos]
  -- interpolation to `t = 1`
  obtain ⟨ts, cs, hts, hinterp⟩ := interp (N := N) ε hε
  have hsum : ∑ i, cs i = 1 := by
    have := hinterp 1 (by simp)
    simpa using this.symm
  have hpt : ∀ x ∈ ball (0 : E) 1,
      (D x).det = ∑ i, cs i * (Id + ts i • (D x - Id)).det := by
    intro x _
    obtain ⟨P, hP, hPe⟩ := exists_poly_det (N := N) (D x - Id)
    have := hinterp P hP
    rw [hPe, one_smul, add_sub_cancel] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [hPe]
  have hint : ∀ s : ℝ, IntegrableOn (fun x => (Id + s • (D x - Id)).det) (ball (0 : E) 1) := by
    intro s
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1) ?_).mono_set
      ball_subset_closedBall
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add (((hDc.mono hBU).sub continuousOn_const).const_smul s))
  have hone : ∫ x in ball (0 : E) 1, (D x).det = volume.real (ball (0 : E) 1) := by
    rw [setIntegral_congr_fun measurableSet_ball hpt, integral_finsetSum _ fun i _ =>
      (hint (ts i)).const_mul (cs i)]
    simp_rw [integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ => by rw [hvol (ts i) (hts i).1 (hts i).2],
      ← Finset.sum_mul, hsum, one_mul]
  have hzero : ∫ x in ball (0 : E) 1, (D x).det = 0 := by
    rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => (0 : ℝ)) fun x hx =>
      det_fderiv_eq_zero_of_norm_eq_one isOpen_ball hx (hD x (hBU (ball_subset_closedBall hx)))
        fun y hy => hr1 y (ball_subset_closedBall hy)]
    simp
  have hpos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  linarith

/-- **Brouwer's fixed point theorem for `C¹` self-maps of the closed unit ball.** -/
theorem exists_fixedPoint_of_C1 {h : E → E} (hh : ContDiff ℝ 1 h)
    (hmaps : ∀ x : E, ‖x‖ ≤ 1 → ‖h x‖ ≤ 1) : ∃ x : E, ‖x‖ ≤ 1 ∧ h x = x := by
  by_contra hno
  push Not at hno
  let u : E → E := fun x => x - h x
  let a : E → ℝ := fun x => inner ℝ (u x) (u x)
  let b : E → ℝ := fun x => inner ℝ x (u x)
  let c : E → ℝ := fun x => inner ℝ x x - 1
  let disc : E → ℝ := fun x => b x ^ 2 - a x * c x
  let lam : E → ℝ := fun x => (-b x + √(disc x)) / a x
  let r : E → E := fun x => x + lam x • u x
  have hu : ContDiff ℝ 1 u := contDiff_id.sub hh
  have ha : ContDiff ℝ 1 a := hu.inner ℝ hu
  have hb : ContDiff ℝ 1 b := contDiff_id.inner ℝ hu
  have hc : ContDiff ℝ 1 c := (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
  have hdisc : ContDiff ℝ 1 disc := (hb.pow 2).sub (ha.mul hc)
  let U : Set E := {x | 0 < a x} ∩ {x | 0 < disc x}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const ha.continuous).inter (isOpen_lt continuous_const hdisc.continuous)
  -- facts on the closed ball
  have hfacts : ∀ x : E, ‖x‖ ≤ 1 → 0 < a x ∧ c x ≤ 0 := by
    intro x hx
    have hux : u x ≠ 0 := sub_ne_zero.2 (hno x hx).symm
    refine ⟨real_inner_self_pos.2 hux, ?_⟩
    simp only [c, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg x]
  have hsph : ∀ x : E, ‖x‖ = 1 → a x ≤ 2 * b x := by
    intro x hx
    have hhx := hmaps x hx.le
    simp only [a, b, u, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm x (h x), hx]
    nlinarith [norm_nonneg (h x)]
  have hBU : closedBall (0 : E) 1 ⊆ U := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨ha0, hc0⟩ := hfacts x hx
    refine ⟨ha0, ?_⟩
    show 0 < b x ^ 2 - a x * c x
    rcases hc0.lt_or_eq with hlt | heq
    · nlinarith [mul_pos ha0 (neg_pos.2 hlt), sq_nonneg (b x)]
    · have hx1 : ‖x‖ = 1 := by
        have : ‖x‖ ^ 2 = 1 := by
          simp only [c, real_inner_self_eq_norm_sq] at heq; linarith
        nlinarith [norm_nonneg x]
      have := hsph x hx1
      rw [heq, mul_zero, sub_zero]
      have : 0 < b x := by linarith
      positivity
  have hrC : ContDiffOn ℝ 1 r U := by
    refine contDiffOn_id.add (ContDiffOn.smul (f := lam) (g := u) ?_ hu.contDiffOn)
    exact ContDiffOn.div (hb.neg.contDiffOn.add (hdisc.contDiffOn.sqrt fun x hx => hx.2.ne'))
      ha.contDiffOn fun x hx => hx.1.ne'
  have hrn : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1 := by
    intro x hx
    have hxU := hBU hx
    have ha0 : 0 < a x := hxU.1
    have hsq : √(disc x) ^ 2 = disc x := Real.sq_sqrt hxU.2.le
    have hlam : lam x * a x = -b x + √(disc x) := by
      simp only [lam]; field_simp
    have key : a x * (lam x * (lam x * a x) + 2 * lam x * b x + c x) = 0 := by
      have e : a x * (lam x * (lam x * a x) + 2 * lam x * b x + c x) =
          (lam x * a x) ^ 2 + 2 * (lam x * a x) * b x + a x * c x := by ring
      rw [e, hlam]
      have hd : disc x = b x ^ 2 - a x * c x := rfl
      nlinarith [hsq, hd]
    have key' : lam x * (lam x * a x) + 2 * lam x * b x + c x = 0 :=
      (mul_eq_zero.1 key).resolve_left ha0.ne'
    have hsq2 : ‖r x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have hcx : inner ℝ x x = c x + 1 := by simp [c]
      have hbx : inner ℝ x (u x) = b x := rfl
      have hax : inner ℝ (u x) (u x) = a x := rfl
      simp only [r, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hcx, hbx, hax, real_inner_comm x (u x)]
      linear_combination key'
    have := norm_nonneg (r x)
    nlinarith [sq_nonneg (‖r x‖ - 1)]
  have hrs : ∀ x : E, ‖x‖ = 1 → r x = x := by
    intro x hx
    have hab := hsph x hx
    obtain ⟨ha0, -⟩ := hfacts x hx.le
    have hc0 : c x = 0 := by simp [c, hx]
    have hb0 : 0 ≤ b x := by linarith
    have : lam x = 0 := by
      simp only [lam, disc, hc0, mul_zero, sub_zero, Real.sqrt_sq hb0, neg_add_cancel,
        zero_div]
    simp [r, this]
  exact no_C1_retraction hU hBU hrC hrn hrs

/-- Smooth approximation of a continuous map, uniformly on the closed unit ball. -/
lemma exists_contDiff_near {f : E → E} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E → E, ContDiff ℝ 1 p ∧ ∀ x ∈ closedBall (0 : E) 1, dist (p x) (f x) < ε := by
  set K := closedBall (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have : UniformContinuousOn f (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp this (ε / 2) (half_pos hε) with ⟨δ, hδ, hfδ⟩
  rcases hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ) with
    ⟨g, hgc, hg⟩
  refine ⟨g, hgc.of_le (by exact_mod_cast le_top), fun x hx ↦
    (hg _ _ fun y hy ↦ ?_).trans_lt (half_lt_self hε)⟩
  rw [mem_ball, lt_min_iff] at hy
  exact hfδ _ (mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) _
    (self_subset_cthickening _ hx) hy.2 |>.le

/-- **Brouwer's fixed point theorem** for continuous self-maps of the closed unit ball of
`ℝᴺ`. -/
theorem exists_fixedPoint {h : E → E} (hh : Continuous h)
    (hmaps : ∀ x : E, ‖x‖ ≤ 1 → ‖h x‖ ≤ 1) : ∃ x : E, ‖x‖ ≤ 1 ∧ h x = x := by
  by_contra hno
  push Not at hno
  have hne : (closedBall (0 : E) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn hne
    (f := fun x => ‖x - h x‖) (by fun_prop)
  set δ := ‖x₀ - h x₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ (mem_closedBall_zero_iff.1 hx₀)).symm)
  have hδle : ∀ x : E, ‖x‖ ≤ 1 → δ ≤ ‖x - h x‖ := fun x hx =>
    hmin (mem_closedBall_zero_iff.2 hx)
  obtain ⟨p, hp, hpd⟩ := exists_contDiff_near hh (half_pos hδ)
  set k : ℝ := (1 + δ / 2)⁻¹
  have hk0 : 0 < k := by positivity
  have hk1 : k * (1 + δ / 2) = 1 := inv_mul_cancel₀ (by positivity)
  have hpn : ∀ x : E, ‖x‖ ≤ 1 → ‖p x‖ < 1 + δ / 2 := fun x hx => by
    have h1 := hpd x (mem_closedBall_zero_iff.2 hx)
    rw [dist_eq_norm] at h1
    have h2 := hmaps x hx
    calc ‖p x‖ ≤ ‖h x‖ + ‖p x - h x‖ := by
          have := norm_add_le (h x) (p x - h x); simpa using this
      _ < 1 + δ / 2 := by linarith
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_of_C1 (hp.const_smul k) fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk0]
    have := hpn x hx
    nlinarith
  have h1 := hpd x (mem_closedBall_zero_iff.2 hx)
  rw [dist_eq_norm] at h1
  have h2 : ‖k • p x - p x‖ ≤ δ / 2 := by
    rw [show k • p x - p x = (k - 1) • p x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    have hk1' : k ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; linarith
    rw [abs_of_nonpos (by linarith)]
    have := hpn x hx
    have e : (-(k - 1)) * (1 + δ / 2) = δ / 2 := by linear_combination -hk1
    nlinarith [norm_nonneg (p x)]
  have h3 : ‖x - h x‖ < δ := by
    calc ‖x - h x‖ = ‖(k • p x - p x) + (p x - h x)‖ := by rw [hfix]; abel_nf
      _ ≤ ‖k • p x - p x‖ + ‖p x - h x‖ := norm_add_le _ _
      _ < δ := by linarith
  exact absurd (hδle x hx) (not_le.2 h3)

/-- The radial retraction `x ↦ x / max 1 ‖x‖` of `ℝᴺ` onto the closed unit ball. -/
def radial (x : E) : E := (max 1 ‖x‖)⁻¹ • x

/-- `radial` lands in the closed unit ball. -/
lemma norm_radial_le (x : E) : ‖radial x‖ ≤ 1 := by
  have hm : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
  rw [radial, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hm, inv_mul_le_iff₀ hm, mul_one]
  exact le_max_right _ _

/-- `radial` fixes the closed unit ball. -/
lemma radial_of_norm_le {x : E} (hx : ‖x‖ ≤ 1) : radial x = x := by
  simp [radial, max_eq_left hx]

/-- `radial` is continuous. -/
lemma continuous_radial : Continuous (radial (N := N)) :=
  ((continuous_const.max continuous_norm).inv₀
    fun _ => (lt_max_of_lt_left one_pos).ne').smul continuous_id

/-- **No-retraction theorem.** There is no continuous map of the closed unit ball to the unit
sphere which is the identity on the sphere. -/
theorem no_retraction {r : E → E} (hr : ContinuousOn r (closedBall (0 : E) 1))
    (hrS : ∀ x : E, ‖x‖ ≤ 1 → ‖r x‖ = 1) (hrid : ∀ x : E, ‖x‖ = 1 → r x = x) : False := by
  let h : E → E := fun x => -r (radial x)
  have hhc : Continuous h :=
    (hr.comp_continuous continuous_radial fun x => mem_closedBall_zero_iff.2 (norm_radial_le x)).neg
  have hhn : ∀ x, ‖h x‖ = 1 := fun x => by
    simp only [h, norm_neg]; exact hrS _ (norm_radial_le x)
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint hhc fun x _ => (hhn x).le
  have hx1 : ‖x‖ = 1 := by rw [← hfix]; exact hhn x
  have : h x = -x := by simp only [h, radial_of_norm_le hx, hrid x hx1]
  rw [this, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at hfix
  rcases hfix with h2 | h0
  · norm_num at h2
  · rw [h0, norm_zero] at hx1; exact zero_ne_one hx1

open scoped unitInterval in
/-- **The unit sphere of `ℝᴺ` is not contractible** (for every `N`; for `N = 0` it is empty). -/
theorem not_contractibleSpace_sphere : ¬ ContractibleSpace (sphere (0 : E) 1) := by
  intro hc
  obtain ⟨c, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).1 hc
  have hball : ∀ (s : I) (y : sphere (0 : E) 1), (1 - (s : ℝ)) • (y : E) ∈ closedBall (0 : E) 1 := by
    intro s y
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [s.2.2])]
    linarith [s.2.1]
  let Φ : C(I × sphere (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : E), hball p.1 p.2⟩, by fun_prop⟩
  have hsurj : Function.Surjective Φ := by
    rintro ⟨x, hx⟩
    by_cases h0 : x = 0
    · refine ⟨(1, c), Subtype.ext ?_⟩
      simp [Φ, h0]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
      have hx1 := mem_closedBall_zero_iff.1 hx
      refine ⟨(⟨1 - ‖x‖, by constructor <;> linarith⟩,
        ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hn.ne']⟩), Subtype.ext ?_⟩
      simp only [Φ, ContinuousMap.coe_mk, sub_sub_cancel, smul_smul,
        mul_inv_cancel₀ hn.ne', one_smul]
  have hq : Topology.IsQuotientMap Φ := .of_surjective_continuous hsurj Φ.continuous
  have hfac : Function.FactorsThrough H.toContinuousMap Φ := by
    rintro ⟨s, y⟩ ⟨s', y'⟩ hp
    have hp' : (1 - (s : ℝ)) • (y : E) = (1 - (s' : ℝ)) • (y' : E) := congrArg Subtype.val hp
    have hn := congrArg norm hp'
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere y', mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2]),
      abs_of_nonneg (by linarith [s'.2.2])] at hn
    have hss : s = s' := Subtype.ext (by linarith)
    subst hss
    by_cases h1 : (s : ℝ) = 1
    · have : s = 1 := Subtype.ext h1
      subst this
      change H (1, y) = H (1, y')
      rw [H.apply_one, H.apply_one]
      rfl
    · have hyy : y = y' := Subtype.ext (smul_right_injective E (sub_ne_zero.2 (Ne.symm h1)) hp')
      rw [hyy]
  let R := hq.lift H.toContinuousMap hfac
  have hR : ∀ p, R (Φ p) = H p := fun p =>
    congrFun (congrArg DFunLike.coe (hq.lift_comp H.toContinuousMap hfac)) p
  -- the radial retraction of `ℝᴺ` onto the ball
  have hm : ∀ x : E, 0 < max 1 ‖x‖ := fun x => lt_max_of_lt_left one_pos
  have hπ : ∀ x : E, (max 1 ‖x‖)⁻¹ • x ∈ closedBall (0 : E) 1 := by
    intro x
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hm x),
      inv_mul_le_iff₀ (hm x), mul_one]
    exact le_max_right _ _
  let π : E → closedBall (0 : E) 1 := fun x => ⟨(max 1 ‖x‖)⁻¹ • x, hπ x⟩
  have hπc : Continuous π := by
    exact Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀
      fun x => (hm x).ne').smul continuous_id) _
  let h : E → E := fun x => -((R (π x) : sphere (0 : E) 1) : E)
  have hhc : Continuous h := (continuous_subtype_val.comp (R.continuous.comp hπc)).neg
  have hhn : ∀ x, ‖h x‖ = 1 := fun x => by
    simp only [h, norm_neg]; exact norm_eq_of_mem_sphere _
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint hhc fun x _ => (hhn x).le
  have hx1 : ‖x‖ = 1 := by rw [← hfix]; exact hhn x
  have hπx : π x = Φ (0, ⟨x, mem_sphere_zero_iff_norm.2 hx1⟩) := by
    apply Subtype.ext
    simp [π, Φ, hx1]
  have : h x = -x := by
    simp only [h, hπx, hR, H.apply_zero, ContinuousMap.id_apply]
  rw [this, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at hfix
  rcases hfix with h2 | h0
  · norm_num at h2
  · rw [h0, norm_zero] at hx1; exact zero_ne_one hx1

end BallNoRetraction

end NaturalCoherence
