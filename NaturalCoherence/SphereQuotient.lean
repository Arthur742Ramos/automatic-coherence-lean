import NaturalCoherence.SingularRelHomotopy

/-!
# The quotient map `Δⁿ⁺¹ → Sⁿ⁺¹` collapsing the boundary to a point

For every `n`, an explicit continuous map from the topological simplex `Δⁿ⁺¹`
(`StdSimplex ℝ (Fin (n + 2))`, barycentric coordinates `x₀, …, xₙ₊₁`) onto the standard unit
sphere `Sⁿ⁺¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1`, sending the boundary
`∂Δⁿ⁺¹` to the south pole and injective on the interior. Write `c = n + 2`.

* `gauge x = 1 - c · minᵢ xᵢ`: the Minkowski gauge of `Δⁿ⁺¹` centred at its barycenter. It is
  `0` exactly at the barycenter (`vec_eq_zero_iff`), `1` exactly on the boundary
  (`gauge_eq_one_iff`) and positively homogeneous along rays (`gauge_eq_of_vec_eq_smul`).
* `vec x = x - b` (the barycenter `b = (1/c, …, 1/c)`), in the hyperplane `∑ vᵢ = 0`, and the
  unit normal `ctr = (1/√c, …, 1/√c)` (the north pole).
* `qFun x = cos (π gauge x) • ctr + (sin (π gauge x) / ‖vec x‖) • vec x`.

Main results (namespace `NaturalCoherence.SphereQuotient`):

* `norm_qFun`: `‖qFun x‖ = 1`; `continuous_qFun`; `q n : C(Δⁿ⁺¹, Sⁿ⁺¹)`.
* `q_of_mem_boundary`: `∂Δⁿ⁺¹` goes to the south pole `south n = -ctr`.
* `q_eq_iff`: `q x = q y ↔ x = y ∨ (x ∈ ∂Δⁿ⁺¹ ∧ y ∈ ∂Δⁿ⁺¹)`; the fibres are exactly those of the
  quotient `Δⁿ⁺¹/∂Δⁿ⁺¹`.
* `q_surjective`, `isQuotientMap_q` (compact source, Hausdorff target).
* `quotientHomeomorph n : Quotient (boundarySetoid n) ≃ₜ Sⁿ⁺¹`: **the quotient `Δⁿ⁺¹/∂Δⁿ⁺¹` is
  homeomorphic to the standard sphere.**
-/

open Real Convexity
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace SphereQuotient

open SingularRelHomotopy IntervalExample

variable {n : ℕ}

/-- The ambient Euclidean space `ℝⁿ⁺²`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2))

/-- The topological simplex `Δⁿ⁺¹`. -/
abbrev Simp (n : ℕ) := StdSimplex ℝ (Fin (n + 2))

/-- The standard sphere `Sⁿ⁺¹ ⊆ ℝⁿ⁺²`. -/
abbrev Sph (n : ℕ) := Metric.sphere (0 : E n) 1

/-- The number of vertices `c = n + 2`. -/
def cc (n : ℕ) : ℝ := (n : ℝ) + 2

lemma cc_pos : 0 < cc n := by unfold cc; positivity

lemma cc_ne : cc n ≠ 0 := cc_pos.ne'

lemma sum_const_fin (a : ℝ) : ∑ _i : Fin (n + 2), a = cc n * a := by
  simp [cc, Finset.sum_const, nsmul_eq_mul]

lemma sum_inv_cc : ∑ _i : Fin (n + 2), (cc n)⁻¹ = 1 := by
  rw [sum_const_fin, mul_inv_cancel₀ cc_ne]

/-! ### Minimum coordinate and gauge -/

/-- The smallest barycentric coordinate. -/
def minW (x : Simp n) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => x.weights i

lemma minW_le (x : Simp n) (i : Fin (n + 2)) : minW x ≤ x.weights i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_minW (x : Simp n) : ∃ i, minW x = x.weights i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => x.weights i
  exact ⟨i, hi⟩

lemma minW_eq_of_le (x : Simp n) (i : Fin (n + 2)) (h : ∀ j, x.weights i ≤ x.weights j) :
    minW x = x.weights i :=
  le_antisymm (minW_le x i) (Finset.le_inf' _ _ fun j _ => h j)

lemma minW_nonneg (x : Simp n) : 0 ≤ minW x := by
  obtain ⟨i, hi⟩ := exists_minW x
  rw [hi]; exact x.nonneg i

lemma cc_mul_minW_le (x : Simp n) : cc n * minW x ≤ 1 := by
  rw [← sum_const_fin, ← sum_weights x]
  exact Finset.sum_le_sum fun i _ => minW_le x i

lemma continuous_minW : Continuous (minW (n := n)) :=
  Continuous.finset_inf'_apply _ fun i _ => continuous_w i

/-- The gauge `1 - c · minᵢ xᵢ`. -/
def gauge (x : Simp n) : ℝ := 1 - cc n * minW x

lemma gauge_nonneg (x : Simp n) : 0 ≤ gauge x := by
  unfold gauge; linarith [cc_mul_minW_le x]

lemma gauge_le_one (x : Simp n) : gauge x ≤ 1 := by
  unfold gauge; nlinarith [minW_nonneg x, cc_pos (n := n)]

lemma continuous_gauge : Continuous (gauge (n := n)) :=
  continuous_const.sub (continuous_const.mul continuous_minW)

lemma gauge_eq_one_iff (x : Simp n) : gauge x = 1 ↔ x ∈ boundarySet (n + 1) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_minW x
    refine ⟨i, ?_⟩
    have : cc n * minW x = 0 := by unfold gauge at h; linarith
    rw [← hi]
    exact (mul_eq_zero.1 this).resolve_left cc_ne
  · rintro ⟨i, hi⟩
    have : minW x = 0 := le_antisymm (hi ▸ minW_le x i) (minW_nonneg x)
    simp [gauge, this]

/-! ### The vector from the barycenter and the north pole -/

/-- `x - b`, with `b` the barycenter. -/
def vec (x : Simp n) : E n := WithLp.toLp 2 fun i => x.weights i - (cc n)⁻¹

@[simp] lemma vec_apply (x : Simp n) (i : Fin (n + 2)) : vec x i = x.weights i - (cc n)⁻¹ := rfl

lemma continuous_vec : Continuous (vec (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (continuous_w i).sub continuous_const

lemma sum_vec (x : Simp n) : ∑ i, vec x i = 0 := by
  simp only [vec_apply, Finset.sum_sub_distrib, sum_weights, sum_inv_cc, sub_self]

/-- The north pole `(1/√c, …, 1/√c)`. -/
def ctr (n : ℕ) : E n := WithLp.toLp 2 fun _ => (√(cc n))⁻¹

@[simp] lemma ctr_apply (i : Fin (n + 2)) : ctr n i = (√(cc n))⁻¹ := rfl

lemma inner_ctr (w : E n) : inner ℝ (ctr n) w = (√(cc n))⁻¹ * ∑ i, w i := by
  simp only [PiLp.inner_apply, ctr_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

lemma inner_ctr_vec (x : Simp n) : inner ℝ (ctr n) (vec x) = 0 := by
  rw [inner_ctr, sum_vec, mul_zero]

lemma norm_ctr : ‖ctr n‖ = 1 := by
  have h : ‖ctr n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ctr_apply, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt cc_pos.le]
    exact sum_inv_cc
  have := norm_nonneg (ctr n)
  nlinarith [sq_nonneg (‖ctr n‖ - 1)]

lemma inner_ctr_self : inner ℝ (ctr n) (ctr n) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_ctr, one_pow]

/-- Weights from the vector: `xᵢ = vᵢ + 1/c`. -/
lemma weights_eq (x : Simp n) (i : Fin (n + 2)) : x.weights i = vec x i + (cc n)⁻¹ := by
  simp

lemma ext_of_vec {x y : Simp n} (h : vec x = vec y) : x = y := by
  ext i
  rw [weights_eq x, weights_eq y, h]

/-- **Homogeneity of the gauge.** If `x - b = λ w` with `λ ≥ 0` and `w` minimal at `i₀`, then
`gauge x = -c λ w_{i₀}`. -/
lemma gauge_eq_of_vec_eq_smul (x : Simp n) (w : E n) (lam : ℝ) (hlam : 0 ≤ lam)
    (hx : vec x = lam • w) (i₀ : Fin (n + 2)) (hi₀ : ∀ j, w i₀ ≤ w j) :
    gauge x = -(cc n * lam * w i₀) := by
  have hxw : ∀ j, x.weights j = (cc n)⁻¹ + lam * w j := fun j => by
    rw [weights_eq, hx]; simp; ring
  have hmin : minW x = x.weights i₀ := minW_eq_of_le x i₀ fun j => by
    rw [hxw, hxw]; nlinarith [hi₀ j]
  rw [gauge, hmin, hxw, mul_add, mul_inv_cancel₀ cc_ne]
  ring

lemma exists_argmin (w : E n) : ∃ i₀, ∀ j, w i₀ ≤ w j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => w i
  exact ⟨i, fun j => hi ▸ Finset.inf'_le _ (Finset.mem_univ j)⟩

lemma gauge_eq_vec (x : Simp n) (i₀ : Fin (n + 2)) (hi₀ : ∀ j, vec x i₀ ≤ vec x j) :
    gauge x = -(cc n * vec x i₀) := by
  have := gauge_eq_of_vec_eq_smul x (vec x) 1 zero_le_one (one_smul _ _).symm i₀ hi₀
  rw [this, mul_one]

lemma vec_eq_zero_iff (x : Simp n) : vec x = 0 ↔ gauge x = 0 := by
  constructor
  · intro h
    have := gauge_eq_of_vec_eq_smul x 0 0 le_rfl (by rw [h, zero_smul]) 0 (fun _ => le_rfl)
    simpa using this
  · intro h
    obtain ⟨i₀, hi₀⟩ := exists_argmin (vec x)
    rw [gauge_eq_vec x i₀ hi₀, neg_eq_zero, mul_eq_zero] at h
    have h0 : vec x i₀ = 0 := h.resolve_left cc_ne
    -- every coordinate is `≥ 0` and they sum to `0`
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h0 ▸ hi₀ j)).1 (sum_vec x)
    ext j
    simpa using hall j (Finset.mem_univ j)

/-! ### The map to the sphere -/

/-- The radial part `(sin (π gauge x) / ‖x - b‖) • (x - b)`. -/
def nvec (x : Simp n) : E n := (Real.sin (π * gauge x) / ‖vec x‖) • vec x

/-- The map `Δⁿ⁺¹ → ℝⁿ⁺²` collapsing the boundary. -/
def qFun (x : Simp n) : E n := Real.cos (π * gauge x) • ctr n + nvec x

lemma norm_nvec_le (x : Simp n) : ‖nvec x‖ ≤ |Real.sin (π * gauge x)| := by
  unfold nvec
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
  by_cases h : ‖vec x‖ = 0
  · simp [h]
  · rw [div_mul_cancel₀ _ h]

lemma norm_nvec (x : Simp n) (h : vec x ≠ 0) : ‖nvec x‖ = |Real.sin (π * gauge x)| := by
  unfold nvec
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

lemma inner_ctr_nvec (x : Simp n) : inner ℝ (ctr n) (nvec x) = 0 := by
  rw [nvec, real_inner_smul_right, inner_ctr_vec, mul_zero]

lemma continuous_nvec : Continuous (nvec (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases h : vec x₀ = 0
  · -- at the barycenter the radial part tends to `0`
    have hg : gauge x₀ = 0 := (vec_eq_zero_iff x₀).1 h
    have hx₀ : nvec x₀ = 0 := by simp [nvec, h]
    rw [ContinuousAt, hx₀]
    have hs : Filter.Tendsto (fun x => Real.sin (π * gauge x)) (nhds x₀) (nhds 0) := by
      have hc : Continuous fun x : Simp n => Real.sin (π * gauge x) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_gauge)
      simpa [hg] using hc.tendsto x₀
    refine squeeze_zero_norm (a := fun x => ‖Real.sin (π * gauge x)‖)
      (fun x => (norm_nvec_le x).trans (Real.norm_eq_abs _).symm.le) ?_
    exact tendsto_norm_zero.comp hs
  · have hcv : ContinuousAt (fun x : Simp n => ‖vec x‖) x₀ :=
      (continuous_norm.comp continuous_vec).continuousAt
    refine ContinuousAt.smul (ContinuousAt.div ?_ hcv (norm_ne_zero_iff.2 h))
      continuous_vec.continuousAt
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_gauge)).continuousAt

lemma continuous_qFun : Continuous (qFun (n := n)) :=
  ((Real.continuous_cos.comp (continuous_const.mul continuous_gauge)).smul continuous_const).add
    continuous_nvec

lemma inner_ctr_qFun (x : Simp n) : inner ℝ (ctr n) (qFun x) = Real.cos (π * gauge x) := by
  rw [qFun, inner_add_right, real_inner_smul_right, inner_ctr_self, inner_ctr_nvec]
  ring

lemma norm_qFun (x : Simp n) : ‖qFun x‖ = 1 := by
  have hsq : ‖qFun x‖ ^ 2 = 1 := by
    rw [qFun, norm_add_sq_real, real_inner_smul_left, inner_ctr_nvec, norm_smul, norm_ctr]
    by_cases h : vec x = 0
    · have hg : gauge x = 0 := (vec_eq_zero_iff x).1 h
      have : nvec x = 0 := by simp [nvec, h]
      simp [this, hg]
    · rw [norm_nvec x h]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
      exact Real.cos_sq_add_sin_sq _
  have := norm_nonneg (qFun x)
  nlinarith [sq_nonneg (‖qFun x‖ - 1)]

/-- **The quotient map** `Δⁿ⁺¹ → Sⁿ⁺¹`. -/
def q (n : ℕ) : C(Simp n, Sph n) :=
  ⟨fun x => ⟨qFun x, by rw [mem_sphere_zero_iff_norm]; exact norm_qFun x⟩,
    continuous_qFun.subtype_mk _⟩

@[simp] lemma coe_q (x : Simp n) : ((q n x : Sph n) : E n) = qFun x := rfl

/-- The south pole `-ctr`, image of the boundary. -/
def south (n : ℕ) : Sph n := ⟨-ctr n, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_ctr]⟩

/-- The north pole `ctr`, image of the barycenter. -/
def north (n : ℕ) : Sph n := ⟨ctr n, by rw [mem_sphere_zero_iff_norm, norm_ctr]⟩

lemma north_ne_south : north n ≠ south n := by
  intro h
  have h1 := congrArg (fun y : Sph n => inner ℝ (ctr n) (y : E n)) h
  simp only [north, south, inner_neg_right, inner_ctr_self] at h1
  norm_num at h1

lemma q_of_mem_boundary {x : Simp n} (hx : x ∈ boundarySet (n + 1)) : q n x = south n := by
  have hg : gauge x = 1 := (gauge_eq_one_iff x).2 hx
  apply Subtype.ext
  simp [qFun, nvec, hg, south]

/-- The barycenter. -/
def bary (n : ℕ) : Simp n :=
  ofFun (fun _ => (cc n)⁻¹) (fun _ => (inv_pos.2 cc_pos).le) sum_inv_cc

lemma vec_bary : vec (bary n) = 0 := by
  ext i; simp [bary]

lemma q_bary : q n (bary n) = north n := by
  have hg : gauge (bary n) = 0 := (vec_eq_zero_iff _).1 vec_bary
  apply Subtype.ext
  simp [qFun, nvec, hg, vec_bary, north]

/-! ### Fibres -/

lemma gauge_lt_one_of_ne {x : Simp n} (hx : x ∉ boundarySet (n + 1)) : gauge x < 1 :=
  lt_of_le_of_ne (gauge_le_one x) fun h => hx ((gauge_eq_one_iff x).1 h)

lemma gauge_eq_of_q_eq {x y : Simp n} (h : q n x = q n y) : gauge x = gauge y := by
  have h1 := congrArg (fun z : Sph n => inner ℝ (ctr n) (z : E n)) h
  simp only [coe_q, inner_ctr_qFun] at h1
  have hmem : ∀ z : Simp n, π * gauge z ∈ Set.Icc 0 π := fun z =>
    ⟨mul_nonneg pi_pos.le (gauge_nonneg z), by nlinarith [gauge_le_one z, pi_pos]⟩
  have := Real.injOn_cos (hmem x) (hmem y) h1
  exact mul_left_cancel₀ pi_pos.ne' this

/-- **Fibres of the quotient map**: exactly the points of the interior, and the boundary. -/
theorem q_eq_iff (x y : Simp n) :
    q n x = q n y ↔ x = y ∨ (x ∈ boundarySet (n + 1) ∧ y ∈ boundarySet (n + 1)) := by
  constructor
  · intro h
    have hg := gauge_eq_of_q_eq h
    by_cases hb : x ∈ boundarySet (n + 1)
    · right
      refine ⟨hb, (gauge_eq_one_iff y).1 ?_⟩
      rw [← hg]; exact (gauge_eq_one_iff x).2 hb
    left
    by_cases h0 : gauge x = 0
    · apply ext_of_vec
      rw [(vec_eq_zero_iff x).2 h0, (vec_eq_zero_iff y).2 (hg ▸ h0)]
    -- `0 < gauge < 1`
    have hlt : gauge x < 1 := gauge_lt_one_of_ne hb
    have hpos : 0 < gauge x := lt_of_le_of_ne (gauge_nonneg x) (Ne.symm h0)
    have hs : 0 < Real.sin (π * gauge x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hpos) (by nlinarith [pi_pos])
    have hvx : vec x ≠ 0 := fun h' => h0 ((vec_eq_zero_iff x).1 h')
    have hvy : vec y ≠ 0 := fun h' => h0 (hg ▸ (vec_eq_zero_iff y).1 h')
    have hn : nvec x = nvec y := by
      have h2 := congrArg (fun z : Sph n => (z : E n)) h
      simp only [coe_q, qFun, hg] at h2
      exact add_left_cancel h2
    have hnx := norm_ne_zero_iff.2 hvx
    have hny := norm_ne_zero_iff.2 hvy
    -- `vec x = λ • vec y` with `λ = ‖vec x‖ / ‖vec y‖`
    set lam := ‖vec x‖ / ‖vec y‖ with hlam
    have hlampos : 0 < lam := div_pos (norm_pos_iff.2 hvx) (norm_pos_iff.2 hvy)
    have hxy : vec x = lam • vec y := by
      unfold nvec at hn
      rw [hg] at hn
      have hs' : Real.sin (π * gauge y) ≠ 0 := hg ▸ hs.ne'
      have := congrArg (fun v => (‖vec x‖ / Real.sin (π * gauge y)) • v) hn
      simp only [smul_smul] at this
      rwa [show ‖vec x‖ / Real.sin (π * gauge y) * (Real.sin (π * gauge y) / ‖vec x‖) = 1 by
          field_simp, one_smul,
        show ‖vec x‖ / Real.sin (π * gauge y) * (Real.sin (π * gauge y) / ‖vec y‖) = lam by
          rw [hlam]; field_simp] at this
    obtain ⟨i₀, hi₀⟩ := exists_argmin (vec y)
    have h1 := gauge_eq_of_vec_eq_smul x (vec y) lam hlampos.le hxy i₀ hi₀
    have h2 := gauge_eq_vec y i₀ hi₀
    have hl1 : lam = 1 := by
      have hgy : gauge y ≠ 0 := hg ▸ h0
      have : gauge x = lam * gauge y := by rw [h1, h2]; ring
      rw [hg] at this
      have := mul_right_cancel₀ hgy (this.symm.trans (one_mul _).symm)
      exact this
    apply ext_of_vec
    rw [hxy, hl1, one_smul]
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [q_of_mem_boundary hx, q_of_mem_boundary hy]

/-! ### Surjectivity -/

/-- The vertex `0`, a boundary point (`n + 2 ≥ 2` vertices). -/
lemma single_mem_boundary : (StdSimplex.single 0 : Simp n) ∈ boundarySet (n + 1) :=
  ⟨1, by simp⟩

theorem q_surjective : Function.Surjective (q n) := by
  rintro ⟨y, hy⟩
  rw [mem_sphere_zero_iff_norm] at hy
  set a := inner ℝ (ctr n) y with ha
  set w : E n := y - a • ctr n with hw
  have hyw : y = a • ctr n + w := by rw [hw]; abel
  have hcw : inner ℝ (ctr n) w = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, inner_ctr_self, ← ha]; ring
  have hnorm : a ^ 2 + ‖w‖ ^ 2 = 1 := by
    have := norm_add_sq_real (a • ctr n) w
    rw [← hyw, hy, real_inner_smul_left, hcw, norm_smul, norm_ctr] at this
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs] at this
    linarith
  by_cases hw0 : w = 0
  · have ha2 : (a - 1) * (a + 1) = 0 := by
      have : a ^ 2 = 1 := by simpa [hw0] using hnorm
      ring_nf; linarith
    rcases mul_eq_zero.1 ha2 with h | h
    · refine ⟨bary n, ?_⟩
      rw [q_bary]
      apply Subtype.ext
      change ctr n = y
      rw [hyw, hw0, show a = 1 by linarith, one_smul, add_zero]
    · refine ⟨.single 0, ?_⟩
      rw [q_of_mem_boundary single_mem_boundary]
      apply Subtype.ext
      change -ctr n = y
      rw [hyw, hw0, show a = -1 by linarith, neg_one_smul, add_zero]
  · -- the generic point: `θ = arccos a ∈ (0, π)`, direction `w / ‖w‖`
    have hsum : ∑ i, w i = 0 := by
      rw [inner_ctr] at hcw
      exact (mul_eq_zero.1 hcw).resolve_left (inv_ne_zero (Real.sqrt_pos.2 cc_pos).ne')
    obtain ⟨i₀, hi₀⟩ := exists_argmin w
    have hneg : w i₀ < 0 := by
      by_contra hc
      push Not at hc
      apply hw0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc.trans (hi₀ j))).1 hsum
      ext j
      simpa using hall j (Finset.mem_univ j)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have ha1 : a < 1 := by nlinarith
    have ha2 : -1 < a := by nlinarith
    set θ := Real.arccos a with hθ
    have hθpos : 0 < θ := Real.arccos_pos.2 ha1
    have hθlt : θ < π := Real.arccos_lt_pi.2 ha2
    set t := θ / π with ht
    have htpos : 0 < t := div_pos hθpos pi_pos
    have htle : t ≤ 1 := (div_le_one pi_pos).2 hθlt.le
    have hcw0 : 0 < -(cc n * w i₀) := by nlinarith [cc_pos (n := n)]
    set lam := t / -(cc n * w i₀) with hlam
    have hlampos : 0 < lam := div_pos htpos hcw0
    have hlw : lam * w i₀ = -(t * (cc n)⁻¹) := by
      rw [hlam]; field_simp [cc_ne (n := n), hneg.ne]
    let x : Simp n :=
      ofFun (fun i => (cc n)⁻¹ + lam * w i)
        (fun i => by
          have h1 : lam * w i₀ ≤ lam * w i := mul_le_mul_of_nonneg_left (hi₀ i) hlampos.le
          have h2 : t * (cc n)⁻¹ ≤ (cc n)⁻¹ :=
            mul_le_of_le_one_left (inv_pos.2 cc_pos).le htle
          linarith)
        (by rw [Finset.sum_add_distrib, sum_inv_cc, ← Finset.mul_sum, hsum, mul_zero, add_zero])
    have hvx : vec x = lam • w := by
      ext i; simp [x]
    have hgx : gauge x = t := by
      rw [gauge_eq_of_vec_eq_smul x w lam hlampos.le hvx i₀ hi₀, mul_assoc, hlw]
      field_simp [cc_ne (n := n)]
    have hπt : π * gauge x = θ := by rw [hgx, ht]; field_simp
    refine ⟨x, Subtype.ext ?_⟩
    change qFun x = y
    have hsin : Real.sin θ = ‖w‖ := by
      rw [hθ, Real.sin_arccos, show 1 - a ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
    rw [qFun, nvec, hπt, hθ, Real.cos_arccos ha2.le ha1.le, ← hθ, hsin, hvx, norm_smul,
      Real.norm_eq_abs, abs_of_pos hlampos, smul_smul,
      show ‖w‖ / (lam * ‖w‖) * lam = 1 by field_simp, one_smul, hyw]

/-- `q` is a quotient map (continuous surjection from a compact space to a Hausdorff space). -/
theorem isQuotientMap_q : Topology.IsQuotientMap (q n) :=
  .of_surjective_continuous q_surjective (q n).continuous

/-! ### `Δⁿ⁺¹/∂Δⁿ⁺¹ ≃ₜ Sⁿ⁺¹` -/

/-- The relation collapsing `∂Δⁿ⁺¹` to a point. -/
def boundarySetoid (n : ℕ) : Setoid (Simp n) where
  r x y := x = y ∨ (x ∈ boundarySet (n + 1) ∧ y ∈ boundarySet (n + 1))
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    · rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy', hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- The map induced by `q` on the quotient. -/
def quotientMap (n : ℕ) : C(Quotient (boundarySetoid n), Sph n) :=
  ⟨Quotient.lift (q n) fun x y h => (q_eq_iff x y).2 h,
    continuous_quot_lift _ (q n).continuous⟩

lemma quotientMap_bijective : Function.Bijective (quotientMap n) := by
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    exact Quotient.sound ((q_eq_iff x y).1 h)
  · obtain ⟨x, rfl⟩ := q_surjective y
    exact ⟨Quotient.mk _ x, rfl⟩

/-- **`Δⁿ⁺¹/∂Δⁿ⁺¹` is homeomorphic to the standard sphere `Sⁿ⁺¹`** (compact quotient, Hausdorff
sphere). -/
def quotientHomeomorph (n : ℕ) : Quotient (boundarySetoid n) ≃ₜ Sph n :=
  (quotientMap n).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ quotientMap_bijective)

@[simp] lemma quotientHomeomorph_mk (x : Simp n) :
    quotientHomeomorph n (Quotient.mk _ x) = q n x := rfl

end SphereQuotient

end NaturalCoherence
