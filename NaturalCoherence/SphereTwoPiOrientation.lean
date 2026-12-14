import NaturalCoherence.SphereTwoPi

/-!
# The orientation of the quotient simplex `Δ² → S²`

`ActualSpheres.sigma 1` is the pointed `2`-simplex of `Sing S²` given by the actual quotient map
`q 1 : Δ² → S²` of `SphereQuotient.lean` (collapsing `∂Δ²` to the south pole `-ctr`). We compute
its Hopf degree for the explicit frame

* `bS 0 = -(1, 1, 1)/√3` (the south pole),
* `bS 1 = (2, -1, -1)/√6`,
* `bS 2 = (0, 1, -1)/√2`,

by writing down an explicit lift through the Hopf map,
`L x = (sin(π g/2) ⟪n̂, bS 1⟫, -sin(π g/2) ⟪n̂, bS 2⟫, cos(π g/2), 0)` with `g` the gauge and `n̂` the
unit radial direction, and computing the winding of its boundary circle loop: each of the three
edges contributes `-2π/3` (a path in an open half plane, whose angle is a difference of arguments).

* `deg_sigmaS : deg sigmaS = -1` where `sigmaS` is `sigma 1` viewed at `pt (base bS)`. This raw
  degree is specific to the frame `bS`; its dependence on the frame is not formalised.
* `pi2EquivS : HomotopyClasses (Sing S²) 2 (pt (south 1)) ≃ ℤ` with `[sigma 1] ↦ 1`
  (the negated Hopf degree for `bS`, i.e. a normalised coordinate, distinct from the raw degree
  `-1`), a bijection of pointed sets, not a group isomorphism. Nothing here concerns unitors or
  `π₃ (S³)`.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval
open Real (pi)

set_option autoImplicit false

noncomputable section

namespace NaturalCoherence

namespace SphereTwoPi

open SphereQuotient SingularRelHomotopy SingularLoops IntervalExample HopfBundle CircleWinding
  ActualSpheres Geometric

/-! ### Angles of paths in a half plane -/

/-- A circle path staying in the open half plane `Re (w z) > 0` has angle
`arg (w γ 1) - arg (w γ 0)`. -/
lemma angle_eq_of_re_pos (γ : C(I, Circle)) (w : Circle)
    (h : ∀ s, 0 < ((w * γ s : Circle) : ℂ).re) :
    angle γ = Complex.arg ((w * γ 1 : Circle) : ℂ) - Complex.arg ((w * γ 0 : Circle) : ℂ) := by
  have hc : Continuous fun s => Complex.arg ((w * γ s : Circle) : ℂ) := by
    rw [continuous_iff_continuousAt]
    intro s
    exact ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (h s))))
      ((by fun_prop : Continuous fun s => ((w * γ s : Circle) : ℂ)).continuousAt)
  rw [angle_eq (θ := ⟨fun s => Complex.arg ((w * γ s : Circle) : ℂ) - Complex.arg (w : ℂ),
    hc.sub continuous_const⟩) fun s => ?_]
  · simp only [ContinuousMap.coe_mk]; ring
  · change Circle.exp (Complex.arg ((w * γ s : Circle) : ℂ) - Complex.arg (w : ℂ)) = γ s
    rw [Circle.exp_sub, Circle.exp_arg, Circle.exp_arg, mul_div_cancel_left]

/-! ### The frame -/

lemma inner3 (x y : E 1) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- `√2`, `√3`. -/
abbrev s2 : ℝ := √2
abbrev s3 : ℝ := √3

lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s2_pos : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
lemma s3_pos : 0 < s3 := Real.sqrt_pos.2 (by norm_num)

/-- The three frame vectors. -/
def wS : Fin 3 → E 1 := ![mk3' (-1 / s3) (-1 / s3) (-1 / s3),
  mk3' (2 / (s2 * s3)) (-1 / (s2 * s3)) (-1 / (s2 * s3)), mk3' 0 (1 / s2) (-1 / s2)]

lemma orthonormal_wS : Orthonormal ℝ wS := by
  rw [orthonormal_iff_ite]
  have h2 := s2_sq
  have h3 := s3_sq
  have p2 := s2_pos.ne'
  have p3 := s3_pos.ne'
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [wS, inner3]
  all_goals first
    | (left; rw [norm3_eq_one_iff_N3]; simp only [N3, mk3'_0, mk3'_1, mk3'_2]; field_simp; nlinarith)
    | (field_simp; ring)

/-- **The explicit frame** at the south pole. -/
def bS : OrthonormalBasis (Fin 3) ℝ (E 1) :=
  (Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (ι := Fin 3) (by simp)
    (v := wS) (s := Set.univ) (orthonormal_wS.comp _ Subtype.val_injective)).choose

lemma bS_apply (i : Fin 3) : bS i = wS i :=
  (Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (ι := Fin 3) (by simp)
    (v := wS) (s := Set.univ) (orthonormal_wS.comp _ Subtype.val_injective)).choose_spec i
    (Set.mem_univ i)

lemma ctr_one_apply (i : Fin 3) : SphereQuotient.ctr 1 i = 1 / s3 := by
  have : cc 1 = 3 := by norm_num [cc]
  simp [SphereQuotient.ctr, this]

lemma base_bS : base bS = south 1 := by
  apply Subtype.ext
  change bS 0 = -SphereQuotient.ctr 1
  rw [bS_apply]
  apply ext3' <;> simp only [PiLp.neg_apply, ctr_one_apply] <;> simp [wS] <;> ring

lemma inner_bS_ctr (i : Fin 3) :
    inner ℝ (bS i) (SphereQuotient.ctr 1) = if i = 0 then -1 else 0 := by
  have h2 := s2_sq
  have h3 := s3_sq
  have p2 := s2_pos.ne'
  have p3 := s3_pos.ne'
  rw [bS_apply, inner3, ctr_one_apply, ctr_one_apply, ctr_one_apply]
  fin_cases i <;> simp [wS] <;> field_simp <;> nlinarith

/-! ### The explicit lift of the quotient map -/

/-- The half-angle radial part `(sin (π g / 2) / ‖vec x‖) • vec x`. -/
def mvec (x : D2) : E 1 := (Real.sin (Real.pi * SphereQuotient.gauge x / 2) / ‖vec x‖) • vec x

lemma continuous_mvec : Continuous mvec := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases h : vec x₀ = 0
  · have hg : SphereQuotient.gauge x₀ = 0 := (vec_eq_zero_iff x₀).1 h
    have hx₀ : mvec x₀ = 0 := by simp [mvec, h]
    rw [ContinuousAt, hx₀]
    have hs : Filter.Tendsto (fun x => Real.sin (Real.pi * SphereQuotient.gauge x / 2)) (nhds x₀) (nhds 0) := by
      have hc : Continuous fun x : D2 => Real.sin (Real.pi * SphereQuotient.gauge x / 2) :=
        Real.continuous_sin.comp ((continuous_const.mul SphereQuotient.continuous_gauge).div_const _)
      simpa [hg] using hc.tendsto x₀
    refine squeeze_zero_norm (a := fun x => ‖Real.sin (Real.pi * SphereQuotient.gauge x / 2)‖) (fun x => ?_) ?_
    · unfold mvec
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_norm]
      by_cases h' : ‖vec x‖ = 0
      · simp [h']
      · rw [div_mul_cancel₀ _ h']
    · exact tendsto_norm_zero.comp hs
  · have hcv : ContinuousAt (fun x : D2 => ‖vec x‖) x₀ :=
      (continuous_norm.comp continuous_vec).continuousAt
    refine ContinuousAt.smul (ContinuousAt.div ?_ hcv (norm_ne_zero_iff.2 h))
      continuous_vec.continuousAt
    exact (Real.continuous_sin.comp ((continuous_const.mul SphereQuotient.continuous_gauge).div_const _)).continuousAt

lemma sin_half_nonneg (x : D2) : 0 ≤ Real.sin (Real.pi * SphereQuotient.gauge x / 2) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · have := SphereQuotient.gauge_nonneg x; positivity
  · have := SphereQuotient.gauge_le_one x; nlinarith [Real.pi_pos]

lemma norm_mvec (x : D2) : ‖mvec x‖ = Real.sin (Real.pi * SphereQuotient.gauge x / 2) := by
  by_cases h : vec x = 0
  · have hg : SphereQuotient.gauge x = 0 := (vec_eq_zero_iff x).1 h
    simp [mvec, h, hg]
  · unfold mvec
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h),
      abs_of_nonneg (sin_half_nonneg x)]

lemma nvec_eq (x : D2) : nvec x = (2 * Real.cos (Real.pi * SphereQuotient.gauge x / 2)) • mvec x := by
  rw [nvec, mvec, smul_smul]
  congr 1
  have e := Real.sin_two_mul (Real.pi * SphereQuotient.gauge x / 2)
  rw [show 2 * (Real.pi * SphereQuotient.gauge x / 2) = Real.pi * SphereQuotient.gauge x by ring] at e
  rw [e]
  ring

/-- The coordinates `⟪bS i, mvec x⟫`. -/
def mu (i : Fin 3) (x : D2) : ℝ := inner ℝ (bS i) (mvec x)

lemma continuous_mu (i : Fin 3) : Continuous (mu i) :=
  continuous_const.inner continuous_mvec

lemma mu_zero (x : D2) : mu 0 x = 0 := by
  have h0 : bS 0 = -SphereQuotient.ctr 1 := congrArg Subtype.val base_bS
  rw [mu, h0, mvec, inner_neg_left, real_inner_smul_right, inner_ctr_vec, mul_zero, neg_zero]

lemma mu_sq (x : D2) : mu 1 x ^ 2 + mu 2 x ^ 2 = Real.sin (Real.pi * SphereQuotient.gauge x / 2) ^ 2 := by
  have h := nsq3 (bS.repr (mvec x))
  rw [LinearIsometryEquiv.norm_map, norm_mvec] at h
  simp only [OrthonormalBasis.repr_apply_apply] at h
  rw [h]
  change _ = mu 0 x ^ 2 + mu 1 x ^ 2 + mu 2 x ^ 2
  rw [mu_zero]; ring

/-- **The explicit Hopf lift** of the quotient map `q 1`. -/
def liftS (x : D2) : E 2 := mk4 (mu 1 x) (-mu 2 x) (Real.cos (Real.pi * SphereQuotient.gauge x / 2)) 0

lemma N4_liftS (x : D2) : N4 (liftS x) = 1 := by
  simp only [N4, liftS, mk4_0, mk4_1, mk4_2, mk4_3]
  have := mu_sq x
  have := Real.sin_sq_add_cos_sq (Real.pi * SphereQuotient.gauge x / 2)
  nlinarith

/-- The lift as a map `Δ² → S³`. -/
lemma liftS_mem (x : D2) : liftS x ∈ Sph 2 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_N4]; exact N4_liftS x

def liftC : C(D2, Sph 2) :=
  ⟨fun x => ⟨liftS x, liftS_mem x⟩,
    (continuous_mk4 (continuous_mu 1) (continuous_mu 2).neg
      (Real.continuous_cos.comp ((continuous_const.mul SphereQuotient.continuous_gauge).div_const _))
      continuous_const).subtype_mk liftS_mem⟩

lemma hopfS_liftC (x : D2) : hopfS bS (liftC x) = q 1 x := by
  apply Subtype.ext
  change hopf bS (liftS x) = qFun x
  rw [hopf_eq_iff]
  have hrep : ∀ i, bS.repr (qFun x) i = Real.cos (Real.pi * SphereQuotient.gauge x) * (if i = 0 then -1 else 0) +
      2 * Real.cos (Real.pi * SphereQuotient.gauge x / 2) * mu i x := fun i => by
    rw [OrthonormalBasis.repr_apply_apply, qFun, inner_add_right, real_inner_smul_right,
      inner_bS_ctr, nvec_eq, real_inner_smul_right]
    rfl
  have hc : Real.cos (Real.pi * SphereQuotient.gauge x) =
      Real.cos (Real.pi * SphereQuotient.gauge x / 2) ^ 2 - Real.sin (Real.pi * SphereQuotient.gauge x / 2) ^ 2 := by
    have e := Real.cos_two_mul (Real.pi * SphereQuotient.gauge x / 2)
    rw [show 2 * (Real.pi * SphereQuotient.gauge x / 2) = Real.pi * SphereQuotient.gauge x by ring] at e
    rw [e]
    have := Real.sin_sq_add_cos_sq (Real.pi * SphereQuotient.gauge x / 2)
    linarith
  have hs := mu_sq x
  apply ext3'
  · rw [hrep]; simp only [hopfR, liftS, mk3'_0, mk4_0, mk4_1, mk4_2, mk4_3, mu_zero]
    simp only [ite_true, mul_zero, add_zero]
    rw [hc]; nlinarith
  · rw [hrep]; simp only [hopfR, liftS, mk3'_1, mk4_0, mk4_1, mk4_2, mk4_3]
    simp; ring
  · rw [hrep]; simp only [hopfR, liftS, mk3'_2, mk4_0, mk4_1, mk4_2, mk4_3]
    simp; ring

/-! ### The boundary circle loop of the explicit lift -/

lemma isFib_liftC : IsFib bS liftC := fun x hx => by
  rw [hopfS_liftC, q_of_mem_boundary hx, base_bS]

/-- The unnormalised circle coordinate on the boundary. -/
def Zc (x : D2) : ℂ := ⟨2 * x.weights 0 - x.weights 1 - x.weights 2, -s3 * (x.weights 1 - x.weights 2)⟩

lemma inner_bS_vec (i : Fin 3) (x : D2) :
    inner ℝ (bS i) (vec x) = ![-(1 / s3) * (x.weights 0 + x.weights 1 + x.weights 2 - 3 * (cc 1)⁻¹),
      (2 * x.weights 0 - x.weights 1 - x.weights 2) / (s2 * s3),
      (x.weights 1 - x.weights 2) / s2] i := by
  rw [bS_apply, inner3]
  fin_cases i <;> simp [wS, vec] <;> ring

lemma coe_circAt_liftC (x : D2) (hx : x ∈ boundarySet 2) :
    (circAt bS isFib_liftC x hx : ℂ) = ((1 / (s2 * s3 * ‖vec x‖) : ℝ) : ℂ) * Zc x := by
  have hg : SphereQuotient.gauge x = 1 := (gauge_eq_one_iff x).2 hx
  have hN : ‖vec x‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
    absurd ((vec_eq_zero_iff x).1 h) (by rw [hg]; norm_num)
  have p2 := s2_pos.ne'
  have p3 := s3_pos.ne'
  have hm : ∀ i, mu i x = inner ℝ (bS i) (vec x) / ‖vec x‖ := fun i => by
    rw [mu, mvec, real_inner_smul_right, hg, show Real.pi * 1 / 2 = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    ring
  rw [coe_circAt]
  apply Complex.ext
  · simp only [Complex.re_ofReal_mul, Zc]
    change mu 1 x = _
    rw [hm, inner_bS_vec]
    simp
    field_simp
  · simp only [Complex.im_ofReal_mul, Zc]
    change -mu 2 x = _
    rw [hm, inner_bS_vec]
    simp
    field_simp

lemma arg_one_add (c : ℝ) (hc : c = s3 ∨ c = -s3) :
    Complex.arg ⟨1, c⟩ = if c = s3 then Real.pi / 3 else -(Real.pi / 3) := by
  have h3 := s3_pos
  rcases hc with rfl | rfl
  · rw [ite_eq_left rfl]
    have : (⟨1, s3⟩ : ℂ) = ((2 : ℝ) : ℂ) *
        (Complex.cos ((Real.pi / 3 : ℝ) : ℂ) + Complex.sin ((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
      apply Complex.ext
      · simp
      · simp; ring
    rw [this, Complex.arg_mul_cos_add_sin_mul_I two_pos]
    constructor <;> linarith [Real.pi_pos]
  · rw [ite_eq_right (by linarith)]
    have : (⟨1, -s3⟩ : ℂ) = ((2 : ℝ) : ℂ) *
        (Complex.cos ((-(Real.pi / 3) : ℝ) : ℂ) + Complex.sin ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      apply Complex.ext
      · simp
      · simp; ring
    rw [this, Complex.arg_mul_cos_add_sin_mul_I two_pos]
    constructor <;> linarith [Real.pi_pos]

/-- **Each edge contributes `-2π/3`.** -/
lemma angle_edge (e : C(I, D2)) (he : ∀ s, e s ∈ boundarySet 2) (w : Circle)
    (hw : ∀ s : I, (w : ℂ) * Zc (e s) = ⟨1, s3 * (1 - 2 * s)⟩) :
    angle (edgeC bS isFib_liftC e he) = -(2 * Real.pi / 3) := by
  have key : ∀ s, ((w * edgeC bS isFib_liftC e he s : Circle) : ℂ) =
      ((1 / (s2 * s3 * ‖vec (e s)‖) : ℝ) : ℂ) * ⟨1, s3 * (1 - 2 * s)⟩ := fun s => by
    rw [Circle.coe_mul, edgeC_apply, coe_circAt_liftC, mul_left_comm, hw]
  have hr : ∀ s, 0 < 1 / (s2 * s3 * ‖vec (e s)‖) := fun s => by
    have hg : SphereQuotient.gauge (e s) = 1 := (gauge_eq_one_iff _).2 (he s)
    have hN : 0 < ‖vec (e s)‖ := norm_pos_iff.2 fun h =>
      absurd ((vec_eq_zero_iff _).1 h) (by rw [hg]; norm_num)
    have := s2_pos
    have := s3_pos
    positivity
  rw [angle_eq_of_re_pos _ w fun s => by rw [key, Complex.re_ofReal_mul]; simpa using hr s,
    key, key, Complex.arg_real_mul _ (hr 1), Complex.arg_real_mul _ (hr 0)]
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, sub_zero]
  rw [show s3 * (1 - 2) = -s3 by ring, arg_one_add _ (Or.inr rfl), arg_one_add _ (Or.inl rfl),
    ite_eq_left rfl, ite_eq_right (by linarith [s3_pos])]
  ring

lemma coe_exp_pi_div_three : (Circle.exp (Real.pi / 3) : ℂ) = ⟨1 / 2, s3 / 2⟩ := by
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

lemma coe_exp_neg_pi_div_three : (Circle.exp (-(Real.pi / 3)) : ℂ) = ⟨1 / 2, -s3 / 2⟩ := by
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]; ring

lemma coe_exp_pi : (Circle.exp Real.pi : ℂ) = ⟨-1, 0⟩ := by
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi]

/-- **The boundary loop of the explicit lift winds `-1` times.** -/
theorem angle_loopC_liftC : angle (loopC bS isFib_liftC) = -1 * (2 * Real.pi) := by
  have h3 := s3_sq
  rw [angle_loopC,
    angle_edge _ _ (Circle.exp (Real.pi / 3)) fun s => ?_,
    angle_edge _ _ (Circle.exp Real.pi) fun s => ?_,
    angle_edge _ _ (Circle.exp (-(Real.pi / 3))) fun s => ?_]
  · ring
  · obtain ⟨a, b, c⟩ := e20_weights s
    rw [coe_exp_neg_pi_div_three]
    apply Complex.ext
    · simp [Zc, a, b, c]; linear_combination (-((s : ℝ) - 1) / 2) * h3
    · simp [Zc, a, b, c]; ring
  · obtain ⟨a, b, c⟩ := e12_weights s
    rw [coe_exp_pi]
    apply Complex.ext
    · simp [Zc, a, b, c]
    · simp [Zc, a, b, c]; ring
  · obtain ⟨a, b, c⟩ := e01_weights s
    rw [coe_exp_pi_div_three]
    apply Complex.ext
    · simp [Zc, a, b, c]; linear_combination ((s : ℝ) / 2) * h3
    · simp [Zc, a, b, c]; ring

/-! ### The degree of the quotient simplex -/

/-- Transport of pointed `2`-simplices of `Sing S²` along an equality of base points. -/
def castPt {y y' : Sph 1} (h : y = y') (f : (toSSet.obj (SphT 1)).PtSimplex 2 (pt y)) :
    (toSSet.obj (SphT 1)).PtSimplex 2 (pt y') :=
  cast (congrArg (fun y : Sph 1 => (toSSet.obj (SphT 1)).PtSimplex 2 (pt y)) h) f

lemma cont_castPt {y y' : Sph 1} (h : y = y') (f : (toSSet.obj (SphT 1)).PtSimplex 2 (pt y)) :
    cont (castPt h f).map = cont f.map := by
  subst h; rfl

/-- Transport of homotopy classes along an equality of base points. -/
def castClass {y y' : Sph 1} (h : y = y') :
    HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt y) ≃ HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt y') :=
  Equiv.cast (congrArg (fun y : Sph 1 => HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt y)) h)

lemma castClass_mk {y y' : Sph 1} (h : y = y') (f : (toSSet.obj (SphT 1)).PtSimplex 2 (pt y)) :
    castClass h (HomotopyClasses.mk f) = HomotopyClasses.mk (castPt h f) := by
  subst h; rfl

lemma castClass_one {y y' : Sph 1} (h : y = y') :
    castClass h HomotopyClasses.one = HomotopyClasses.one := by
  subst h; rfl

/-- The quotient simplex `sigma 1` regarded at the base point of the frame `bS`. -/
def sigmaS : Pt2 bS := castPt base_bS.symm (sigma 1)

/-- **The Hopf degree of the quotient simplex `Δ² → S²` is `-1`** for the frame `bS`. -/
theorem deg_sigmaS : deg sigmaS = -1 := by
  have hL : ∀ x, hopfS bS (liftC x) = cont sigmaS.map x := fun x => by
    rw [hopfS_liftC, sigmaS, cont_castPt, cont_sigma]
  rw [deg_eq_of_lift sigmaS hL]
  exact wind_eq_of_angle_eq (by rw [angle_loopC_liftC]; push_cast; ring)

/-- **The pointed `2`-classes of `Sing S²` at south are in bijection with `ℤ`**, normalised so that the class of the quotient simplex
`sigma 1 : Δ² → S²` goes to `1` (`pi2EquivS_sigma`) and the constant class to `0`
(`pi2EquivS_one`). It is the negated Hopf degree for the frame `bS`. This is a bijection of
pointed sets; `HomotopyClasses` has no group structure here, so it is not a group isomorphism. -/
def pi2EquivS : HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt (south 1)) ≃ ℤ :=
  (castClass base_bS.symm).trans ((pi2Equiv bS).trans (Equiv.neg ℤ))

theorem pi2EquivS_sigma : pi2EquivS (HomotopyClasses.mk (sigma 1)) = 1 := by
  simp only [pi2EquivS, Equiv.trans_apply, castClass_mk, pi2Equiv_apply, degClass_mk,
    Equiv.neg_apply]
  rw [← sigmaS, deg_sigmaS, neg_neg]

theorem pi2EquivS_one : pi2EquivS HomotopyClasses.one = 0 := by
  simp only [pi2EquivS, Equiv.trans_apply, castClass_one, pi2Equiv_apply, degClass_one,
    Equiv.neg_apply, neg_zero]

/-- The class of the quotient simplex is not the base point (unconditionally). -/
theorem sigma_one_class_ne_one :
    HomotopyClasses.mk (sigma 1) ≠
      (HomotopyClasses.one : HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt (south 1))) := by
  intro h
  have := congrArg pi2EquivS h
  rw [pi2EquivS_sigma, pi2EquivS_one] at this
  exact one_ne_zero this

/-- Every class is the class `pi2EquivS.symm n` of a unique integer `n`; in particular the
quotient simplex corresponds to `1`. -/
theorem pi2EquivS_symm_one : pi2EquivS.symm 1 = HomotopyClasses.mk (sigma 1) := by
  rw [Equiv.symm_apply_eq, pi2EquivS_sigma]

end SphereTwoPi

end NaturalCoherence
