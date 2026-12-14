import NaturalCoherence.SphereQuotient

/-!
# The Hopf circle bundle `S³ → S²`: explicit formulas, local sections and lifting

`S³ = Sph 2 ⊆ ℝ⁴ = E 2` and `S² = Sph 1 ⊆ ℝ³ = E 1` are the standard unit spheres of
`SphereQuotient`. A vector `v ∈ ℝ⁴` is read as the pair of complex numbers
`z = v₀ + i v₁`, `w = v₂ + i v₃`. Everything below is explicit real polynomial algebra.

* `hopfR v = (|z|² - |w|², 2 Re (z̄ w), 2 Im (z̄ w))`, with `‖hopfR v‖ = ‖v‖²` (`norm_hopfR`).
* `proj x v`: for `x ∈ ℝ³`, the matrix `(1 + x₀ σ₃ + x₁ σ₁ + x₂ σ₂) / 2` (Pauli matrices) acting
  on `(z, w)`. For a unit vector `x` it is the orthogonal projection onto the complex line of `ℂ²`
  over `x`: it is idempotent (`proj_proj`), it fixes every vector over `x` (`proj_hopfR_self`),
  every vector it fixes lies over `x` (`hopfR_eq_of_proj_eq`), and
  `‖proj y u‖² = ‖u‖² (1 + ⟪x, y⟫) / 2` when `u` lies over `x` (`nsq_proj_of_fix`).
* `phase l v`: the circle action `(z, w) ↦ (l z, l w)`; `hopfR (phase l v) = |l|² hopfR v`.
  `herm v w`: the Hermitian product; for a unit `v` every `w` over `hopfR v` is
  `phase (herm v w) v` (`eq_phase_of_hopfR_eq`), so **the fibres are exactly the circle orbits**.
* `suMul a b`, `suMulStar a b`: multiplication by the `SU(2)` matrix with first column `a` and by
  its adjoint. `suMul a (suMulStar a b) = ‖a‖² • b`, `suMulStar a a = (‖a‖², 0, 0, 0)`.
* A frame is an orthonormal basis `b` of `ℝ³`; `hopf b v = b.repr.symm (hopfR v)` and
  `hopfS b : C(S³, S²)`. The fibre of `hopfS b` over the base point `b 0` is the circle
  `{v₂ = v₃ = 0}` (`mem_fiber_iff`).
* `localSection`: explicit continuous sections of `hopfS b` over `S² ∖ {-y₀}`, for every `y₀`.
* **`exists_lift`**: let `K` be compact and contractible to `c` by `Φ : I × K → K` with
  `Φ (0, ·) = c`, `Φ (1, ·) = id`, `Φ (·, c) = c`. Every continuous `h : K → S²` has a continuous
  lift `L : K → S³` (`hopfS b ∘ L = h`) with any prescribed `L c` over `h c`. The lift is
  `x ↦ normalize (proj (h xₙ) ⋯ proj (h x₁) L(c))` along `x_j = Φ (j/N, x)`, with `N` so large
  (uniform continuity, `exists_uniform_delta`) that consecutive points are never antipodal.
-/

open Real
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace HopfBundle

open SphereQuotient

/-! ### Coordinates -/

/-- The vector of `ℝ⁴` with the given coordinates. -/
def mk4 (a b c d : ℝ) : E 2 := WithLp.toLp 2 ![a, b, c, d]

/-- The vector of `ℝ³` with the given coordinates. -/
def mk3' (a b c : ℝ) : E 1 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mk4_0 (a b c d : ℝ) : mk4 a b c d 0 = a := rfl
@[simp] lemma mk4_1 (a b c d : ℝ) : mk4 a b c d 1 = b := rfl
@[simp] lemma mk4_2 (a b c d : ℝ) : mk4 a b c d 2 = c := rfl
@[simp] lemma mk4_3 (a b c d : ℝ) : mk4 a b c d 3 = d := rfl
@[simp] lemma mk3'_0 (a b c : ℝ) : mk3' a b c 0 = a := rfl
@[simp] lemma mk3'_1 (a b c : ℝ) : mk3' a b c 1 = b := rfl
@[simp] lemma mk3'_2 (a b c : ℝ) : mk3' a b c 2 = c := rfl

lemma ext4 {v w : E 2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) :
    v = w := by
  ext i
  fin_cases i <;> assumption

lemma ext3' {v w : E 1} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i
  fin_cases i <;> assumption

lemma eq_mk4 (v : E 2) : v = mk4 (v 0) (v 1) (v 2) (v 3) := ext4 rfl rfl rfl rfl

lemma nsq4 (v : E 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_four]

lemma nsq3 (v : E 1) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_three]

lemma continuous_coord4 (i : Fin 4) : Continuous fun v : E 2 => v i := by fun_prop

lemma continuous_coord3 (i : Fin 3) : Continuous fun v : E 1 => v i := by fun_prop

lemma continuous_mk4 {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => mk4 (a x) (b x) (c x) (d x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

lemma continuous_mk3' {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => mk3' (a x) (b x) (c x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

/-- Squared norm in coordinates. -/
def N4 (v : E 2) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

/-- Squared norm in coordinates. -/
def N3 (x : E 1) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The dot product of `ℝ³` in coordinates. -/
def dot3 (x y : E 1) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

lemma N4_eq (v : E 2) : N4 v = ‖v‖ ^ 2 := (nsq4 v).symm

lemma N3_eq (x : E 1) : N3 x = ‖x‖ ^ 2 := (nsq3 x).symm

lemma N4_eq_one {v : E 2} (h : ‖v‖ = 1) : N4 v = 1 := by rw [N4_eq, h, one_pow]

lemma N3_eq_one {x : E 1} (h : ‖x‖ = 1) : N3 x = 1 := by rw [N3_eq, h, one_pow]

/-! ### The Hopf map and the projections -/

/-- **The Hopf map** `ℝ⁴ → ℝ³`: `(|z|² - |w|², 2 Re (z̄ w), 2 Im (z̄ w))`. -/
def hopfR (v : E 2) : E 1 :=
  mk3' (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) (2 * (v 0 * v 2 + v 1 * v 3))
    (2 * (v 0 * v 3 - v 1 * v 2))

/-- The Pauli projection `(1 + x · σ) / 2` acting on `(z, w)`. -/
def proj (x : E 1) (v : E 2) : E 2 :=
  mk4 (((1 + x 0) * v 0 + x 1 * v 2 + x 2 * v 3) / 2)
    (((1 + x 0) * v 1 + x 1 * v 3 - x 2 * v 2) / 2)
    ((x 1 * v 0 - x 2 * v 1 + (1 - x 0) * v 2) / 2)
    ((x 1 * v 1 + x 2 * v 0 + (1 - x 0) * v 3) / 2)

lemma continuous_hopfR : Continuous hopfR := by
  unfold hopfR
  apply continuous_mk3' <;> fun_prop

lemma continuous_proj : Continuous fun p : E 1 × E 2 => proj p.1 p.2 := by
  unfold proj
  apply continuous_mk4 <;> fun_prop

lemma N3_hopfR (v : E 2) : N3 (hopfR v) = N4 v ^ 2 := by
  simp only [N3, N4, hopfR, mk3'_0, mk3'_1, mk3'_2]
  ring

lemma norm_hopfR (v : E 2) : ‖hopfR v‖ = ‖v‖ ^ 2 := by
  have h := N3_hopfR v
  rw [N3_eq, N4_eq] at h
  have h1 := norm_nonneg (hopfR v)
  have h2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  exact (pow_left_inj₀ h1 h2 two_ne_zero).1 h

lemma hopfR_smul (a : ℝ) (v : E 2) : hopfR (a • v) = a ^ 2 • hopfR v := by
  apply ext3' <;> simp [hopfR] <;> ring

/-- A vector over `hopfR v` is fixed by the projection (up to the factor `(1 + |v|²) / 2`). -/
lemma proj_hopfR_self (v : E 2) : proj (hopfR v) v = ((1 + N4 v) / 2) • v := by
  apply ext4 <;> simp [proj, hopfR, N4] <;> ring

lemma proj_hopfR_self' {v : E 2} (hv : ‖v‖ = 1) : proj (hopfR v) v = v := by
  rw [proj_hopfR_self, N4_eq_one hv]; norm_num

/-- The projection is idempotent on unit vectors. -/
lemma proj_proj {x : E 1} (hx : ‖x‖ = 1) (v : E 2) : proj x (proj x v) = proj x v := by
  have h := N3_eq_one hx
  simp only [N3] at h
  apply ext4 <;> simp only [proj, mk4_0, mk4_1, mk4_2, mk4_3]
  · linear_combination (v 0 / 4) * h
  · linear_combination (v 1 / 4) * h
  · linear_combination (v 2 / 4) * h
  · linear_combination (v 3 / 4) * h

/-- A vector fixed by `proj x` lies over `x`: `hopfR u = |u|² x`. (No hypothesis on `x`: the
defect `hopfR u - |u|² x` is `2 ⟪u - proj x u, σ u⟫` coordinatewise.) -/
lemma hopfR_eq_of_proj_eq {x : E 1} {u : E 2} (h : proj x u = u) : hopfR u = N4 u • x := by
  have h0 := congrArg (fun v : E 2 => v 0) h
  have h1 := congrArg (fun v : E 2 => v 1) h
  have h2 := congrArg (fun v : E 2 => v 2) h
  have h3 := congrArg (fun v : E 2 => v 3) h
  simp only [proj, mk4_0, mk4_1, mk4_2, mk4_3] at h0 h1 h2 h3
  apply ext3' <;> simp only [hopfR, mk3'_0, mk3'_1, mk3'_2, N4, PiLp.smul_apply, smul_eq_mul]
  · linear_combination (-2 * u 0) * h0 + (-2 * u 1) * h1 + (2 * u 2) * h2 + (2 * u 3) * h3
  · linear_combination (-2 * u 2) * h0 + (-2 * u 3) * h1 + (-2 * u 0) * h2 + (-2 * u 1) * h3
  · linear_combination (-2 * u 3) * h0 + (2 * u 2) * h1 + (2 * u 1) * h2 + (-2 * u 0) * h3

/-- The squared norm of a projection. -/
lemma N4_proj (x : E 1) (u : E 2) :
    N4 (proj x u) = ((1 + N3 x) * N4 u + 2 * dot3 x (hopfR u)) / 4 := by
  simp only [N4, N3, dot3, proj, hopfR, mk4_0, mk4_1, mk4_2, mk4_3, mk3'_0, mk3'_1, mk3'_2]
  ring

/-- If `u` lies over the unit vector `x`, then `|proj y u|² = |u|² (1 + ⟪x, y⟫) / 2`. -/
lemma N4_proj_of_fix {x y : E 1} (hy : ‖y‖ = 1) {u : E 2} (hu : proj x u = u) :
    N4 (proj y u) = N4 u * (1 + dot3 x y) / 2 := by
  rw [N4_proj, N3_eq_one hy, hopfR_eq_of_proj_eq hu]
  simp only [dot3, PiLp.smul_apply, smul_eq_mul]
  ring

lemma dot3_gt_of_dist_lt {x y : E 1} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : dist x y < 1) :
    1 / 2 < dot3 x y := by
  have hx' := N3_eq_one hx
  have hy' := N3_eq_one hy
  have hd : ‖x - y‖ ^ 2 < 1 := by
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := x) (y := y)]
  rw [nsq3] at hd
  simp only [PiLp.sub_apply] at hd
  simp only [N3, dot3] at hx' hy' ⊢
  nlinarith

/-! ### The circle action and the fibres -/

/-- The circle (indeed `ℂ`) action `(z, w) ↦ (l z, l w)`. -/
def phase (l : ℂ) (v : E 2) : E 2 :=
  mk4 (l.re * v 0 - l.im * v 1) (l.re * v 1 + l.im * v 0) (l.re * v 2 - l.im * v 3)
    (l.re * v 3 + l.im * v 2)

lemma continuous_phase : Continuous fun p : ℂ × E 2 => phase p.1 p.2 := by
  unfold phase
  apply continuous_mk4 <;> fun_prop

lemma hopfR_phase (l : ℂ) (v : E 2) : hopfR (phase l v) = Complex.normSq l • hopfR v := by
  apply ext3' <;>
    simp only [hopfR, phase, mk3'_0, mk3'_1, mk3'_2, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.smul_apply,
      smul_eq_mul, Complex.normSq_apply] <;> ring

lemma N4_phase (l : ℂ) (v : E 2) : N4 (phase l v) = Complex.normSq l * N4 v := by
  simp only [N4, phase, mk4_0, mk4_1, mk4_2, mk4_3, Complex.normSq_apply]
  ring

lemma phase_mul (l l' : ℂ) (v : E 2) : phase l (phase l' v) = phase (l * l') v := by
  apply ext4 <;> simp only [phase, mk4_0, mk4_1, mk4_2, mk4_3, Complex.mul_re, Complex.mul_im] <;>
    ring

lemma phase_one (v : E 2) : phase 1 v = v := by
  apply ext4 <;> simp [phase]

/-- The Hermitian product `Σ conj (v_c) w_c` of `ℂ²`. -/
def herm (v w : E 2) : ℂ :=
  ⟨v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3, v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2⟩

lemma continuous_herm : Continuous fun p : E 2 × E 2 => herm p.1 p.2 := by
  refine (Complex.equivRealProdCLM.symm.continuous.comp
    ((by fun_prop : Continuous fun p : E 2 × E 2 =>
      p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 + p.1 3 * p.2 3).prodMk
    (by fun_prop : Continuous fun p : E 2 × E 2 =>
      p.1 0 * p.2 1 - p.1 1 * p.2 0 + p.1 2 * p.2 3 - p.1 3 * p.2 2))).congr fun p => ?_
  apply Complex.ext <;> simp [herm]

/-- The projection onto the line of `v`: `proj (hopfR v) w = ((1 - |v|²)/2) w + ⟪v, w⟫ v`. -/
lemma proj_hopfR_apply (v w : E 2) :
    proj (hopfR v) w = ((1 - N4 v) / 2) • w + phase (herm v w) v := by
  apply ext4 <;>
    simp only [proj, hopfR, phase, herm, N4, mk3'_0, mk3'_1, mk3'_2, mk4_0, mk4_1, mk4_2, mk4_3,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- **The fibres are the circle orbits.** Two unit vectors with the same image differ by the phase
`⟪v, w⟫`, which has modulus one. -/
lemma eq_phase_of_hopfR_eq {v w : E 2} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : hopfR w = hopfR v) :
    w = phase (herm v w) v ∧ Complex.normSq (herm v w) = 1 := by
  have e1 : w = phase (herm v w) v := by
    have := proj_hopfR_apply v w
    rw [← h, proj_hopfR_self' hw, N4_eq_one hv] at this
    simpa using this
  refine ⟨e1, ?_⟩
  have := N4_phase (herm v w) v
  rw [← e1, N4_eq_one hw, N4_eq_one hv, mul_one] at this
  exact this.symm

/-! ### `SU(2)` -/

/-- Multiplication by the `SU(2)`-matrix `[[α, -β̄], [β, ᾱ]]` whose first column is `a = (α, β)`. -/
def suMul (a b : E 2) : E 2 :=
  mk4 (a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3) (a 0 * b 1 + a 1 * b 0 - a 2 * b 3 + a 3 * b 2)
    (a 2 * b 0 - a 3 * b 1 + a 0 * b 2 + a 1 * b 3) (a 2 * b 1 + a 3 * b 0 + a 0 * b 3 - a 1 * b 2)

/-- Multiplication by the adjoint matrix. -/
def suMulStar (a b : E 2) : E 2 :=
  mk4 (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) (a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2)
    (-a 2 * b 0 + a 3 * b 1 + a 0 * b 2 - a 1 * b 3) (-a 2 * b 1 - a 3 * b 0 + a 0 * b 3 + a 1 * b 2)

lemma continuous_suMul : Continuous fun p : E 2 × E 2 => suMul p.1 p.2 := by
  unfold suMul; apply continuous_mk4 <;> fun_prop

lemma continuous_suMulStar : Continuous fun p : E 2 × E 2 => suMulStar p.1 p.2 := by
  unfold suMulStar; apply continuous_mk4 <;> fun_prop

lemma suMul_suMulStar (a b : E 2) : suMul a (suMulStar a b) = N4 a • b := by
  apply ext4 <;> simp only [suMul, suMulStar, N4, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.smul_apply,
    smul_eq_mul] <;> ring

lemma N4_suMul (a b : E 2) : N4 (suMul a b) = N4 a * N4 b := by
  simp only [suMul, N4, mk4_0, mk4_1, mk4_2, mk4_3]; ring

lemma N4_suMulStar (a b : E 2) : N4 (suMulStar a b) = N4 a * N4 b := by
  simp only [suMulStar, N4, mk4_0, mk4_1, mk4_2, mk4_3]; ring

lemma suMulStar_self (a : E 2) : suMulStar a a = mk4 (N4 a) 0 0 0 := by
  apply ext4 <;> simp only [suMulStar, N4, mk4_0, mk4_1, mk4_2, mk4_3] <;> ring

lemma suMul_fiber (a : E 2) (l0 l1 : ℝ) : suMul a (mk4 l0 l1 0 0) = phase ⟨l0, l1⟩ a := by
  apply ext4 <;> simp only [suMul, phase, mk4_0, mk4_1, mk4_2, mk4_3] <;> ring

/-- The base point `(1, 0) ∈ ℂ²` of `S³`. -/
def e4 : E 2 := mk4 1 0 0 0

lemma norm_e4 : ‖e4‖ = 1 := by
  have h : ‖e4‖ ^ 2 = 1 := by rw [nsq4]; simp [e4]
  have := norm_nonneg e4
  nlinarith

lemma hopfR_e4 : hopfR e4 = EuclideanSpace.single 0 1 := by
  apply ext3' <;> simp [hopfR, e4]

lemma norm_eq_one_iff_N4 {v : E 2} : ‖v‖ = 1 ↔ N4 v = 1 := by
  rw [N4_eq]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    have := norm_nonneg v
    nlinarith

lemma norm3_eq_one_iff_N3 {v : E 1} : ‖v‖ = 1 ↔ N3 v = 1 := by
  rw [N3_eq]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    have := norm_nonneg v
    nlinarith

/-! ### Frames and the Hopf map `S³ → S²` -/

variable (b : OrthonormalBasis (Fin 3) ℝ (E 1))

/-- The Hopf map in the frame `b`: `v ↦ Σᵢ (hopfR v)ᵢ bᵢ`. -/
def hopf (v : E 2) : E 1 := b.repr.symm (hopfR v)

lemma norm_hopf (v : E 2) : ‖hopf b v‖ = ‖v‖ ^ 2 := by
  rw [hopf, LinearIsometryEquiv.norm_map, norm_hopfR]

lemma continuous_hopf : Continuous (hopf b) :=
  b.repr.symm.continuous.comp continuous_hopfR

lemma hopf_eq_iff (v : E 2) (y : E 1) : hopf b v = y ↔ hopfR v = b.repr y := by
  rw [hopf, LinearIsometryEquiv.symm_apply_eq]

/-- **The Hopf fibration** `S³ → S²` in the frame `b`. -/
def hopfS : C(Sph 2, Sph 1) :=
  ⟨fun v => ⟨hopf b v, by
    rw [mem_sphere_zero_iff_norm, norm_hopf, (mem_sphere_zero_iff_norm.1 v.2), one_pow]⟩,
    ((continuous_hopf b).comp continuous_subtype_val).subtype_mk _⟩

@[simp] lemma coe_hopfS (v : Sph 2) : (hopfS b v : E 1) = hopf b v := rfl

/-- The base point `b 0` of the frame, a point of `S²`. -/
def base : Sph 1 := ⟨b 0, by rw [mem_sphere_zero_iff_norm]; exact b.orthonormal.1 0⟩

/-- The base point `(1, 0)` of `S³`. -/
def e4S : Sph 2 := ⟨e4, by rw [mem_sphere_zero_iff_norm]; exact norm_e4⟩

lemma hopfS_e4S : hopfS b (e4S) = base b := by
  apply Subtype.ext
  change b.repr.symm (hopfR e4) = b 0
  rw [hopfR_e4, OrthonormalBasis.repr_symm_single]

lemma repr_base : b.repr (b 0) = EuclideanSpace.single 0 1 := by
  exact b.repr_self 0

/-- **The fibre over the base point is the circle `{v₂ = v₃ = 0}`.** -/
lemma mem_fiber_iff (v : Sph 2) : hopfS b v = base b ↔ (v : E 2) 2 = 0 ∧ (v : E 2) 3 = 0 := by
  have hv : N4 (v : E 2) = 1 := N4_eq_one (mem_sphere_zero_iff_norm.1 v.2)
  simp only [N4] at hv
  rw [Subtype.ext_iff, coe_hopfS]
  change hopf b v = b 0 ↔ _
  rw [hopf_eq_iff, repr_base]
  constructor
  · intro h
    have h0 := congrArg (fun y : E 1 => y 0) h
    simp only [hopfR, mk3'_0] at h0
    simp only [EuclideanSpace.single, PiLp.single_apply, ite_true] at h0
    constructor <;> nlinarith [sq_nonneg ((v : E 2) 2), sq_nonneg ((v : E 2) 3)]
  · rintro ⟨h2, h3⟩
    simp only [h2, h3] at hv
    apply ext3' <;> simp [hopfR, h2, h3, EuclideanSpace.single]
    linarith

/-- The circle coordinate `z = v₀ + i v₁` of a point of the base fibre. -/
def toCirc (v : E 2) (h : v 0 ^ 2 + v 1 ^ 2 = 1) : Circle :=
  ⟨⟨v 0, v 1⟩, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_def, Complex.normSq_apply]
    simp only
    rw [show v 0 * v 0 + v 1 * v 1 = 1 by nlinarith, Real.sqrt_one]⟩

@[simp] lemma coe_toCirc (v : E 2) (h) : (toCirc v h : ℂ) = ⟨v 0, v 1⟩ := rfl

lemma fiber_norm {v : Sph 2} (h : hopfS b v = base b) :
    (v : E 2) 0 ^ 2 + (v : E 2) 1 ^ 2 = 1 := by
  obtain ⟨h2, h3⟩ := (mem_fiber_iff b v).1 h
  have hv : N4 (v : E 2) = 1 := N4_eq_one (mem_sphere_zero_iff_norm.1 v.2)
  simp only [N4, h2, h3] at hv
  linarith

/-! ### Local sections -/

/-- **Explicit local section** of the Hopf map: for `u₀ ∈ S³` over `y₀`, the map
`y ↦ normalize (proj y u₀)` is defined and continuous wherever `y ≠ -y₀`. -/
def sectionFun (u₀ : E 2) (y : E 1) : E 2 := ‖proj (b.repr y) u₀‖⁻¹ • proj (b.repr y) u₀

lemma dot3_repr (x y : E 1) : dot3 (b.repr x) (b.repr y) = inner ℝ x y := by
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  simp only [dot3, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

lemma N4_proj_section {u₀ : Sph 2} {y : Sph 1} :
    N4 (proj (b.repr y) u₀) = (1 + inner ℝ (hopfS b u₀ : E 1) (y : E 1)) / 2 := by
  have hu : ‖(u₀ : E 2)‖ = 1 := mem_sphere_zero_iff_norm.1 u₀.2
  have hy : ‖b.repr (y : E 1)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 y.2
  rw [N4_proj_of_fix hy (proj_hopfR_self' hu), N4_eq_one hu, coe_hopfS, hopf,
    ← dot3_repr, LinearIsometryEquiv.apply_symm_apply]
  ring

/-- The local section is defined (the projection is nonzero) off the antipode of `hopf u₀`. -/
lemma proj_section_ne_zero {u₀ : Sph 2} {y : Sph 1} (hy : (y : E 1) ≠ -(hopfS b u₀ : E 1)) :
    proj (b.repr y) u₀ ≠ 0 := by
  intro h0
  have h := N4_proj_section b (u₀ := u₀) (y := y)
  rw [h0, show N4 (0 : E 2) = 0 by simp [N4]] at h
  have hy1 : ‖(y : E 1)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have hx1 : ‖(hopfS b u₀ : E 1)‖ = 1 := mem_sphere_zero_iff_norm.1 (hopfS b u₀).2
  have hinner : inner ℝ (hopfS b u₀ : E 1) (y : E 1) = -1 := by linarith
  have : ‖(y : E 1) + (hopfS b u₀ : E 1)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hy1, hx1, real_inner_comm, hinner]; ring
  apply hy
  rw [eq_neg_iff_add_eq_zero]
  simpa using this

lemma hopf_sectionFun {u₀ : Sph 2} {y : Sph 1} (hy : (y : E 1) ≠ -(hopfS b u₀ : E 1)) :
    hopf b (sectionFun b u₀ y) = y ∧ ‖sectionFun b u₀ y‖ = 1 := by
  have hne := proj_section_ne_zero b hy
  have hy1 : ‖b.repr (y : E 1)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 y.2
  refine ⟨?_, norm_smul_inv_norm hne⟩
  rw [hopf_eq_iff, sectionFun, hopfR_smul,
    hopfR_eq_of_proj_eq (proj_proj hy1 _), smul_smul, N4_eq, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne)), one_smul]

lemma continuousOn_sectionFun (u₀ : Sph 2) :
    ContinuousOn (fun y : Sph 1 => sectionFun b u₀ y) {y | (y : E 1) ≠ -(hopfS b u₀ : E 1)} := by
  have hc : Continuous fun y : Sph 1 => proj (b.repr y) u₀ :=
    continuous_proj.comp ((b.repr.continuous.comp continuous_subtype_val).prodMk continuous_const)
  refine ContinuousOn.smul (f := fun y : Sph 1 => ‖proj (b.repr (y : E 1)) (u₀ : E 2)‖⁻¹)
    ?_ hc.continuousOn
  exact (hc.norm.continuousOn).inv₀ fun y hy => norm_ne_zero_iff.2 (proj_section_ne_zero b hy)

/-! ### Uniform continuity along the contraction -/

/-- A continuous map on `I × K`, `K` compact, is uniformly continuous in the `I` variable,
uniformly in `K`. -/
lemma exists_uniform_delta {K M : Type*} [TopologicalSpace K] [CompactSpace K]
    [PseudoMetricSpace M] (G : C(I × K, M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : K) (s s' : I), dist s s' < δ → dist (G (s, x)) (G (s', x)) < ε := by
  let W : Set ((I × I) × K) := {p | dist (G (p.1.1, p.2)) (G (p.1.2, p.2)) < ε}
  have hW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  let D : Set (I × I) := {q | q.1 = q.2}
  have hD : IsCompact D := (isClosed_eq continuous_fst continuous_snd).isCompact
  have hsub : D ×ˢ (Set.univ : Set K) ⊆ W := by
    rintro ⟨⟨s, s'⟩, x⟩ ⟨hs, -⟩
    simp only [D, Set.mem_ofPred_eq] at hs
    subst hs
    simp [W, hε]
  obtain ⟨u, v, hu, -, hDu, hKv, huv⟩ := generalized_tube_lemma hD isCompact_univ hW hsub
  obtain ⟨δ, hδ, hδu⟩ := hD.exists_thickening_subset_open hu hDu
  refine ⟨δ, hδ, fun x s s' hss' => ?_⟩
  have hmem : (s, s') ∈ u := hδu (Metric.mem_thickening_iff.2 ⟨(s', s'), rfl, by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hss'⟩)
  exact huv (Set.mk_mem_prod hmem (hKv (Set.mem_univ x)))

/-! ### The lifting construction -/

/-- The points `j / N` of `I`. -/
def tick (N j : ℕ) : I := Set.projIcc 0 1 zero_le_one ((j : ℝ) / N)

lemma tick_zero (N : ℕ) : tick N 0 = 0 := by
  simp only [tick, Nat.cast_zero, zero_div]
  exact Set.projIcc_left _

lemma tick_self {N : ℕ} (hN : 0 < N) : tick N N = 1 := by
  simp only [tick, div_self (Nat.cast_ne_zero.2 hN.ne' : (N : ℝ) ≠ 0)]
  exact Set.projIcc_right _

lemma dist_tick_le (N j : ℕ) : dist (tick N j) (tick N (j + 1)) ≤ 1 / N := by
  rw [Subtype.dist_eq, Real.dist_eq]
  refine (Set.abs_projIcc_sub_projIcc _).trans ?_
  rw [Nat.cast_succ, ← sub_div, abs_div, abs_sub_comm, add_sub_cancel_left, abs_one,
    Nat.abs_cast]

variable {K : Type*} [TopologicalSpace K]

/-- The iterated projections `proj (G (j/N, x)) ⋯ proj (G (1/N, x)) v₀`. -/
def iterP (G : C(I × K, E 1)) (N : ℕ) (v₀ : E 2) : ℕ → K → E 2
  | 0 => fun _ => v₀
  | j + 1 => fun x => proj (G (tick N (j + 1), x)) (iterP G N v₀ j x)

lemma continuous_iterP (G : C(I × K, E 1)) (N : ℕ) (v₀ : E 2) (j : ℕ) :
    Continuous (iterP G N v₀ j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    exact continuous_proj.comp ((G.continuous.comp (by fun_prop)).prodMk ih)

/-- The invariant of the iteration: every `iterP j x` lies over `G (j/N, x)` and is nonzero. -/
lemma iterP_spec (G : C(I × K, E 1)) (hG : ∀ p, ‖G p‖ = 1) (N : ℕ)
    (hN : ∀ (x : K) (j : ℕ), dist (G (tick N j, x)) (G (tick N (j + 1), x)) < 1)
    (v₀ : E 2) (hv₀ : ‖v₀‖ = 1) (h0 : ∀ x, hopfR v₀ = G (0, x)) (j : ℕ) (x : K) :
    proj (G (tick N j, x)) (iterP G N v₀ j x) = iterP G N v₀ j x ∧ 0 < N4 (iterP G N v₀ j x) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · change proj (G (tick N 0, x)) v₀ = v₀
      rw [tick_zero, ← h0 x, proj_hopfR_self' hv₀]
    · change 0 < N4 v₀
      rw [N4_eq_one hv₀]; exact one_pos
  | succ j ih =>
    obtain ⟨hfix, hpos⟩ := ih
    refine ⟨proj_proj (hG _) _, ?_⟩
    change 0 < N4 (proj (G (tick N (j + 1), x)) (iterP G N v₀ j x))
    rw [N4_proj_of_fix (hG _) hfix]
    have := dot3_gt_of_dist_lt (hG _) (hG _) (hN x j)
    positivity

/-- **Lifting along a contraction, in coordinates.** -/
theorem exists_lift_coord [CompactSpace K] (G : C(I × K, E 1)) (hG : ∀ p, ‖G p‖ = 1)
    (c : K) (hc : ∀ s, G (s, c) = G (0, c)) (h0 : ∀ x, G (0, x) = G (0, c))
    (v₀ : E 2) (hv₀ : ‖v₀‖ = 1) (hv : hopfR v₀ = G (0, c)) :
    ∃ L : C(K, E 2), (∀ x, ‖L x‖ = 1) ∧ (∀ x, hopfR (L x) = G (1, x)) ∧ L c = v₀ := by
  obtain ⟨δ, hδ, hG'⟩ := exists_uniform_delta G one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN' : ∀ (x : K) (j : ℕ), dist (G (tick (N + 1) j, x)) (G (tick (N + 1) (j + 1), x)) < 1 :=
    fun x j => hG' x _ _ ((dist_tick_le (N + 1) j).trans_lt (by exact_mod_cast hN))
  have hspec := iterP_spec G hG (N + 1) hN' v₀ hv₀ (fun x => hv.trans (h0 x).symm)
  let u := iterP G (N + 1) v₀ (N + 1)
  have hu : Continuous u := continuous_iterP G (N + 1) v₀ (N + 1)
  have hne : ∀ x, u x ≠ 0 := fun x h => by
    have := (hspec (N + 1) x).2
    rw [show iterP G (N + 1) v₀ (N + 1) x = 0 from h] at this
    simp [N4] at this
  refine ⟨⟨fun x => ‖u x‖⁻¹ • u x, (hu.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hu⟩,
    fun x => norm_smul_inv_norm (hne x), fun x => ?_, ?_⟩
  · change hopfR (‖u x‖⁻¹ • u x) = G (1, x)
    have hfix := (hspec (N + 1) x).1
    rw [tick_self (Nat.succ_pos N)] at hfix
    rw [hopfR_smul, hopfR_eq_of_proj_eq hfix, smul_smul, N4_eq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne x))), one_smul]
  · have hc' : ∀ j, iterP G (N + 1) v₀ j c = v₀ := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        change proj (G (tick (N + 1) (j + 1), c)) (iterP G (N + 1) v₀ j c) = v₀
        rw [ih, hc, ← hv, proj_hopfR_self' hv₀]
    change ‖u c‖⁻¹ • u c = v₀
    rw [show u c = v₀ from hc' (N + 1), hv₀, inv_one, one_smul]

/-- **Lifting through the Hopf fibration.** Let `K` be compact, contracted to `c` by `Φ`
(`Φ (0, ·) = c`, `Φ (1, ·) = id`, `Φ (·, c) = c`). Every continuous `h : K → S²` lifts to a
continuous `L : K → S³` with `hopfS b ∘ L = h`, and `L c` can be any point over `h c`. -/
theorem exists_lift [CompactSpace K] (Φ : C(I × K, K)) (c : K) (hΦ0 : ∀ x, Φ (0, x) = c)
    (hΦ1 : ∀ x, Φ (1, x) = x) (hΦc : ∀ s, Φ (s, c) = c) (h : C(K, Sph 1)) (v₀ : Sph 2)
    (hv : hopfS b v₀ = h c) : ∃ L : C(K, Sph 2), (∀ x, hopfS b (L x) = h x) ∧ L c = v₀ := by
  let G : C(I × K, E 1) := ⟨fun p => b.repr (h (Φ p)), b.repr.continuous.comp
    (continuous_subtype_val.comp (h.continuous.comp Φ.continuous))⟩
  have hG : ∀ p, ‖G p‖ = 1 := fun p => by
    change ‖b.repr (h (Φ p))‖ = 1
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 (h (Φ p)).2
  have hv' : hopfR v₀ = G (0, c) := by
    change hopfR v₀ = b.repr (h (Φ (0, c)))
    rw [hΦ0, ← hopf_eq_iff, ← coe_hopfS, hv]
  obtain ⟨L, hL1, hL, hLc⟩ := exists_lift_coord G hG c (fun s => by
      change b.repr (h (Φ (s, c))) = b.repr (h (Φ (0, c))); rw [hΦc, hΦc])
    (fun x => by change b.repr (h (Φ (0, x))) = b.repr (h (Φ (0, c))); rw [hΦ0, hΦ0])
    v₀ (mem_sphere_zero_iff_norm.1 v₀.2) hv'
  refine ⟨⟨fun x => ⟨L x, mem_sphere_zero_iff_norm.2 (hL1 x)⟩, L.continuous.subtype_mk _⟩,
    fun x => Subtype.ext ?_, Subtype.ext hLc⟩
  change hopf b (L x) = h x
  rw [hopf_eq_iff, hL x]
  change b.repr (h (Φ (1, x))) = _
  rw [hΦ1]

end HopfBundle

end NaturalCoherence
