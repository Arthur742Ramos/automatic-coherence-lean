import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Angle change and winding numbers of paths in the circle

Everything here is about Mathlib's `Circle` (the unit circle of `ℂ`) and its universal covering
`Circle.exp : ℝ → Circle`, `t ↦ exp (i t)` (`Circle.isCoveringMap_exp`). Nothing is assumed.

* `exists_lift`: every continuous `γ : I → Circle` has a continuous real lift `θ`
  (`Circle.exp ∘ θ = γ`), from Mathlib's path lifting for covering maps.
* `angle γ = θ 1 - θ 0` for any lift (`angle_eq`); it does not depend on the lift.
* `angle_mul`, `angle_inv`, `angle_const`, `angle_expAffine`: the angle of a pointwise product is the
  sum, of a constant path is `0`, and of `s ↦ exp (a + b s)` is `b`.
* `angle_trans`: the angle of a concatenation (`Path.trans`) is the sum.
* `angle_eq_of_homotopy`: **free homotopy invariance** for closed loops. If `Γ : I × I → Circle`
  has `Γ (t, 0) = Γ (t, 1)` for every `t`, then the loops `Γ (0, ·)` and `Γ (1, ·)` have the same
  angle. The proof lifts `Γ` with Mathlib's homotopy lifting (`IsCoveringMap.liftHomotopy`).
* `exists_closed_lift_of_angle_eq_zero`: a closed loop of angle `0` has a closed lift.
* `wind`, `angle_eq_wind`: the angle of a closed loop is `2π` times an integer, the winding number.
-/

open unitInterval Real

noncomputable section

namespace NaturalCoherence

namespace CircleWinding

/-- `θ` is a real lift of `γ` through `Circle.exp`. -/
def IsLift (γ : I → Circle) (θ : I → ℝ) : Prop := ∀ s, Circle.exp (θ s) = γ s

/-- **Path lifting.** Every path in the circle has a continuous real lift. -/
lemma exists_lift (γ : C(I, Circle)) : ∃ θ : C(I, ℝ), IsLift γ θ := by
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ (Complex.arg (γ 0))
    (Circle.exp_arg _).symm
  exact ⟨Γ, fun s => congrFun hΓ s⟩

/-- Two lifts of the same path differ by a constant. -/
lemma lift_sub_eq {γ : I → Circle} {θ θ' : C(I, ℝ)} (h : IsLift γ θ) (h' : IsLift γ θ')
    (s : I) : θ' s - θ s = θ' 0 - θ 0 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((h' 0).trans (h 0).symm)
  have key : (fun s => θ' s) = fun s => θ s + m * (2 * π) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq θ'.continuous
      (θ.continuous.add continuous_const) ?_ 0 hm
    funext s
    simp only [Function.comp, Circle.exp_add, h' s, h s, Circle.exp_int_mul_two_pi, mul_one]
  have h1 := congrFun key s
  have h0 := congrFun key 0
  linarith

/-- The total angle swept by a path in the circle. -/
def angle (γ : C(I, Circle)) : ℝ := (exists_lift γ).choose 1 - (exists_lift γ).choose 0

lemma angle_eq {γ : C(I, Circle)} {θ : C(I, ℝ)} (h : IsLift γ θ) : angle γ = θ 1 - θ 0 := by
  have := lift_sub_eq (exists_lift γ).choose_spec h 1
  unfold angle
  linarith

lemma angle_congr {γ γ' : C(I, Circle)} (h : ∀ s, γ s = γ' s) : angle γ = angle γ' := by
  rw [show γ = γ' from ContinuousMap.ext h]

/-- Pointwise product of two paths in the circle. -/
def pmul (γ γ' : C(I, Circle)) : C(I, Circle) := ⟨fun s => γ s * γ' s, by fun_prop⟩

@[simp] lemma pmul_apply (γ γ' : C(I, Circle)) (s : I) : pmul γ γ' s = γ s * γ' s := rfl

/-- Pointwise inverse of a path in the circle. -/
def pinv (γ : C(I, Circle)) : C(I, Circle) := ⟨fun s => (γ s)⁻¹, by fun_prop⟩

@[simp] lemma pinv_apply (γ : C(I, Circle)) (s : I) : pinv γ s = (γ s)⁻¹ := rfl

/-- The angle of a pointwise product is the sum of the angles. -/
lemma angle_pmul (γ γ' : C(I, Circle)) : angle (pmul γ γ') = angle γ + angle γ' := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  obtain ⟨θ', hθ'⟩ := exists_lift γ'
  rw [angle_eq (θ := ⟨fun s => θ s + θ' s, by fun_prop⟩) (fun s => by
      simp only [ContinuousMap.coe_mk, Circle.exp_add, hθ s, hθ' s, pmul_apply]),
    angle_eq hθ, angle_eq hθ']
  simp only [ContinuousMap.coe_mk]
  ring

lemma angle_pinv (γ : C(I, Circle)) : angle (pinv γ) = -angle γ := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  rw [angle_eq (θ := ⟨fun s => -θ s, by fun_prop⟩) (fun s => by
      simp only [ContinuousMap.coe_mk, Circle.exp_neg, hθ s, pinv_apply]),
    angle_eq hθ]
  simp only [ContinuousMap.coe_mk]
  ring

lemma angle_const (c : Circle) : angle (ContinuousMap.const I c) = 0 := by
  rw [angle_eq (θ := ContinuousMap.const I (Complex.arg c)) (fun s => by simp)]
  simp

/-- The path `s ↦ exp (a + b s)`. -/
def expAffine (a b : ℝ) : C(I, Circle) :=
  ⟨fun s => Circle.exp (a + b * s), by fun_prop⟩

lemma angle_expAffine (a b : ℝ) : angle (expAffine a b) = b := by
  rw [angle_eq (θ := ⟨fun s : I => a + b * s, by fun_prop⟩) (fun s => rfl)]
  simp

/-- **Additivity under concatenation.** -/
lemma angle_trans {x y z : Circle} (p : Path x y) (q : Path y z) :
    angle (p.trans q).toContinuousMap = angle p.toContinuousMap + angle q.toContinuousMap := by
  obtain ⟨θ, hθ⟩ := exists_lift p.toContinuousMap
  obtain ⟨θ', hθ'⟩ := exists_lift q.toContinuousMap
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (((hθ 1).trans (by simp)).trans (hθ' 0).symm)
  let P1 : Path (θ 0) (θ 1) := ⟨θ, rfl, rfl⟩
  let P2 : Path (θ 1) (θ' 1 + m * (2 * π)) :=
    ⟨⟨fun s => θ' s + m * (2 * π), by fun_prop⟩, by simp [hm], rfl⟩
  have hl : IsLift (p.trans q) (P1.trans P2) := by
    intro s
    simp only [Path.trans_apply]
    split_ifs with h
    · exact hθ _
    · simp only [P2, Path.coe_mk_mk, Circle.exp_add,
        Circle.exp_int_mul_two_pi, mul_one]
      exact hθ' _
  rw [angle_eq (θ := (P1.trans P2).toContinuousMap) hl, angle_eq hθ, angle_eq hθ']
  simp only [Path.coe_toContinuousMap, Path.source, Path.target]
  rw [hm]
  ring

/-- **Concatenation, pointwise form.** If `γ` agrees with the concatenation of `γ₁` and `γ₂`,
its angle is the sum. -/
lemma angle_eq_add_of_trans (γ γ₁ γ₂ : C(I, Circle)) (hmid : γ₁ 1 = γ₂ 0)
    (h : ∀ s, γ s = (Path.trans (⟨γ₁, rfl, hmid⟩ : Path (γ₁ 0) (γ₂ 0)) ⟨γ₂, rfl, rfl⟩) s) :
    angle γ = angle γ₁ + angle γ₂ := by
  rw [angle_congr h]
  exact angle_trans _ _

/-! ### Homotopy invariance -/

/-- The loop at time `t` of a family of paths. -/
def slice (Γ : C(I × I, Circle)) (t : I) : C(I, Circle) :=
  Γ.comp ⟨fun s => (t, s), by fun_prop⟩

@[simp] lemma slice_apply (Γ : C(I × I, Circle)) (t s : I) : slice Γ t s = Γ (t, s) := rfl

/-- **Free homotopy invariance of the angle of closed loops.** -/
theorem angle_eq_of_homotopy (Γ : C(I × I, Circle)) (hΓ : ∀ t, Γ (t, 0) = Γ (t, 1)) :
    angle (slice Γ 0) = angle (slice Γ 1) := by
  obtain ⟨θ₀, hθ₀⟩ := exists_lift (slice Γ 0)
  have H_0 : ∀ a, Γ (0, a) = Circle.exp (θ₀ a) := fun a => (hθ₀ a).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy Γ θ₀ H_0
  have hΘ : ∀ ts, Circle.exp (Θ ts) = Γ ts := fun ts =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts Γ θ₀ H_0) ts
  have hlift : ∀ t, IsLift (slice Γ t) (Θ.comp ⟨fun s => (t, s), by fun_prop⟩) :=
    fun t s => hΘ (t, s)
  have hd0 : Circle.exp (-(Θ (0, 1) - Θ (0, 0))) = 1 := by
    rw [Circle.exp_neg, Circle.exp_sub, hΘ, hΘ, ← hΓ 0, div_self', inv_one]
  have key : (fun t : I => Θ (t, 1) - (Θ (0, 1) - Θ (0, 0))) = fun t => Θ (t, 0) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      ((Θ.continuous.comp (by fun_prop)).sub continuous_const)
      (Θ.continuous.comp (by fun_prop)) ?_ 0 (by ring)
    funext t
    simp only [Function.comp]
    rw [sub_eq_add_neg, Circle.exp_add, hd0, mul_one, hΘ, hΘ]
    exact (hΓ t).symm
  rw [angle_eq (hlift 0), angle_eq (hlift 1)]
  have := congrFun key 1
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this ⊢
  linarith

/-- A closed loop that is freely homotopic, through closed loops, to a constant loop has angle
`0`. -/
theorem angle_eq_zero_of_homotopy_const (Γ : C(I × I, Circle)) (hΓ : ∀ t, Γ (t, 0) = Γ (t, 1))
    (c : Circle) (h1 : ∀ s, Γ (1, s) = c) : angle (slice Γ 0) = 0 := by
  rw [angle_eq_of_homotopy Γ hΓ, angle_congr (γ' := ContinuousMap.const I c) h1, angle_const]

/-! ### Closed loops and winding numbers -/

lemma exists_angle_eq_of_closed {γ : C(I, Circle)} (h : γ 0 = γ 1) :
    ∃ m : ℤ, angle γ = m * (2 * π) := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθ 1).trans (h.symm.trans (hθ 0).symm))
  exact ⟨m, by rw [angle_eq hθ]; linarith⟩

/-- The winding number of a path (meaningful for closed loops): `angle / 2π`, rounded. -/
def wind (γ : C(I, Circle)) : ℤ := round (angle γ / (2 * π))

lemma angle_eq_wind {γ : C(I, Circle)} (h : γ 0 = γ 1) : angle γ = wind γ * (2 * π) := by
  obtain ⟨m, hm⟩ := exists_angle_eq_of_closed h
  have : angle γ / (2 * π) = m := by rw [hm]; field_simp
  rw [wind, this, round_intCast, hm]

lemma wind_eq_of_angle_eq {γ : C(I, Circle)} {m : ℤ} (h : angle γ = m * (2 * π)) :
    wind γ = m := by
  rw [wind, h, show (m : ℝ) * (2 * π) / (2 * π) = m by field_simp, round_intCast]

/-- A closed loop of angle `0` has a closed lift. -/
lemma exists_closed_lift_of_angle_eq_zero {γ : C(I, Circle)} (h : angle γ = 0) :
    ∃ θ : C(I, ℝ), IsLift γ θ ∧ θ 0 = θ 1 := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  refine ⟨θ, hθ, ?_⟩
  rw [angle_eq hθ] at h
  linarith

end CircleWinding

end NaturalCoherence
