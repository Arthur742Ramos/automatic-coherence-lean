module

public import AutomaticCoherence.NativeRealizedTrackClasses
public import Mathlib

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open unitInterval
universe u

/-- Time reparametrization for inserting a stationary middle track.
It fixes the first half and pauses at the join during the next quarter. -/
noncomputable def middlePauseTime : C(I,I) := by
  let f (s : I) := min (s : ℝ) (1/2) + max 0 (2*(s : ℝ)-3/2)
  have lo (s : I) : 0 ≤ f s := add_nonneg (le_min s.property.1 (by norm_num)) (le_max_left _ _)
  have hi (s : I) : f s ≤ 1 := by
    have a : min (s : ℝ) (1/2) ≤ 1/2 := min_le_right _ _
    have b : max 0 (2*(s : ℝ)-3/2) ≤ 1/2 := max_le (by norm_num) (by linarith [s.property.2])
    change min (s : ℝ) (1/2) + max 0 (2*(s : ℝ)-3/2) ≤ 1
    linarith
  refine ⟨fun t => ⟨f t,lo t,hi t⟩,Continuous.subtype_mk ?_ _⟩
  exact (continuous_subtype_val.min continuous_const).add
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))

theorem middlePauseTime_first {s : I} (h : (s : ℝ)≤1/2) : middlePauseTime s=s := by
  apply Subtype.ext
  change min (s : ℝ) (1/2)+max 0 (2*(s : ℝ)-3/2)=s.val
  rw [min_eq_left h,max_eq_left (by linarith),add_zero]

theorem middlePauseTime_middle {s : I} (h : 1/2≤(s : ℝ)) (h' : (s : ℝ)≤3/4) :
    (middlePauseTime s : ℝ)=1/2 := by
  change min (s : ℝ) (1/2)+max 0 (2*(s : ℝ)-3/2)=_
  rw [min_eq_right h,max_eq_left (by linarith),add_zero]

theorem middlePauseTime_last {s : I} (h : 3/4≤(s : ℝ)) :
    (middlePauseTime s : ℝ)=2*(s : ℝ)-1 := by
  change min (s : ℝ) (1/2)+max 0 (2*(s : ℝ)-3/2)=_
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem middlePauseTime_zero : middlePauseTime 0=0 := middlePauseTime_first (by norm_num)
theorem middlePauseTime_one : middlePauseTime 1=1 := Subtype.ext (by
  rw [middlePauseTime_last (by norm_num)]
  norm_num)

variable {Y : Type u} [TopologicalSpace Y] {a b : Y} {p q r : Path a b}

noncomputable def reparamSquare (H : p.Homotopy q) (e : C(I,I)) : C(I×I,Y) :=
  H.toContinuousMap.comp ⟨fun z => (e z.1,z.2),
    (e.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- A reparametrization of the homotopy time, fixing its endpoints,
does not change the actual track class relative to all four sides. -/
theorem reparamSquare_rel (H : p.Homotopy q) (e : C(I,I)) (e₀ : e 0=0) (e₁ : e 1=1) :
    Nonempty (H.toContinuousMap.HomotopyRel (reparamSquare H e) trackBoundary) := by
  let idPath : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
  let h := Path.Homotopy.reparam idPath e e.continuous e₀ e₁
  let M : C(I×(I×I),I×I) :=
    ⟨fun z => (h (z.1,z.2.1),z.2.2),
      (h.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩
  refine ⟨⟨⟨H.toContinuousMap.comp M,?_,?_⟩,?_⟩⟩
  · intro x
    change H (h (0,x.1),x.2)=H x
    rw [h.apply_zero]
    rfl
  · intro x
    change H (h (1,x.1),x.2)=H (e x.1,x.2)
    rw [h.apply_one]
    rfl
  · intro t x hx
    obtain ⟨s,z⟩ := x
    change s=0 ∨ s=1 ∨ z=0 ∨ z=1 at hx
    change H (h (t,s),z)=H (s,z)
    rcases hx with rfl|rfl|rfl|rfl
    · rw [h.eq_fst t (by simp)]
      rfl
    · rw [h.eq_fst t (by simp)]
      rfl
    · exact (H.eq_fst _ (by simp)).trans (H.eq_fst _ (by simp)).symm
    · exact (H.eq_fst _ (by simp)).trans (H.eq_fst _ (by simp)).symm

/-- Inserting a stationary middle track is literally this specific
reparametrization of the ordinary two-part concatenation. -/
theorem insert_middle_pause (H : p.Homotopy q) (J : q.Homotopy r) :
    (H.trans ((Path.Homotopy.refl q).trans J)).toContinuousMap =
      reparamSquare (H.trans J) middlePauseTime := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change (H.trans ((Path.Homotopy.refl q).trans J)) (s,t)=(H.trans J) (middlePauseTime s,t)
  rw [Path.Homotopy.trans_apply,Path.Homotopy.trans_apply]
  by_cases early : (s : ℝ)≤1/2
  · rw [middlePauseTime_first early,dif_pos early,dif_pos early]
  · rw [dif_neg early,Path.Homotopy.trans_apply]
    by_cases mid : (s : ℝ)≤3/4
    · have m := middlePauseTime_middle (le_of_not_ge early) mid
      split_ifs with left right
      · have e : (⟨2*((middlePauseTime s : I) : ℝ),by
            constructor <;> nlinarith [(middlePauseTime s).property.1]⟩ : I)=1 :=
          Subtype.ext (by change 2*(middlePauseTime s : ℝ)=1; rw [m]; norm_num)
        change q t=H (_,t)
        rw [e,H.apply_one]
        rfl
      · exact False.elim (right m.le)
      · linarith
      · linarith
    · have late : 3/4<(s : ℝ) := lt_of_not_ge mid
      have m := middlePauseTime_last late.le
      split_ifs with left right
      · linarith
      · linarith
      · linarith
      · apply congrArg J
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          rw [m]
        · rfl

theorem omit_middle_pause (H : p.Homotopy q) (J : q.Homotopy r) :
    Nonempty (((H.trans ((Path.Homotopy.refl q).trans J)).toContinuousMap).HomotopyRel
      (H.trans J).toContinuousMap trackBoundary) := by
  obtain ⟨R⟩ := reparamSquare_rel (H.trans J) middlePauseTime middlePauseTime_zero middlePauseTime_one
  exact ⟨R.symm.cast (insert_middle_pause H J).symm rfl⟩

end HigherLambdaModel.Lambda.ExtensionalKan
