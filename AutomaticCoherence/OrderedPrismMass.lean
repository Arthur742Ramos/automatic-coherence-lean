module

public import Mathlib
public import AutomaticCoherence.DescendantCoordinateRealization

@[expose] public section

open scoped BigOperators
namespace SSet.OrderedPrismMass

noncomputable def low (a b c : ℝ) : ℝ := min b c - min a c
noncomputable def high (a b c : ℝ) : ℝ := max b c - max a c

theorem low_nonneg (a b c : ℝ) (h : a ≤ b) : 0 ≤ low a b c :=
  sub_nonneg.mpr (min_le_min_right c h)

theorem high_nonneg (a b c : ℝ) (h : a ≤ b) : 0 ≤ high a b c :=
  sub_nonneg.mpr (max_le_max_right c h)

theorem low_add_high (a b c : ℝ) : low a b c + high a b c = b-a := by
  unfold low high
  have aa := min_add_max a c
  have bb := min_add_max b c
  linarith

theorem low_eq_zero_of_cut_le (a b c : ℝ) (h : a ≤ b) (hc : c ≤ a) :
    low a b c=0 := by simp [low,min_eq_right hc,min_eq_right (hc.trans h)]

theorem high_eq_zero_of_le_cut (a b c : ℝ) (h : a ≤ b) (hc : b ≤ c) :
    high a b c=0 := by simp [high,max_eq_right hc,max_eq_right (h.trans hc)]

theorem low_add_adjacent (a b c t : ℝ) :
    low a b t + low b c t = low a c t := by unfold low; ring

theorem high_add_adjacent (a b c t : ℝ) :
    high a b t + high b c t = high a c t := by unfold high; ring

theorem cut_order {s : ℕ → ℝ} (hs : Monotone s) {i j : ℕ}
    (h₀ : 0 < low (s i) (s (i+1)) c) (h₁ : 0 < high (s j) (s (j+1)) c) :
    i ≤ j := by
  by_contra hh
  have hj : j+1 ≤ i := by omega
  have hc₀ : s i < c := by
    by_contra hn
    have eq := low_eq_zero_of_cut_le (s i) (s (i+1)) c (hs (by omega)) (le_of_not_gt hn)
    linarith
  have hc₁ : c < s (j+1) := by
    by_contra hn
    have eq := high_eq_zero_of_le_cut (s j) (s (j+1)) c (hs (by omega)) (le_of_not_gt hn)
    linarith
  exact (not_lt_of_ge (hs hj)) (hc₀.trans hc₁)

theorem low_block (s : ℕ → ℝ) (start count : ℕ) (c : ℝ) :
    (∑ i ∈ Finset.range count, low (s (start+i)) (s (start+i+1)) c) =
      low (s start) (s (start+count)) c := by
  induction count with
  | zero => simp [low]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, low_add_adjacent]
    rfl

theorem high_block (s : ℕ → ℝ) (start count : ℕ) (c : ℝ) :
    (∑ i ∈ Finset.range count, high (s (start+i)) (s (start+i+1)) c) =
      high (s start) (s (start+count)) c := by
  induction count with
  | zero => simp [high]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, high_add_adjacent]
    rfl

theorem continuous_low {T : Type*} [TopologicalSpace T] {a b c : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => low (a x) (b x) (c x)) := (hb.min hc).sub (ha.min hc)

theorem continuous_high {T : Type*} [TopologicalSpace T] {a b c : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => high (a x) (b x) (c x)) := (hb.max hc).sub (ha.max hc)

end SSet.OrderedPrismMass
