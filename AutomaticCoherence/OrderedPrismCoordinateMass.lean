module

public import Mathlib
public import AutomaticCoherence.OrderedPrismMass

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory unitInterval

noncomputable def weight {n : ℕ} (x : (mk n).toTopObj) (i : ℕ) : ℝ :=
  if h : i < n+1 then (x.val ⟨i,h⟩ : ℝ) else 0

noncomputable def prefixMass {n : ℕ} (x : (mk n).toTopObj) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, weight x j

theorem weight_nonneg {n : ℕ} (x : (mk n).toTopObj) (i : ℕ) : 0 ≤ weight x i := by
  unfold weight
  split <;> positivity

theorem prefix_succ {n : ℕ} (x : (mk n).toTopObj) (i : ℕ) :
    prefixMass x (i+1)=prefixMass x i + weight x i := Finset.sum_range_succ _ _

theorem prefix_mono {n : ℕ} (x : (mk n).toTopObj) : Monotone (prefixMass x) := by
  apply monotone_nat_of_le_succ
  intro a
  rw [prefix_succ]
  linarith [weight_nonneg x a]

theorem prefix_first {n : ℕ} (x : (mk n).toTopObj) : prefixMass x 0=0 := by simp [prefixMass]

theorem prefix_last {n : ℕ} (x : (mk n).toTopObj) : prefixMass x (n+1)=1 := by
  unfold prefixMass
  rw [← Fin.sum_univ_eq_sum_range (f := weight x)]
  simp only [weight, Fin.is_lt, dif_pos, Fin.eta]
  exact_mod_cast x.property

theorem continuous_prefix {n : ℕ} (i : ℕ) :
    Continuous (fun x : (mk n).toTopObj => prefixMass x i) := by
  unfold prefixMass
  apply continuous_finset_sum
  intro j _
  unfold weight
  split
  · exact NNReal.continuous_coe.comp ((continuous_apply _).comp continuous_subtype_val)
  · exact continuous_const

noncomputable def lower {n : ℕ} (t : I) (x : (mk n).toTopObj) (i : Fin (n+1)) : ℝ :=
  low (prefixMass x i.val) (prefixMass x (i.val+1)) (1-(t : ℝ))

noncomputable def upper {n : ℕ} (t : I) (x : (mk n).toTopObj) (i : Fin (n+1)) : ℝ :=
  high (prefixMass x i.val) (prefixMass x (i.val+1)) (1-(t : ℝ))

theorem lower_nonneg {n : ℕ} (t : I) (x : (mk n).toTopObj) (i : Fin (n+1)) :
    0 ≤ lower t x i := low_nonneg _ _ _ (prefix_mono x (by omega))

theorem upper_nonneg {n : ℕ} (t : I) (x : (mk n).toTopObj) (i : Fin (n+1)) :
    0 ≤ upper t x i := high_nonneg _ _ _ (prefix_mono x (by omega))

theorem split_coord {n : ℕ} (t : I) (x : (mk n).toTopObj) (i : Fin (n+1)) :
    lower t x i + upper t x i = (x.val i : ℝ) := by
  rw [lower,upper,low_add_high,prefix_succ]
  simp [weight,i.isLt]

theorem positive_low_before_high {n : ℕ} (t : I) (x : (mk n).toTopObj) (i j : Fin (n+1))
    (hi : 0 < lower t x i) (hj : 0 < upper t x j) : i ≤ j :=
  cut_order (prefix_mono x) hi hj

theorem lower_one {n : ℕ} (x : (mk n).toTopObj) (i : Fin (n+1)) :
    lower 1 x i=0 := by
  apply low_eq_zero_of_cut_le _ _ _ (prefix_mono x (by omega))
  rw [show (1-(↑(1 : I) : ℝ))=0 by simp, ←prefix_first x]
  exact prefix_mono x (Nat.zero_le _)

theorem upper_zero {n : ℕ} (x : (mk n).toTopObj) (i : Fin (n+1)) :
    upper 0 x i=0 := by
  apply high_eq_zero_of_le_cut _ _ _ (prefix_mono x (by omega))
  rw [show (1-(↑(0 : I) : ℝ))=1 by simp, ←prefix_last x]
  exact prefix_mono x (by omega)

theorem continuous_lower {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun z : I × (mk n).toTopObj => lower z.1 z.2 i) :=
  continuous_low ((continuous_prefix i.val).comp continuous_snd)
    ((continuous_prefix (i.val+1)).comp continuous_snd)
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))

theorem continuous_upper {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun z : I × (mk n).toTopObj => upper z.1 z.2 i) :=
  continuous_high ((continuous_prefix i.val).comp continuous_snd)
    ((continuous_prefix (i.val+1)).comp continuous_snd)
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))

end SSet.OrderedPrismMass
