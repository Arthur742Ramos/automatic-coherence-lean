module

public import Mathlib
public import AutomaticCoherence.OrderedPrismCoordinateMass

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory unitInterval

def chamber {n : ℕ} (j : Fin (n+1)) : Set (I × (mk n).toTopObj) :=
  {z | prefixMass z.2 j.val ≤ 1-(z.1 : ℝ) ∧ 1-(z.1 : ℝ) ≤ prefixMass z.2 (j.val+1)}

theorem chamber_closed {n : ℕ} (j : Fin (n+1)) : IsClosed (chamber j) := by
  have c : Continuous (fun z : I × (mk n).toTopObj => 1-(z.1 : ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  exact (isClosed_le ((continuous_prefix j.val).comp continuous_snd) c).inter
    (isClosed_le c ((continuous_prefix (j.val+1)).comp continuous_snd))

theorem chamber_cover {n : ℕ} (z : I × (mk n).toTopObj) : ∃ j, z ∈ chamber j := by
  let c : ℝ := 1-(z.1 : ℝ)
  have lower : 0 ≤ c := sub_nonneg.mpr z.1.property.2
  have upper : c ≤ 1 := sub_le_self _ z.1.property.1
  have exists_i : ∃ j : ℕ, c ≤ prefixMass z.2 (j+1) := ⟨n, by rwa [prefix_last]⟩
  let i := Nat.find exists_i
  have hin : i < n+1 := Nat.lt_succ_of_le (Nat.find_min' exists_i (by rwa [prefix_last]))
  refine ⟨⟨i,hin⟩, ?_, Nat.find_spec exists_i⟩
  change prefixMass z.2 i ≤ c
  by_cases hz : i=0
  · rwa [hz,prefix_first]
  · have contra : ¬ c ≤ prefixMass z.2 (i-1+1) := Nat.find_min exists_i (by omega)
    rw [show i-1+1=i by omega, not_le] at contra
    exact contra.le

theorem lower_supported {n : ℕ} {j i : Fin (n+1)} {z : I × (mk n).toTopObj}
    (hz : z∈chamber j) (h : j < i) : lower z.1 z.2 i=0 := by
  exact low_eq_zero_of_cut_le _ _ _ (prefix_mono _ (by omega))
    (hz.2.trans (prefix_mono _ (show j.val+1 ≤ i.val from h)))

theorem upper_supported {n : ℕ} {j i : Fin (n+1)} {z : I × (mk n).toTopObj}
    (hz : z∈chamber j) (h : i < j) : upper z.1 z.2 i=0 := by
  exact high_eq_zero_of_le_cut _ _ _ (prefix_mono _ (by omega))
    ((prefix_mono _ (show i.val+1 ≤ j.val from h)).trans hz.1)

theorem lower_supported_on_spatial_support {n : ℕ} (t : I) (x : (mk n).toTopObj)
    (i : Fin (n+1)) (h : x.val i=0) : lower t x i=0 := by
  have e := split_coord t x i
  push_cast [h] at e
  linarith [lower_nonneg t x i, upper_nonneg t x i]

theorem upper_supported_on_spatial_support {n : ℕ} (t : I) (x : (mk n).toTopObj)
    (i : Fin (n+1)) (h : x.val i=0) : upper t x i=0 := by
  have e := split_coord t x i
  push_cast [h] at e
  linarith [lower_nonneg t x i, upper_nonneg t x i]

end SSet.OrderedPrismMass
