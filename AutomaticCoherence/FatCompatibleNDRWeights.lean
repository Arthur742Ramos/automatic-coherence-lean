module

public import Mathlib
public import AutomaticCoherence.FatCompatibleNDRShare

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.FatCompatibleNDR
open SimplexCategory
open unitInterval

noncomputable def minMass (m : Nat) (p : (mk m).toTopObj) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m+1) => (p.val i : ℝ))

theorem minMass_le (m : Nat) (p : (mk m).toTopObj) (i : Fin (m+1)) :
    minMass m p≤(p.val i : ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem minMass_attained (m : Nat) (p : (mk m).toTopObj) :
    ∃ i : Fin (m+1), minMass m p=(p.val i : ℝ) := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (m+1) => (p.val i : ℝ))
  exact ⟨i,eq⟩

theorem minMass_nonneg (m : Nat) (p : (mk m).toTopObj) : 0 ≤ minMass m p := by
  obtain ⟨i,e⟩ := minMass_attained m p
  rw [e]
  exact (p.val i).property

theorem minMass_zero (m : Nat) (p : (mk m).toTopObj) :
    minMass m p=0 ↔ p∈simplexCoordinateBoundary m := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := minMass_attained m p
    exact ⟨i,NNReal.eq (e.symm.trans h)⟩
  · rintro ⟨i,h⟩
    apply le_antisymm _ (minMass_nonneg m p)
    have le := minMass_le m p i
    rw [h] at le
    exact le

theorem continuous_minMass (m : Nat) : Continuous (minMass m) := by
  apply Continuous.finset_inf'_apply
  intro i _
  exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

noncomputable def cap (m : Nat) : ℝ := 1/(2*(m+1 : ℝ))
theorem cap_pos (m : Nat) : 0 < cap m := by unfold cap; positivity

noncomputable def dropMass (m : Nat) (t : I) (p : (mk m).toTopObj) : ℝ :=
  (t : ℝ)*min (minMass m p) (cap m)

theorem dropMass_nonneg (m : Nat) (t : I) (p : (mk m).toTopObj) : 0 ≤ dropMass m t p :=
  mul_nonneg t.property.1 (le_min (minMass_nonneg m p) (cap_pos m).le)

theorem dropMass_le_min (m : Nat) (t : I) (p : (mk m).toTopObj) : dropMass m t p ≤ minMass m p := by
  unfold dropMass
  exact (mul_le_of_le_one_left (le_min (minMass_nonneg m p) (cap_pos m).le)
    t.property.2).trans (min_le_left _ _)

theorem dropMass_le_cap (m : Nat) (t : I) (p : (mk m).toTopObj) : dropMass m t p ≤ cap m := by
  unfold dropMass
  exact (mul_le_of_le_one_left (le_min (minMass_nonneg m p) (cap_pos m).le)
    t.property.2).trans (min_le_right _ _)

noncomputable def normalizer (m : Nat) (t : I) (p : (mk m).toTopObj) : ℝ :=
  1-(m+1 : ℝ)*dropMass m t p

theorem normalized_at_least_half (m : Nat) (t : I) (p : (mk m).toTopObj) :
    (1/2 : ℝ) ≤ normalizer m t p := by
  have upper := dropMass_le_cap m t p
  have pos : (0 : ℝ)<(m+1 : ℝ) := by positivity
  have cap_times : (m+1 : ℝ)*cap m=1/2 := by
    unfold cap
    field_simp
  have h := mul_le_mul_of_nonneg_left upper pos.le
  rw [cap_times] at h
  unfold normalizer
  linarith

theorem normalizer_positive (m : Nat) (t : I) (p : (mk m).toTopObj) :
    0 < normalizer m t p := (by norm_num : (0:ℝ)<1/2).trans_le (normalized_at_least_half m t p)

theorem continuous_dropMass (m : Nat) : Continuous (fun z : I×(mk m).toTopObj => dropMass m z.1 z.2) := by
  exact (continuous_subtype_val.comp continuous_fst).mul
    (((continuous_minMass m).comp continuous_snd).min continuous_const)

theorem continuous_normalizer (m : Nat) :
    Continuous (fun z : I×(mk m).toTopObj => normalizer m z.1 z.2) :=
  continuous_const.sub (continuous_const.mul (continuous_dropMass m))

end SSet.FatCompatibleNDR
