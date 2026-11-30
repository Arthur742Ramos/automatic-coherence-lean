module

public import Mathlib
public import AutomaticCoherence.CompactRelativeFatFilling

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.FatCompatibleNDR
open SimplexCategory

/-- Subtraction is distributed proportionally amongst literal copies
of the same original ordinal. Division by an absent coordinate is
defined as zero; the inequalities below force the share to vanish. -/
noncomputable def share (own group amount : ℝ) : ℝ := own*amount/group

theorem share_nonnegative {own group amount : ℝ} (o : 0 ≤ own)
    (g : 0 ≤ group) (a : 0 ≤ amount) : 0 ≤ share own group amount :=
  div_nonneg (mul_nonneg o a) g

theorem share_le_own {own group amount : ℝ} (o : 0 ≤ own)
    (g : 0 ≤ group) (a : amount ≤ group) : share own group amount ≤ own := by
  rcases g.eq_or_lt with r|h
  · simp [share,←r,o]
  · exact (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left a o)

/-- Correct continuity at an empty group, including arbitrarily many
repeated slots and no nonzero denominator assumption there. -/
theorem continuous_share {T : Type*} [TopologicalSpace T]
    {own group amount : T→ℝ} (co : Continuous own) (cg : Continuous group) (ca : Continuous amount)
    (own0 : ∀ x, 0 ≤ own x) (group0 : ∀ x, 0 ≤ group x) (amount0 : ∀ x, 0 ≤ amount x)
    (own_le : ∀ x, own x ≤ group x) (amount_le : ∀ x, amount x ≤ group x) :
    Continuous fun x => share (own x) (group x) (amount x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases zero : group x=0
  · have oz : own x=0 := le_antisymm (zero ▸ own_le x) (own0 x)
    change Filter.Tendsto (fun y => share (own y) (group y) (amount y)) (nhds x)
      (nhds (share (own x) (group x) (amount x)))
    rw [zero,oz]
    simp only [share,zero_mul,zero_div]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    · simpa [oz] using (co.continuousAt (x := x)).tendsto
    · exact fun y => share_nonnegative (own0 y) (group0 y) (amount0 y)
    · exact fun y => share_le_own (own0 y) (group0 y) (amount_le y)
  · exact (co.continuousAt.mul ca.continuousAt).div cg.continuousAt zero

end SSet.FatCompatibleNDR
