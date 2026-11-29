import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

structure Gauge (V : Type*) [AddCommGroup V] [Module ℝ V] where
  val : V → ℝ
  zero : val 0 = 0
  add_le : ∀ x y, val (x+y) ≤ val x+val y
  scale : ∀ (c : ℝ) x, val (c • x) = |c| * val x

private theorem norm_sum_le (N : Gauge V) (s : Finset ι) (f : ι → V) :
    N.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.zero.le
  | insert a s ha h =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (N.add_le _ _).trans (add_le_add_left h _)

noncomputable def center (P : ι → V) (s : Finset ι) : V :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, P i

private theorem center_scale (P : ι → V) {s : Finset ι} (hs : s.Nonempty) :
    (s.card : ℝ) • center P s = ∑ i ∈ s, P i := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [center,smul_smul,mul_inv_cancel₀ h,one_smul]

private theorem sum_sub_center (P : ι → V) {s : Finset ι} (hs : s.Nonempty) :
    ∑ i ∈ s, (P i - center P s) = 0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,center_scale P hs,sub_self]

private theorem distance_from_center (N : Gauge V) (P : ι → V) {s : Finset ι} (hs : s.Nonempty)
    {D : ℝ} (i : ι) (hD : ∀ j ∈ s, N.val (P i - P j) ≤ D) :
    N.val (P i - center P s) ≤ D := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have multi : (s.card : ℝ) • (P i - center P s) = ∑ j ∈ s, (P i - P j) := by
    rw [smul_sub,center_scale P hs,Finset.sum_sub_distrib,Finset.sum_const,Nat.cast_smul_eq_nsmul]
  have norm := norm_sum_le N s (fun j => P i - P j)
  rw [←multi,N.scale,abs_of_pos hc] at norm
  have bound : ∑ j ∈ s, N.val (P i - P j) ≤ ∑ _j ∈ s, D := Finset.sum_le_sum hD
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  exact le_of_mul_le_mul_left (norm.trans bound) hc

/-- A nested pair of actual barycentric subdivision vertices enjoys the
strict usual face-cardinality mesh bound, in any real normed space. -/
theorem nested_centers_bound [DecidableEq ι] (N : Gauge V) (P : ι → V)
    {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t) {D : ℝ}
    (diameter : ∀ i ∈ t, ∀ j ∈ t, N.val (P i - P j) ≤ D) :
    N.val (center P t - center P s) ≤ ((t \ s).card : ℝ) / (t.card : ℝ) * D := by
  have ht := hs.mono hst
  have hc : 0 < (t.card : ℝ) := by exact_mod_cast ht.card_pos
  have multi : (t.card : ℝ) • (center P t - center P s) =
      ∑ i ∈ t \ s, (P i - center P s) := by
    have e := Finset.sum_sdiff (f := fun i => P i - center P s) hst
    rw [sum_sub_center P hs,add_zero] at e
    rw [e,Finset.sum_sub_distrib,Finset.sum_const,smul_sub,center_scale P ht,
      Nat.cast_smul_eq_nsmul]
  have norm := norm_sum_le N (t \ s) (fun i => P i - center P s)
  rw [←multi,N.scale,abs_of_pos hc] at norm
  have sumB : ∑ i ∈ t \ s, N.val (P i - center P s) ≤ ∑ _i ∈ t \ s, D := by
    apply Finset.sum_le_sum
    intro i hi
    apply distance_from_center N P hs
    exact fun j hj => diameter i (Finset.mem_sdiff.mp hi).1 j (hst hj)
  rw [Finset.sum_const,nsmul_eq_mul] at sumB
  apply le_of_mul_le_mul_left _ hc
  convert norm.trans sumB using 1
  field_simp

/-- A descendant simplex built from a chain of nonempty faces of the
parent has strictly smaller diameter, with the fixed factor d/(d+1)
whenever the parent has at most d+1 vertices. -/
theorem chain_mesh [DecidableEq ι] (N : Gauge V) (P : ι → V) {s t parent : Finset ι}
    (hs : s.Nonempty) (hst : s ⊆ t) (ht : t ⊆ parent) {d : ℕ}
    (vertices : parent.card ≤ d+1) {D : ℝ} (hD : 0 ≤ D)
    (diameter : ∀ i ∈ parent, ∀ j ∈ parent, N.val (P i - P j) ≤ D) :
    N.val (center P t - center P s) ≤ (d : ℝ)/(d+1) * D := by
  have ht₀ := hs.mono hst
  have htR : 0 < (t.card : ℝ) := by exact_mod_cast ht₀.card_pos
  have hsR : 1 ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have htd : (t.card : ℝ) ≤ (d : ℝ)+1 := by
    exact_mod_cast ((Finset.card_le_card ht).trans vertices)
  have hc : ((t \ s).card : ℝ) + (s.card : ℝ) = (t.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  have ratio : ((t \ s).card : ℝ) / (t.card : ℝ) ≤ (d : ℝ)/(d+1) := by
    have hd : 0 < (d : ℝ) + 1 := by positivity
    have invBound : 1 / ((d : ℝ)+1) ≤ 1 / (t.card : ℝ) :=
      one_div_le_one_div_of_le htR htd
    have hnum : ((t \ s).card : ℝ) ≤ (t.card : ℝ)-1 := by linarith
    calc
      _ ≤ ((t.card : ℝ)-1) / (t.card : ℝ) := div_le_div_of_nonneg_right hnum htR.le
      _ = 1 - 1 / (t.card : ℝ) := by rw [sub_div,div_self htR.ne']
      _ ≤ 1 - 1 / ((d : ℝ)+1) := sub_le_sub_left invBound _
      _ = (d : ℝ)/(d+1) := by field_simp; ring
  exact (nested_centers_bound N P hs hst (fun i hi j hj => diameter i (ht hi) j (ht hj))).trans
    (mul_le_mul_of_nonneg_right ratio hD)

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
