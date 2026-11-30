module

public import AutomaticCoherence.NativeGeometricLeafNaturality
public import Mathlib

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open unitInterval

variable {X : Type*} [TopologicalSpace X]

abbrev Clock (n : Nat) := Set.Icc (0:ℝ) (n:ℝ)

private theorem clock_nonneg (n : Nat) : (0:ℝ) ≤ n := Nat.cast_nonneg _

def beginAt (n : Nat) : Clock n := ⟨0,le_rfl,clock_nonneg n⟩
def endAt (n : Nat) : Clock n := ⟨n,clock_nonneg n,le_rfl⟩

/-- A continuous path on an actual interval of integral duration. -/
structure TimedPath (n : Nat) (a b : X) where
  run : C(Clock n,X)
  source : run (beginAt n)=a
  target : run (endAt n)=b

theorem ext {n : Nat} {a b : X} {p q : TimedPath n a b}
    (e : ∀ t, p.run t=q.run t) : p=q := by
  cases p
  cases q
  congr
  exact ContinuousMap.ext e

namespace TimedPath
variable {n m k : Nat} {a b c d : X}

noncomputable def eval (p : TimedPath n a b) (t : ℝ) : X :=
  p.run (Set.projIcc (0:ℝ) (n:ℝ) (clock_nonneg n) t)

theorem continuous_eval (p : TimedPath n a b) : Continuous p.eval :=
  p.run.continuous.comp continuous_projIcc

theorem eval_source (p : TimedPath n a b) {t : ℝ} (ht : t≤0) : p.eval t=a := by
  unfold eval
  rw [Set.projIcc_of_le_left _ ht]
  exact p.source

theorem eval_target (p : TimedPath n a b) {t : ℝ} (ht : (n:ℝ) ≤ t) : p.eval t=b := by
  unfold eval
  rw [Set.projIcc_of_right_le _ ht]
  exact p.target

theorem eval_in_range (p : TimedPath n a b) (t : Clock n) : p.eval t=p.run t := by
  unfold eval
  rw [Set.projIcc_of_mem _ t.property]

/-- Exact physical-time concatenation, giving each constituent its
full duration. Unlike binary dyadic sampling this is associative
on the nose after the equality of total durations. -/
noncomputable def append (p : TimedPath n a b) (q : TimedPath m b c) (hm : 0 < m) :
    TimedPath (n+m) a c where
  run := by
    let left (t : Clock (n+m)) := p.eval t
    let right (t : Clock (n+m)) := q.eval ((t:ℝ)-n)
    refine ⟨fun t => if (t:ℝ) ≤ n then left t else right t,?_⟩
    apply continuous_if_le continuous_subtype_val continuous_const
      (p.continuous_eval.comp continuous_subtype_val).continuousOn
      (q.continuous_eval.comp (continuous_subtype_val.sub continuous_const)).continuousOn
    intro t ht
    change p.eval (t:ℝ) = q.eval ((t:ℝ)-n)
    rw [ht,sub_self,p.eval_target le_rfl,q.eval_source le_rfl]
  source := by
    change (if (0:ℝ) ≤ n then p.eval 0 else q.eval (0-n))=a
    rw [if_pos (clock_nonneg n),p.eval_source le_rfl]
  target := by
    change (if ((n+m:Nat):ℝ) ≤ n then p.eval ((n+m:Nat):ℝ)
      else q.eval (((n+m:Nat):ℝ)-n))=c
    rw [Nat.cast_add,if_neg (by exact not_le.mpr (lt_add_of_pos_right _ (by exact_mod_cast hm)))]
    rw [add_sub_cancel_left]
    exact q.eval_target le_rfl

theorem append_eval (p : TimedPath n a b) (q : TimedPath m b c) (hm : 0 < m) (t : ℝ) :
    (append p q hm).eval t = if t ≤ n then p.eval t else q.eval (t-n) := by
  by_cases e₀ : t≤0
  · rw [(append p q hm).eval_source e₀,if_pos (e₀.trans (clock_nonneg n)),p.eval_source e₀]
  by_cases e₁ : ((n+m:Nat):ℝ) ≤ t
  · rw [(append p q hm).eval_target e₁]
    rw [Nat.cast_add] at e₁
    have mm : (0:ℝ) < m := by exact_mod_cast hm
    rw [if_neg (by linarith),q.eval_target (by linarith)]
  · have ht : t∈Set.Icc (0:ℝ) ((n+m:Nat):ℝ) := ⟨by linarith,by linarith⟩
    rw [show (append p q hm).eval t = (append p q hm).run ⟨t,ht⟩ from
      (append p q hm).eval_in_range ⟨t,ht⟩]
    rfl

/-- Associativity of the entire physically timed traversal, with all
individual segment durations unchanged. -/
theorem append_assoc_eval (p : TimedPath n a b) (q : TimedPath m b c) (r : TimedPath k c d)
    (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    (append (append p q hm) r hk).eval t =
      (append p (append q r hk) (by omega)).eval t := by
  simp only [append_eval,Nat.cast_add]
  by_cases h : t≤(n:ℝ)
  · have e : t≤(n:ℝ)+(m:ℝ) := by linarith [clock_nonneg m]
    simp only [if_pos h,if_pos e]
  · by_cases e : t≤(n:ℝ)+(m:ℝ)
    · have e' : t-(n:ℝ) ≤ m := by linarith
      simp only [if_neg h,if_pos e,if_pos e']
    · have e' : ¬ (t-(n:ℝ) ≤ m) := by linarith
      simp only [if_neg h,if_neg e,if_neg e']
      congr 1
      ring

end TimedPath
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
