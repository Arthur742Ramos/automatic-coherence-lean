module

public import Mathlib
public import AutomaticCoherence.EqualDurationRouteNormalForm

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees unitInterval

noncomputable section
variable {X : Type*} [TopologicalSpace X]

namespace TimedPath
variable {n m k : Nat} {a b c d : X}

theorem zero_endpoints (q : TimedPath 0 b c) : b=c := by
  have e : beginAt 0=endAt 0 := Subtype.ext (by simp [beginAt,endAt])
  rw [←q.source,e,q.target]

def point (a : X) : TimedPath 0 a a := ⟨ContinuousMap.const _ a,rfl,rfl⟩

/-- Same literal continuous physical-time concatenation, also allowing
zero-duration formal units. Their source and target agree. -/
def appendAny (p : TimedPath n a b) (q : TimedPath m b c) : TimedPath (n+m) a c where
  run := by
    let left (t : Clock (n+m)) := p.eval t
    let right (t : Clock (n+m)) := q.eval ((t:ℝ)-n)
    refine ⟨fun t => if (t:ℝ) ≤ n then left t else right t,?_⟩
    apply continuous_if_le continuous_subtype_val continuous_const
      (p.continuous_eval.comp continuous_subtype_val).continuousOn
      (q.continuous_eval.comp (continuous_subtype_val.sub continuous_const)).continuousOn
    intro t ht
    change p.eval (t:ℝ)=q.eval ((t:ℝ)-n)
    rw [ht,sub_self,p.eval_target le_rfl,q.eval_source le_rfl]
  source := by
    change (if (0:ℝ) ≤ n then p.eval 0 else q.eval (0-n))=a
    rw [if_pos (Nat.cast_nonneg n),p.eval_source le_rfl]
  target := by
    change (if ((n+m:Nat):ℝ) ≤ n then p.eval ((n+m:Nat):ℝ) else q.eval (((n+m:Nat):ℝ)-n))=c
    by_cases hz : m=0
    · subst m
      rw [Nat.add_zero,if_pos le_rfl,p.eval_target le_rfl,q.zero_endpoints]
    · have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hz
      rw [Nat.cast_add,if_neg (by linarith),add_sub_cancel_left,q.eval_target le_rfl]

theorem appendAny_eval (p : TimedPath n a b) (q : TimedPath m b c) (t : ℝ) :
    (appendAny p q).eval t = if t ≤ n then p.eval t else q.eval (t-n) := by
  by_cases e₀ : t≤0
  · rw [(appendAny p q).eval_source e₀,if_pos (e₀.trans (Nat.cast_nonneg n)),p.eval_source e₀]
  by_cases e₁ : ((n+m:Nat):ℝ) ≤ t
  · rw [(appendAny p q).eval_target e₁]
    rw [Nat.cast_add] at e₁
    by_cases h : t ≤ n
    · rw [if_pos h,p.eval_target (by linarith [Nat.cast_nonneg (α:=ℝ) m])]
      have hm : (m:ℝ)=0 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
      have hm' : m=0 := by exact_mod_cast hm
      subst m
      exact q.zero_endpoints.symm
    · rw [if_neg h,q.eval_target (by linarith)]
  · have ht : t∈Set.Icc (0:ℝ) ((n+m:Nat):ℝ) := ⟨by linarith,by linarith⟩
    rw [show (appendAny p q).eval t = (appendAny p q).run ⟨t,ht⟩ from
      (appendAny p q).eval_in_range ⟨t,ht⟩]
    rfl

theorem appendAny_positive (p : TimedPath n a b) (q : TimedPath m b c) (hm : 0 < m) :
    appendAny p q=append p q hm := by
  apply ext
  intro t
  rw [←eval_in_range,←eval_in_range,appendAny_eval,append_eval]

theorem appendAny_assoc_eval (p : TimedPath n a b) (q : TimedPath m b c) (r : TimedPath k c d)
    (t : ℝ) :
    (appendAny (appendAny p q) r).eval t = (appendAny p (appendAny q r)).eval t := by
  simp only [appendAny_eval,Nat.cast_add]
  by_cases h : t≤(n:ℝ)
  · have e : t≤(n:ℝ)+(m:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    simp only [if_pos h,if_pos e]
  · by_cases e : t≤(n:ℝ)+(m:ℝ)
    · have e' : t-(n:ℝ) ≤ m := by linarith
      simp only [if_neg h,if_pos e,if_pos e']
    · have e' : ¬ (t-(n:ℝ) ≤ m) := by linarith
      simp only [if_neg h,if_neg e,if_neg e']
      rw [show t-((n:ℝ)+(m:ℝ))=t-(n:ℝ)-(m:ℝ) by ring]

@[simp] theorem left_point_eval (p : TimedPath n a b) (t : ℝ) :
    (appendAny (point a) p).eval t=p.eval t := by
  rw [appendAny_eval,Nat.cast_zero]
  split_ifs with h
  · exact (p.eval_source h).symm
  · rw [sub_zero]

@[simp] theorem right_point_eval (p : TimedPath n a b) (t : ℝ) :
    (appendAny p (point b)).eval t=p.eval t := by
  rw [appendAny_eval]
  split_ifs with h
  · rfl
  · exact (p.eval_target (le_of_lt (lt_of_not_ge h))).symm

end TimedPath
end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
