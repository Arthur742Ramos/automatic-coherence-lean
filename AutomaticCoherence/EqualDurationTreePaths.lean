module

public import Mathlib
public import AutomaticCoherence.EqualDurationTraversalPaths

@[expose] public section

open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees
variable {K : KanComplex}

noncomputable def TimedPath.unit {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    TimedPath 1 a b where
  run := by
    let f (t : Clock 1) : I := ⟨t.val,by
      change t.val∈Set.Icc (0:ℝ) 1
      have h := t.property
      change t.val∈Set.Icc (0:ℝ) ((1:Nat):ℝ) at h
      rwa [Nat.cast_one] at h⟩
    exact ⟨fun t => p (f t), p.continuous.comp (continuous_subtype_val.subtype_mk (fun t => (f t).property))⟩
  source := p.source
  target := by
    change p ⟨((1:Nat):ℝ),_⟩=b
    simp only [Nat.cast_one]
    exact p.target

noncomputable def TimedPath.normalized {X : Type*} [TopologicalSpace X] {a b : X} {n : Nat}
    (p : TimedPath n a b) : Path a b where
  toFun t := p.eval ((n:ℝ)*(t:ℝ))
  continuous_toFun := p.continuous_eval.comp (continuous_const.mul continuous_subtype_val)
  source' := p.eval_source (by simp)
  target' := p.eval_target (by simp)

theorem TimedPath.unit_normalized {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    (TimedPath.unit p).normalized=p := by
  apply Path.ext
  funext t
  change (TimedPath.unit p).eval ((1:Nat)*(t:ℝ))=p t
  simp only [Nat.cast_one,one_mul]
  exact (TimedPath.unit p).eval_in_range (⟨t.val,by
    change t.val∈Set.Icc (0:ℝ) ((1:Nat):ℝ)
    rw [Nat.cast_one]
    exact t.property⟩ : Clock 1)

def duration : ∀ {a b : K.Obj}, Tree K a b → Nat
  | _,_,.leaf _ => 1
  | _,_,.node l r => duration l+duration r

theorem duration_pos {a b : K.Obj} (T : Tree K a b) : 0 < duration T := by
  induction T with
  | leaf p => exact Nat.zero_lt_one
  | node l r L R => exact Nat.add_pos_left L _

/-- Each original leaf is traversed for exactly one unit of time, so
each gets equal duration when the whole path is normalized to [0,1]. -/
noncomputable def timedTree : ∀ {a b : K.Obj} (T : Tree K a b),
    TimedPath (duration T) (K.realizedVertex a) (K.realizedVertex b)
  | _,_,.leaf p => TimedPath.unit (K.realizedEdge p)
  | _,_,.node l r => .append (timedTree l) (timedTree r) (duration_pos r)

noncomputable def referencePath {a b : K.Obj} (T : Tree K a b) :
    Path (K.realizedVertex a) (K.realizedVertex b) := (timedTree T).normalized

theorem route_duration {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    duration T=duration U := by
  induction R with
  | ident => rfl
  | rotate l m r => exact Nat.add_assoc _ _ _
  | trans H J ihH ihJ => exact ihH.trans ihJ
  | symm H ih => exact ih.symm
  | left H r ih => exact congrArg (·+duration r) ih
  | right l H ih => exact congrArg (duration l+·) ih

/-- The entire actual physical-time path, not just its class or its
endpoints, is unchanged under an arbitrary nested binary reassociation. -/
theorem route_timed_eval {a b : K.Obj} {T U : Tree K a b} (R : Route T U) (t : ℝ) :
    (timedTree T).eval t=(timedTree U).eval t := by
  induction R generalizing t with
  | ident => rfl
  | rotate l m r => exact TimedPath.append_assoc_eval _ _ _ (duration_pos m) (duration_pos r) t
  | trans H J ihH ihJ => exact (ihH t).trans (ihJ t)
  | symm H ih => exact (ih t).symm
  | left H r ih =>
    simp only [timedTree]
    erw [TimedPath.append_eval,TimedPath.append_eval]
    simp only [route_duration H,ih t]
  | right l H ih =>
    simp only [timedTree]
    erw [TimedPath.append_eval,TimedPath.append_eval]
    simp only [ih]

theorem route_reference_path {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    referencePath T=referencePath U := by
  apply Path.ext
  funext t
  change (timedTree T).eval ((duration T:ℝ)*(t:ℝ))=(timedTree U).eval ((duration U:ℝ)*(t:ℝ))
  rw [route_timed_eval R,route_duration R]

end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
