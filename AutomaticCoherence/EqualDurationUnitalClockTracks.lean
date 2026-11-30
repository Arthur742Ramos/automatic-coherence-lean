module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalReference

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval GeometricTrack GeometricTrackClasses
noncomputable section
variable {K : KanComplex}

private def shift (x : ℝ) : C(ℝ,ℝ) := ⟨fun y => x+y,continuous_const.add continuous_id⟩

def affineClock (n : ℕ) : Path (0:ℝ) (n:ℝ) where
  toFun t := (n:ℝ)*(t:ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val
  source' := by simp
  target' := by simp

private def shiftedClock {n m : Nat} (p : Path (0:ℝ) (m:ℝ)) :
    Path (n:ℝ) ((n+m:Nat):ℝ) :=
  (p.map (shift n).continuous).cast (by simp [shift]) (by simp [shift,Nat.cast_add])

/-- Dyadic traversal's physical clock: each formal identity contributes
a flat interval, and every original leaf gets physical length one. -/
def clock : ∀ {a b : K.Obj} (T : Expr K a b), Path (0:ℝ) (len T:ℝ)
  | _,_,.unit => Path.cast (Path.refl (0:ℝ)) rfl (by simp [len])
  | _,_,.leaf _ => affineClock 1
  | _,_,.node L R => (clock L).trans (shiftedClock (n:=len L) (clock R))

private theorem shifted_clock_eval {n m : Nat} (p : Path (0:ℝ) (m:ℝ)) (t : I) :
    shiftedClock (n:=n) p t=(n:ℝ)+p t := rfl

theorem clock_range {a b : K.Obj} (T : Expr K a b) (t : I) :
    (clock T t)∈Set.Icc (0:ℝ) (len T:ℝ) := by
  induction T generalizing t with
  | unit => simp [clock,len]
  | leaf p =>
    change ((1:ℕ):ℝ)*(t:ℝ)∈Set.Icc (0:ℝ) ((1:ℕ):ℝ)
    rw [Nat.cast_one,one_mul]
    exact t.property
  | node L R hL hR =>
    rw [clock,Path.trans_apply]
    split_ifs with ht
    · have h := hL (⟨2*(t:ℝ),by
        constructor <;> linarith [t.property.1]⟩ : I)
      have u : (len L:ℝ)≤(len (.node L R):ℝ) := by simp [len,Nat.cast_add,Nat.cast_nonneg]
      exact ⟨h.1,h.2.trans u⟩
    · rw [shifted_clock_eval]
      have h := hR (⟨2*(t:ℝ)-1,by
        constructor <;> linarith [t.property.2]⟩ : I)
      have w : (0:ℝ)≤len L := Nat.cast_nonneg _
      exact ⟨add_nonneg w h.1,by simpa only [len,Nat.cast_add] using add_le_add_right h.2 (len L:ℝ)⟩

private theorem timed_left {a b c : K.Obj} (L : Expr K a b) (R : Expr K b c) (x : ℝ)
    (h : x≤len L) : (timed (.node L R)).eval x=(timed L).eval x := by
  rw [timed,TimedPath.appendAny_eval,if_pos h]

private theorem timed_right {a b c : K.Obj} (L : Expr K a b) (R : Expr K b c) (x : ℝ)
    (h : 0≤x) : (timed (.node L R)).eval ((len L:ℝ)+x)=(timed R).eval x := by
  rw [timed,TimedPath.appendAny_eval]
  by_cases e : ((len L:ℝ)+x)≤len L
  · have hz : x=0 := by linarith
    rw [if_pos e,hz,add_zero,TimedPath.eval_target _ le_rfl,TimedPath.eval_source _ le_rfl]
  · rw [if_neg e,add_sub_cancel_left]

/-- Physical clock evaluation reproduces the literal original path,
including degenerate identity edges and the exact concatenation seam. -/
theorem timed_clock_eval {a b : K.Obj} (T : Expr K a b) (t : I) :
    (timed T).eval (clock T t)=path T t := by
  induction T generalizing t with
  | unit => rfl
  | leaf p =>
    have h := congrFun (congrArg DFunLike.coe (TimedPath.unit_normalized (K.realizedEdge p))) t
    exact h
  | node L R hL hR =>
    rw [clock,path,Path.trans_apply,Path.trans_apply]
    split_ifs
    · rw [timed_left L R _ (clock_range L _).2,hL]
    · rw [shifted_clock_eval,timed_right L R _ (clock_range R _).1,hR]

private def lineTrack {x y : ℝ} (p q : Path x y) : p.Homotopy q where
  toFun z := (1-(z.1:ℝ))*p z.2+(z.1:ℝ)*q z.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp
  prop' s t h := by
    rcases h with a|b
    · subst t
      simp [p.source,q.source]
      ring
    · rw [Set.mem_singleton_iff] at b
      subst t
      simp [p.target,q.target]
      ring

private def evaluate {a b : K.Obj} (T : Expr K a b) :=
  (⟨(timed T).eval,(timed T).continuous_eval⟩ : C(ℝ,K.realization))

/-- One actual endpoint-fixed homotopy from the equal-duration
reference through each chosen syntactic unit's flat dyadic pause. -/
def referenceTrack {a b : K.Obj} (T : Expr K a b) : (uniform T).Homotopy (path T) := by
  let E := evaluate T
  let H := (lineTrack (affineClock (len T)) (clock T)).map E
  refine ContinuousMap.HomotopyRel.cast H ?_ ?_
  · apply ContinuousMap.ext
    intro s
    rfl
  · apply ContinuousMap.ext
    exact timed_clock_eval T

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
