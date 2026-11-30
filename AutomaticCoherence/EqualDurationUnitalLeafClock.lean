module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalSchedule

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval
open private shiftedClock shifted_clock_eval from EqualDurationUnitalClockTracks
open private lowTime highTime from EqualDurationUnitalAmbientClock
noncomputable section
variable {K : KanComplex}

/-- Pointwise transformations at labelled leaves and strictly
identity transformations at formal units. -/
inductive Action : ∀ {a b : K.Obj}, Expr K a b → Expr K a b → Type
  | unit {a : K.Obj} : Action (Expr.unit (a:=a)) .unit
  | leaf {a b : K.Obj} {p q : K.PathSpace a b} : K.Path2 p q → Action (.leaf p) (.leaf q)
  | node {a b c : K.Obj} {L L' : Expr K a b} {R R' : Expr K b c} :
      Action L L' → Action R R' → Action (.node L R) (.node L' R')

def geomAction : ∀ {a b : K.Obj} {T U : Expr K a b}, Action T U → (path T).Homotopy (path U)
  | _,_,_,_,.unit => Path.Homotopy.refl _
  | _,_,_,_,.leaf e => K.realizedPath2 e
  | _,_,_,_,.node A B => (geomAction A).hcomp (geomAction B)

def atTime : ∀ {a b : K.Obj} {T U : Expr K a b}, Action T U → I →
    TimedPath (len T) (K.realizedVertex a) (K.realizedVertex b)
  | _,_,_,_,.unit,_ => TimedPath.point _
  | _,_,_,_,.leaf e,s => TimedPath.unit ((K.realizedPath2 e).eval s)
  | _,_,_,_,.node A B,s => TimedPath.appendAny (atTime A s) (atTime B s)

def leafPhysical {a b : K.Obj} {T U : Expr K a b} (A : Action T U) (s : I) (t : ℝ) :=
  (atTime A s).eval t

theorem action_len {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    len T=len U := by
  induction A with
  | unit => rfl
  | leaf => rfl
  | node A B hA hB => exact congrArg₂ Nat.add hA hB

theorem action_clock {a b : K.Obj} {T U : Expr K a b} (A : Action T U) (t : I) :
    clock T t=clock U t := by
  induction A generalizing t with
  | unit => rfl
  | leaf => rfl
  | node A B hA hB =>
    rw [clock,clock,Path.trans_apply,Path.trans_apply]
    split_ifs
    · rw [hA]
    · rw [shifted_clock_eval,shifted_clock_eval,hB,congrArg (fun n : Nat => (n:ℝ)) (action_len A)]

theorem physical_source {a b : K.Obj} {T U : Expr K a b} (A : Action T U) (t : ℝ) :
    leafPhysical A 0 t=(timed T).eval t := by
  induction A generalizing t with
  | unit => rfl
  | leaf e => change (TimedPath.unit ((K.realizedPath2 e).eval 0)).eval t=_
              rw [Path.Homotopy.eval_zero]
              rfl
  | node A B hA hB =>
    unfold leafPhysical at hA hB ⊢
    rw [atTime,timed,TimedPath.appendAny_eval,TimedPath.appendAny_eval,hA,hB]

theorem physical_target {a b : K.Obj} {T U : Expr K a b} (A : Action T U) (t : ℝ) :
    leafPhysical A 1 t=(timed U).eval t := by
  induction A generalizing t with
  | unit => rfl
  | leaf e => change (TimedPath.unit ((K.realizedPath2 e).eval 1)).eval t=_
              rw [Path.Homotopy.eval_one]
              rfl
  | node A B hA hB =>
    unfold leafPhysical at hA hB ⊢
    rw [atTime,timed,TimedPath.appendAny_eval,TimedPath.appendAny_eval,hA,hB]
    simp only [congrArg (fun n : Nat => (n:ℝ)) (action_len A)]

theorem physical_continuous {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    Continuous (fun z : I×ℝ => leafPhysical A z.1 z.2) := by
  induction A with
  | unit => exact continuous_const
  | leaf e =>
    let f : C(ℝ,I) := ⟨Set.projIcc (0:ℝ) 1 zero_le_one,continuous_projIcc⟩
    have eq (z : I×ℝ) : leafPhysical (.leaf e) z.1 z.2=(K.realizedPath2 e) (z.1,f z.2) := by
      let x := Set.projIcc (0:ℝ) ((1:Nat):ℝ) (Nat.cast_nonneg _) z.2
      let y : I := ⟨x.val,x.prop.1,x.prop.2.trans_eq (Nat.cast_one (R:=ℝ))⟩
      change (K.realizedPath2 e) (z.1,y)=(K.realizedPath2 e) (z.1,f z.2)
      apply congrArg (fun u : I => (K.realizedPath2 e) (z.1,u))
      apply Subtype.ext
      change max (0:ℝ) (min ((1:Nat):ℝ) z.2)=max 0 (min 1 z.2)
      rw [Nat.cast_one]
    simp only [eq]
    exact (K.realizedPath2 e).continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  | @node a b c L L' R R' A B hA hB =>
    change Continuous (fun z : I×ℝ =>
      (TimedPath.appendAny (atTime A z.1) (atTime B z.1)).eval z.2)
    simp only [TimedPath.appendAny_eval]
    have hr : Continuous (fun z : I×ℝ => leafPhysical B z.1 (z.2-(len L:ℝ))) :=
      hB.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    apply continuous_if_le continuous_snd continuous_const hA.continuousOn hr.continuousOn
    intro z hz
    change (atTime A z.1).eval z.2=(atTime B z.1).eval (z.2-(len L:ℝ))
    rw [hz,sub_self,TimedPath.eval_target _ le_rfl,TimedPath.eval_source _ le_rfl]

set_option maxHeartbeats 800000 in
theorem physical_evaluates {a b : K.Obj} {T U : Expr K a b} (A : Action T U) (z : I×I) :
    leafPhysical A z.1 (clock T z.2)=geomAction A z := by
  induction A generalizing z with
  | unit => rfl
  | leaf e =>
    have h := congrFun (congrArg DFunLike.coe (TimedPath.unit_normalized ((K.realizedPath2 e).eval z.1))) z.2
    exact h
  | @node a b c L L' R R' A B hA hB =>
    change (TimedPath.appendAny (atTime A z.1) (atTime B z.1)).eval
      (((clock L).trans (shiftedClock (n:=len L) (clock R))) z.2) =
      ((geomAction A).hcomp (geomAction B)) z
    rw [Path.trans_apply,Path.Homotopy.hcomp_apply]
    split_ifs with ht
    · let t := lowTime z.2 ht
      change (TimedPath.appendAny (atTime A z.1) (atTime B z.1)).eval (clock L t)=geomAction A (z.1,t)
      rw [TimedPath.appendAny_eval,if_pos (clock_range L t).2]
      exact hA (z.1,t)
    · let t := highTime z.2 ht
      rw [shifted_clock_eval]
      change (TimedPath.appendAny (atTime A z.1) (atTime B z.1)).eval ((len L:ℝ)+clock R t)=
        geomAction B (z.1,t)
      rw [←hB (z.1,t),TimedPath.appendAny_eval]
      have r := (clock_range R t).1
      by_cases ht' : ((len L:ℝ)+clock R t)≤len L
      · have z0 : clock R t=0 := by linarith
        rw [if_pos ht',z0,add_zero,TimedPath.eval_target _ le_rfl]
        exact (TimedPath.eval_source _ le_rfl).symm
      · rw [if_neg ht',add_sub_cancel_left]
        rfl

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
