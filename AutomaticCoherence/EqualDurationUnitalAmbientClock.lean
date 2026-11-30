module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalClockTracks

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval GeometricTrack GeometricTrackClasses
open private shift shiftedClock shifted_clock_eval timed_left timed_right evaluate lineTrack
  from EqualDurationUnitalClockTracks

noncomputable section
variable {K : KanComplex}

/-- The actual geometric representatives of structural paths, with
literal Mathlib associator and both unitors. -/
def ambient : ∀ {a b : K.Obj} {T U : Expr K a b}, Route T U → (path T).Homotopy (path U)
  | _,_,T,_,.id _ => Path.Homotopy.refl (path T)
  | _,_,_,_,.trans R S => (ambient R).trans (ambient S)
  | _,_,_,_,.symm R => (ambient R).symm
  | _,_,_,_,.assoc L M N => Path.Homotopy.transAssoc (path L) (path M) (path N)
  | _,_,_,_,.left H R => (ambient H).hcomp (Path.Homotopy.refl (path R))
  | _,_,_,_,.right L H => (Path.Homotopy.refl (path L)).hcomp (ambient H)
  | _,_,_,_,.unitL T => Path.Homotopy.reflTrans (path T)
  | _,_,_,_,.unitR T => Path.Homotopy.transRefl (path T)

private def castClock {n m : Nat} (h : n=m) (p : Path (0:ℝ) (m:ℝ)) :
    Path (0:ℝ) (n:ℝ) :=
  p.cast rfl (congrArg (fun n : Nat => (n:ℝ)) h)

private theorem cast_clock_eval {n m : Nat} (h : n=m) (p : Path (0:ℝ) (m:ℝ)) (t : I) :
    castClock h p t=p t := rfl

structure ClockLift {a b : K.Obj} {T U : Expr K a b} (R : Route T U) where
  H : (clock T).Homotopy (castClock (route_len R) (clock U))
  bounded : ∀ z, H z ∈ Set.Icc (0:ℝ) (len T:ℝ)
  projected : ∀ z, (timed T).eval (H z)=ambient R z


private theorem within_right_unit {a b : ℝ} {u v : ℝ} (p : Path a b)
    (hp : ∀ t, p t∈Set.Icc u v) (z : I×I) :
    Path.Homotopy.transRefl p z∈Set.Icc u v := by
  unfold Path.Homotopy.transRefl Path.Homotopy.reparam
  exact hp _

private theorem within_left_unit {a b : ℝ} {u v : ℝ} (p : Path a b)
    (hp : ∀ t, p t∈Set.Icc u v) (z : I×I) :
    Path.Homotopy.reflTrans p z∈Set.Icc u v := by
  unfold Path.Homotopy.reflTrans
  exact within_right_unit p.symm (fun t => hp (symm t)) _

private theorem within_assoc {a b c d : ℝ} {u v : ℝ}
    (p : Path a b) (q : Path b c) (r : Path c d)
    (hp : ∀ t, p t∈Set.Icc u v) (hq : ∀ t, q t∈Set.Icc u v)
    (hr : ∀ t, r t∈Set.Icc u v) (z : I×I) :
    Path.Homotopy.transAssoc p q r z∈Set.Icc u v := by
  unfold Path.Homotopy.transAssoc Path.Homotopy.reparam
  change (p.trans (q.trans r)) _∈Set.Icc u v
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · rw [Path.trans_apply]
    split_ifs
    · exact hq _
    · exact hr _

private def castEnd {x y z : ℝ} {p q : Path x y}
    (h : y=z) (H : p.Homotopy q) : (p.cast rfl h.symm).Homotopy (q.cast rfl h.symm) := by
  subst z
  exact H

private theorem castEnd_eval {x y z : ℝ} {p q : Path x y}
    (h : y=z) (H : p.Homotopy q) (t : I×I) : castEnd h H t=H t := by
  subst z
  rfl

private def lift_unit_L {a b : K.Obj} (T : Expr K a b) : ClockLift (Route.unitL T) := by
  let g := clock T
  let H := Path.Homotopy.reflTrans g
  let h : (len T:ℝ)=(len (.node .unit T):ℝ) := by simp [len]
  have e0 : ((Path.refl 0).trans g).cast rfl h.symm=clock (.node .unit T) := by
    apply Path.ext
    funext t
    change ((Path.refl 0).trans g) t=clock (.node .unit T) t
    rw [clock,Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · rw [shifted_clock_eval]
      simp [len,g]
  have e1 : g.cast rfl h.symm=castClock (route_len (Route.unitL T)) (clock T) := Path.ext rfl
  refine ⟨(castEnd h H).cast e0 e1,?_,?_⟩
  · intro z
    change castEnd h H z ∈ Set.Icc (0:ℝ) (len (.node .unit T):ℝ)
    rw [castEnd_eval]
    simpa only [len,Nat.zero_add] using within_left_unit g (clock_range T) z
  · intro z
    change evaluate (.node .unit T) (castEnd h H z) = _
    rw [castEnd_eval]
    exact (route_timed (Route.unitL T) _).trans
      (left_unitor_eval (evaluate T) g (path T) (timed_clock_eval T) z)

private def lift_unit_R {a b : K.Obj} (T : Expr K a b) : ClockLift (Route.unitR T) := by
  let g := clock T
  let H := Path.Homotopy.transRefl g
  let h : (len T:ℝ)=(len (.node T .unit):ℝ) := by simp [len]
  have e0 : ((g.trans (Path.refl (len T : ℝ))).cast rfl h.symm)=clock (.node T .unit) := by
    apply Path.ext
    funext t
    change (g.trans (Path.refl (len T : ℝ))) t=clock (.node T .unit) t
    rw [clock,Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · rw [shifted_clock_eval]
      change (len T:ℝ)=(len T:ℝ)+0
      rw [add_zero]
  have e1 : g.cast rfl h.symm=castClock (route_len (Route.unitR T)) (clock T) := Path.ext rfl
  refine ⟨(castEnd h H).cast e0 e1,?_,?_⟩
  · intro z
    change castEnd h H z∈Set.Icc (0:ℝ) (len (.node T .unit):ℝ)
    rw [castEnd_eval]
    simpa only [len,Nat.add_zero] using within_right_unit g (clock_range T) z
  · intro z
    change evaluate (.node T .unit) (castEnd h H z)=_
    rw [castEnd_eval]
    exact (route_timed (Route.unitR T) _).trans
      (right_unitor_eval (evaluate T) g (path T) (timed_clock_eval T) z)

private def lift_assoc {a b c d : K.Obj} (L : Expr K a b) (M : Expr K b c) (N : Expr K c d) :
    ClockLift (Route.assoc L M N) := by
  let T := Expr.node (.node L M) N
  let U := Expr.node L (.node M N)
  let p := clock L
  let q := shiftedClock (n:=len L) (clock M)
  let r := shiftedClock (n:=len (.node L M)) (clock N)
  let E := evaluate T
  have e0 : (p.trans q).trans r=clock T := rfl
  have e1 : p.trans (q.trans r)=castClock (route_len (Route.assoc L M N)) (clock U) := by
    apply Path.ext
    funext t
    change (p.trans (q.trans r)) t = (clock U) t
    rw [clock,Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · rw [shifted_clock_eval,clock,Path.trans_apply,Path.trans_apply]
      split_ifs
      · rw [shifted_clock_eval]
      · rw [shifted_clock_eval,shifted_clock_eval]
        simp [len,Nat.cast_add,add_assoc]
  refine ⟨(Path.Homotopy.transAssoc p q r).cast e0 e1,?_,?_⟩
  · intro z
    change Path.Homotopy.transAssoc p q r z∈Set.Icc (0:ℝ) (len T:ℝ)
    apply within_assoc
    · intro t
      have e := clock_range L t
      simp only [T,len,Nat.cast_add]
      exact ⟨e.1,by linarith [e.2,Nat.cast_nonneg (α:=ℝ) (len M),Nat.cast_nonneg (α:=ℝ) (len N)]⟩
    · intro t
      have e := clock_range M t
      simp only [q,shifted_clock_eval,T,len,Nat.cast_add]
      exact ⟨by linarith [e.1,Nat.cast_nonneg (α:=ℝ) (len L)],
        by linarith [e.2,Nat.cast_nonneg (α:=ℝ) (len N)]⟩
    · intro t
      have e := clock_range N t
      simp only [r,shifted_clock_eval,T,len,Nat.cast_add]
      exact ⟨by linarith [e.1,Nat.cast_nonneg (α:=ℝ) (len L),Nat.cast_nonneg (α:=ℝ) (len M)],
        by linarith [e.2]⟩
  · intro z
    change E (Path.Homotopy.transAssoc p q r z)=Path.Homotopy.transAssoc (path L) (path M) (path N) z
    apply associator_eval E
    · intro t
      change (timed (.node (.node L M) N)).eval (clock L t)=_
      rw [timed_left _ _ _ (by simp only [len,Nat.cast_add]; linarith [(clock_range L t).2,Nat.cast_nonneg (α:=ℝ) (len M)]),
        timed_left L M _ (clock_range L t).2,timed_clock_eval]
    · intro t
      change (timed (.node (.node L M) N)).eval (q t)=_
      dsimp only [q]
      rw [shifted_clock_eval,timed_left _ _ _ (by simp only [len,Nat.cast_add]; linarith [(clock_range M t).2]),
        timed_right L M _ (clock_range M t).1,timed_clock_eval]
    · intro t
      change (timed (.node (.node L M) N)).eval (r t)=_
      dsimp only [r]
      rw [shifted_clock_eval,timed_right (.node L M) N _ (clock_range N t).1,timed_clock_eval]

private def shiftH {n m : Nat} {p q : Path (0:ℝ) (m:ℝ)} (H : p.Homotopy q) :
    (shiftedClock (n:=n) p).Homotopy (shiftedClock (n:=n) q) :=
  ContinuousMap.HomotopyRel.cast (H.map (shift n)) rfl rfl

private theorem shiftH_eval {n m : Nat} {p q : Path (0:ℝ) (m:ℝ)}
    (H : p.Homotopy q) (z : I×I) : shiftH (n:=n) H z=(n:ℝ)+H z := rfl

private def lowTime (t : I) (h : (t:ℝ)≤1/2) : I :=
  ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1]⟩

private def highTime (t : I) (h : ¬ (t:ℝ)≤1/2) : I :=
  ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩

private def lift_left {a b c : K.Obj} {L L' : Expr K a b}
    (R : Route L L') (N : Expr K b c) (lift : ClockLift R) : ClockLift (Route.left R N) := by
  let g := shiftedClock (n:=len L) (clock N)
  let H := lift.H.hcomp (Path.Homotopy.refl g)
  have e : (castClock (route_len R) (clock L')).trans g =
      castClock (route_len (Route.left R N)) (clock (.node L' N)) := by
    apply Path.ext
    funext t
    change ((castClock (route_len R) (clock L')).trans g) t =
      ((clock L').trans (shiftedClock (n:=len L') (clock N))) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · dsimp only [g]
      rw [shifted_clock_eval,shifted_clock_eval]
      rw [congrArg (fun n : Nat => (n:ℝ)) (route_len R)]
  refine ⟨H.cast rfl e,?_,?_⟩
  · intro z
    change H z∈Set.Icc (0:ℝ) (len (.node L N):ℝ)
    unfold H
    rw [Path.Homotopy.hcomp_apply]
    split_ifs with ht
    · change lift.H (z.1,lowTime z.2 ht)∈Set.Icc (0:ℝ) (len (.node L N):ℝ)
      have h := lift.bounded (z.1,lowTime z.2 ht)
      exact ⟨h.1,by simp only [len,Nat.cast_add]; linarith [h.2,Nat.cast_nonneg (α:=ℝ) (len N)]⟩
    · change g (highTime z.2 ht)∈Set.Icc (0:ℝ) (len (.node L N):ℝ)
      dsimp only [g]
      rw [shifted_clock_eval]
      exact ⟨add_nonneg (Nat.cast_nonneg _) (clock_range N (highTime z.2 ht)).1,
        by simpa only [len,Nat.cast_add] using add_le_add_right (clock_range N (highTime z.2 ht)).2 (len L:ℝ)⟩
  · intro z
    change evaluate (.node L N) (H z)=((ambient R).hcomp (Path.Homotopy.refl (path N))) z
    apply hcomp_eval (evaluate (.node L N)) lift.H (Path.Homotopy.refl g)
    · intro v
      change (timed (.node L N)).eval (lift.H v)=ambient R v
      rw [timed_left L N _ (lift.bounded v).2,lift.projected]
    · intro v
      change (timed (.node L N)).eval ((len L:ℝ)+clock N v.2)=path N v.2
      rw [timed_right L N _ (clock_range N v.2).1,timed_clock_eval]

private def lift_right {a b c : K.Obj} (L : Expr K a b) {N N' : Expr K b c}
    (R : Route N N') (lift : ClockLift R) : ClockLift (Route.right L R) := by
  let p := clock L
  let Q := shiftH (n:=len L) lift.H
  let H := (Path.Homotopy.refl p).hcomp Q
  have e : p.trans (shiftedClock (n:=len L) (castClock (route_len R) (clock N'))) =
      castClock (route_len (Route.right L R)) (clock (.node L N')) := by
    apply Path.ext
    funext t
    change (p.trans (shiftedClock (n:=len L) (castClock (route_len R) (clock N')))) t =
      ((clock L).trans (shiftedClock (n:=len L) (clock N'))) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs <;> rfl
  refine ⟨H.cast rfl e,?_,?_⟩
  · intro z
    change H z∈Set.Icc (0:ℝ) (len (.node L N):ℝ)
    unfold H
    rw [Path.Homotopy.hcomp_apply]
    split_ifs with ht
    · change p (lowTime z.2 ht)∈Set.Icc (0:ℝ) (len (.node L N):ℝ)
      have h := clock_range L (lowTime z.2 ht)
      exact ⟨h.1,by simp only [len,Nat.cast_add]; linarith [h.2,Nat.cast_nonneg (α:=ℝ) (len N)]⟩
    · change Q (z.1,highTime z.2 ht)∈Set.Icc (0:ℝ) (len (.node L N):ℝ)
      dsimp only [Q]
      rw [shiftH_eval]
      have h := lift.bounded (z.1,highTime z.2 ht)
      exact ⟨add_nonneg (Nat.cast_nonneg _) h.1,
        by simpa only [len,Nat.cast_add] using add_le_add_right h.2 (len L:ℝ)⟩
  · intro z
    change evaluate (.node L N) (H z)=((Path.Homotopy.refl (path L)).hcomp (ambient R)) z
    apply hcomp_eval (evaluate (.node L N)) (Path.Homotopy.refl p) Q
    · intro v
      change (timed (.node L N)).eval (clock L v.2)=path L v.2
      rw [timed_left L N _ (clock_range L v.2).2,timed_clock_eval]
    · intro v
      change (timed (.node L N)).eval ((len L:ℝ)+lift.H v)=ambient R v
      rw [timed_right L N _ (lift.bounded v).1,lift.projected]

private def lift_id {a b : K.Obj} (T : Expr K a b) : ClockLift (Route.id T) :=
  ⟨(Path.Homotopy.refl (clock T)).cast rfl (Path.ext rfl),
    fun z => clock_range T z.2, fun z => timed_clock_eval T z.2⟩

private def lift_symm {a b : K.Obj} {T U : Expr K a b}
    (R : Route T U) (lhs : ClockLift R) : ClockLift (Route.symm R) := by
  let e : (len T:ℝ)=(len U:ℝ) := congrArg (fun n : Nat => (n:ℝ)) (route_len R)
  refine ⟨(castEnd e lhs.H.symm).cast (Path.ext rfl) (Path.ext rfl),?_,?_⟩
  · intro z
    change castEnd e lhs.H.symm z∈Set.Icc (0:ℝ) (len U:ℝ)
    rw [castEnd_eval,←congrArg (fun n : Nat => (n:ℝ)) (route_len R)]
    exact lhs.bounded (symm z.1,z.2)
  · intro z
    change evaluate U (castEnd e lhs.H.symm z)=ambient R (symm z.1,z.2)
    rw [castEnd_eval]
    exact (route_timed R _).symm.trans (lhs.projected (symm z.1,z.2))

private def lift_trans {a b : K.Obj} {T U V : Expr K a b}
    (R : Route T U) (S : Route U V) (lhs : ClockLift R) (rhs : ClockLift S) :
    ClockLift (Route.trans R S) := by
  let e : (len U:ℝ)=(len T:ℝ) := congrArg (fun n : Nat => (n:ℝ)) (route_len R).symm
  let J := (castEnd e rhs.H).cast
    (show (clock U).cast rfl e.symm=castClock (route_len R) (clock U) from Path.ext rfl)
    (show (castClock (route_len S) (clock V)).cast rfl e.symm=
      castClock (route_len (Route.trans R S)) (clock V) from Path.ext rfl)
  let H := lhs.H.trans J
  have hJ (z : I×I) : J z=rhs.H z := castEnd_eval e rhs.H z
  refine ⟨H,?_,?_⟩
  · intro z
    change (lhs.H.trans J) z∈Set.Icc (0:ℝ) (len T:ℝ)
    rw [Path.Homotopy.trans_apply]
    split_ifs with ht
    · exact lhs.bounded (lowTime z.1 ht,z.2)
    · change J (highTime z.1 ht,z.2)∈Set.Icc (0:ℝ) (len T:ℝ)
      rw [hJ,congrArg (fun n : Nat => (n:ℝ)) (route_len R)]
      exact rhs.bounded (highTime z.1 ht,z.2)
  · intro z
    change evaluate T (H z) = ((ambient R).trans (ambient S)) z
    apply trans_eval (evaluate T) lhs.H J
    · exact lhs.projected
    · intro v
      rw [hJ]
      exact (route_timed R _).trans (rhs.projected v)

/-- All actual finite structural ambient tracks factor through the
strictly common real clock, preserving their chosen original samples. -/
def liftClock {a b : K.Obj} {T U : Expr K a b} (R : Route T U) : ClockLift R := by
  induction R with
  | id T => exact lift_id T
  | assoc L M N => exact lift_assoc L M N
  | left R N ih => exact lift_left R N ih
  | right L R ih => exact lift_right L R ih
  | symm R ih => exact lift_symm R ih
  | trans R S ihj ihk => exact lift_trans R S ihj ihk
  | unitL T => exact lift_unit_L T
  | unitR T => exact lift_unit_R T

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
