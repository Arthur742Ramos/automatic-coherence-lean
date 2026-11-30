module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalLeafClock

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval GeometricTrackClasses
open private lineTrack from EqualDurationUnitalClockTracks

noncomputable section
variable {K : KanComplex}

def uniformLeaf {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    (uniform T).Homotopy (uniform U) := by
  let w : C(I×I,ℝ) := ⟨fun z => (len T:ℝ)*(z.2:ℝ),
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)⟩
  let F : C(I×I,K.realization) := ⟨fun z => leafPhysical A z.1 (w z),
    (physical_continuous A).comp (continuous_fst.prodMk w.continuous)⟩
  refine {toHomotopy := ⟨F,?_,?_⟩,prop' := ?_}
  · intro t
    exact physical_source A _
  · intro t
    change leafPhysical A 1 ((len T:ℝ)*(t:ℝ))=(timed U).eval ((len U:ℝ)*(t:ℝ))
    rw [physical_target,congrArg (fun n : Nat => (n:ℝ)) (action_len A)]
  · intro s t ht
    rcases ht with ht|ht
    · subst t
      change (atTime A s).eval ((len T:ℝ)*(0:I))=(timed T).eval ((len T:ℝ)*(0:I))
      have h : (len T:ℝ)*(0:I)≤0 := by simp
      rw [TimedPath.eval_source _ h,TimedPath.eval_source _ h]
    · rw [Set.mem_singleton_iff] at ht
      subst t
      change (atTime A s).eval ((len T:ℝ)*(1:I))=(timed T).eval ((len T:ℝ)*(1:I))
      have h : (len T:ℝ)≤(len T:ℝ)*(1:I) := by simp
      rw [TimedPath.eval_target _ h,TimedPath.eval_target _ h]

private def stage {a b : K.Obj} {T U : Expr K a b} (A : Action T U) (z : I×I) :
    Path (K.realizedVertex a) (K.realizedVertex b) := by
  let C := lineTrack (affineClock (len T)) (clock T)
  let E : C(I,I×ℝ) := ⟨fun x => (z.2,C (z.1,x)),
    continuous_const.prodMk (C.continuous.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨⟨fun t => leafPhysical A z.2 (C (z.1,t)),(physical_continuous A).comp E.continuous⟩,?_,?_⟩
  · change (atTime A z.2).eval (C (z.1,0))=_
    rw [C.source,TimedPath.eval_source _ le_rfl]
  · change (atTime A z.2).eval (C (z.1,1))=_
    rw [C.target,TimedPath.eval_target _ le_rfl]

private theorem stage_continuous {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    Continuous (stage A) := by
  apply Path.continuous_uncurry_iff.mp
  let C := lineTrack (affineClock (len T)) (clock T)
  let G : (I×I)×I → I×ℝ := fun z => (z.1.2,C (z.1.1,z.2))
  have hg : Continuous G :=
    continuous_fst.snd.prodMk (C.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  exact (physical_continuous A).comp hg

private def changingSchedule {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    ContinuousMap.Homotopy (asPath (uniformLeaf A)).toContinuousMap (asPath (geomAction A)).toContinuousMap :=
  ⟨⟨stage A,stage_continuous A⟩,by
    intro s
    apply Path.ext
    funext t
    let C := lineTrack (affineClock (len T)) (clock T)
    change leafPhysical A s (C (0,t))=leafPhysical A s ((len T:ℝ)*(t:ℝ))
    rw [C.apply_zero]; rfl,
  by
    intro s
    apply Path.ext
    funext t
    let C := lineTrack (affineClock (len T)) (clock T)
    change leafPhysical A s (C (1,t))=geomAction A (s,t)
    rw [C.apply_one]
    exact physical_evaluates A (s,t)⟩


private def side0 : Path ((0:I),(0:I)) (0,1) :=
  ⟨⟨fun t => (0,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
private def side1 : Path ((0:I),(1:I)) (1,1) :=
  ⟨⟨fun t => (t,1),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
private def side2 : Path ((0:I),(0:I)) (1,0) :=
  ⟨⟨fun t => (t,0),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
private def side3 : Path ((1:I),(0:I)) (1,1) :=
  ⟨⟨fun t => (1,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩

private def clockSquare : (side0.trans side1).Homotopy (side2.trans side3) := by
  let A := side0.trans side1
  let B := side2.trans side3
  let part (j : (I×I) → I) (h : Continuous j) : C(I×I,I) :=
    GeometricTrack.linearInterval.comp
      ⟨fun (z : I×I) => (z.1,(j (A z.2),j (B z.2))),
        continuous_fst.prodMk (((h.comp A.continuous).comp continuous_snd).prodMk
          ((h.comp B.continuous).comp continuous_snd))⟩
  let C : C(I×I,I×I) := (part Prod.fst continuous_fst).prodMk (part Prod.snd continuous_snd)
  refine { toHomotopy := ⟨C, ?_, ?_⟩, prop' := ?_ }
  · intro t
    apply Prod.ext
    · exact GeometricTrack.linearInterval_zero _ _
    · exact GeometricTrack.linearInterval_zero _ _
  · intro t
    apply Prod.ext
    · exact GeometricTrack.linearInterval_one _ _
    · exact GeometricTrack.linearInterval_one _ _
  · intro s t ht
    have e : A t=B t := by
      rcases ht with h|h
      · rw [Set.mem_singleton_iff.mp h,A.source,B.source]
      · rw [Set.mem_singleton_iff.mp h,A.target,B.target]
    apply Prod.ext
    · change GeometricTrack.linearInterval (s,((A t).1,(B t).1))=(A t).1
      rw [←e,GeometricTrack.linearInterval_same]
    · change GeometricTrack.linearInterval (s,((A t).2,(B t).2))=(A t).2
      rw [←e,GeometricTrack.linearInterval_same]

/-- Genuine equal-time leafwise naturality of the analytic reference
track, including formal identity leaves and the empty geometry. -/
theorem analytic_leaf_naturality {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    classOf (uniformLeaf A) ≫ classOf (referenceTrack U) =
      classOf (referenceTrack T) ≫ classOf (geomAction A) := by
  let S : C(I×I, Path (K.realizedVertex a) (K.realizedVertex b)) := ⟨stage A,stage_continuous A⟩
  let H := changingSchedule A
  have h0 (s : I) : S (side0 s)=asPath (uniformLeaf A) s := H.apply_zero s
  have h3 (s : I) : S (side3 s)=asPath (geomAction A) s := H.apply_one s
  have h2 (s : I) : S (side2 s)=asPath (referenceTrack T) s := by
    apply Path.ext
    funext t
    exact physical_source A _
  have h1 (s : I) : S (side1 s)=asPath (referenceTrack U) s := by
    apply Path.ext
    funext t
    let C := lineTrack (affineClock (len T)) (clock T)
    let D := lineTrack (affineClock (len U)) (clock U)
    change leafPhysical A 1 (C (s,t))=(timed U).eval (D (s,t))
    rw [physical_target]
    congr 1
    change (1-(s:ℝ))*((len T:ℝ)*(t:ℝ))+(s:ℝ)*clock T t =
      (1-(s:ℝ))*((len U:ℝ)*(t:ℝ))+(s:ℝ)*clock U t
    rw [action_clock A,congrArg (fun n : Nat => (n:ℝ)) (action_len A)]
  rw [←classOf_trans,←classOf_trans]
  apply (classOf_eq_iff _ _).mpr
  apply (relative_iff_path_homotopic _ _).mpr
  rw [asPath_trans,asPath_trans]
  refine ⟨ContinuousMap.HomotopyRel.cast (clockSquare.map S) ?_ ?_⟩
  · apply ContinuousMap.ext
    exact GeometricTrack.path_trans_eval S side0 side1 _ _ h0 h1
  · apply ContinuousMap.ext
    exact GeometricTrack.path_trans_eval S side2 side3 _ _ h2 h3

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
