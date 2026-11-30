module

public import Mathlib
public import AutomaticCoherence.EqualDurationTreePaths

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrack GeometricTrackClasses unitInterval
open private half firstHalf secondHalf firstHalf_eval secondHalf_eval from GeometricAmbientUnitLaws

noncomputable section
variable {K : KanComplex}

def TimedPath.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : Nat} {a b : X} (p : TimedPath n a b) (f : C(X,Y)) : TimedPath n (f a) (f b) where
  run := f.comp p.run
  source := congrArg f p.source
  target := congrArg f p.target

theorem TimedPath.map_eval {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : Nat} {a b : X} (p : TimedPath n a b) (f : C(X,Y)) (t : ℝ) :
    (p.map f).eval t=f (p.eval t) := rfl

private def idPath : Path (0:I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩

private def low (n : Nat) (p : TimedPath n (0:I) 1) : TimedPath n (0:I) half :=
  ⟨(p.map firstHalf.toContinuousMap).run,(congrArg firstHalf p.source).trans firstHalf.source,
    (congrArg firstHalf p.target).trans firstHalf.target⟩

private def high (n : Nat) (p : TimedPath n (0:I) 1) : TimedPath n half (1:I) :=
  ⟨(p.map secondHalf.toContinuousMap).run,(congrArg secondHalf p.source).trans secondHalf.source,
    (congrArg secondHalf p.target).trans secondHalf.target⟩

theorem low_eval {n : Nat} (p : TimedPath n (0:I) 1) (t : ℝ) :
    (low n p).eval t=firstHalf (p.eval t) := rfl

theorem high_eval {n : Nat} (p : TimedPath n (0:I) 1) (t : ℝ) :
    (high n p).eval t=secondHalf (p.eval t) := rfl

/-- Exact map from uniform physical time to the original tree's
dyadic timing. No choice of topological path space or fillers enters. -/
def warpClock : ∀ {a b : K.Obj} (T : Tree K a b), TimedPath (duration T) (0:I) 1
  | _,_,.leaf _ => TimedPath.unit idPath
  | _,_,.node l r => TimedPath.append (low (duration l) (warpClock l))
      (high (duration r) (warpClock r)) (duration_pos r)

theorem warpClock_eval_node {a b c : K.Obj} (l : Tree K a b) (r : Tree K b c) (t : ℝ) :
    (warpClock (.node l r)).eval t =
      if t≤(duration l:ℝ) then firstHalf ((warpClock l).eval t)
      else secondHalf ((warpClock r).eval (t-duration l)) := by
  rw [warpClock,TimedPath.append_eval]
  rfl

theorem warp_evaluates {a b : K.Obj} (T : Tree K a b) (t : ℝ) :
    geom T ((warpClock T).eval t)=(timedTree T).eval t := by
  induction T generalizing t with
  | leaf p => rfl
  | node l r ihl ihr =>
    rw [warpClock_eval_node,timedTree,TimedPath.append_eval]
    change ((geom l).trans (geom r)) _ = _
    split_ifs with ht
    · rw [firstHalf_eval,ihl]
    · rw [secondHalf_eval,ihr]

/-- Continuous schedule from actual equal-duration reference traversal
into the dyadic timing of Mathlib binary path concatenation. -/
def warp {a b : K.Obj} (T : Tree K a b) : Path (0:I) 1 :=
  (warpClock T).normalized

theorem warp_reference {a b : K.Obj} (T : Tree K a b) (t : I) :
    geom T (warp T t)=referencePath T t :=
  warp_evaluates T ((duration T:ℝ)*(t:ℝ))

theorem warp_reparam {a b : K.Obj} (T : Tree K a b) :
    (geom T).reparam (warp T) (warp T).continuous (warp T).source (warp T).target = referencePath T :=
  Path.ext (funext (warp_reference T))

/-- The actual manuscript reference reparameterization track, from
the common equal-duration reference path to the original traversal. -/
def referenceTrack {a b : K.Obj} (T : Tree K a b) : (referencePath T).Homotopy (geom T) :=
  Path.Homotopy.cast
    (Path.Homotopy.reparam (geom T) (warp T) (warp T).continuous (warp T).source (warp T).target).symm
    (warp_reparam T) rfl

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
