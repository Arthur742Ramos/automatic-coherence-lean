module

public import Mathlib
public import AutomaticCoherence.FatSkeletalProjectedCellTrack

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace SSet.FatSkeletalProjectionTrack
universe u
open unitInterval
open private first_start second_start second_end joinPoint nextThinMapData from FatSkeletalProjectedLeftStep
variable {X : SSet.{u}} {n : Nat} (D : FatSkeletalProjectionTrack X n)

private noncomputable def firstThinData : ThinSkeletonGluing X n C(I,X.ThinStage (n+1)) where
  old := (((X.thinStageInclusion n).comp D.thin).comp ⟨Prod.swap,continuous_swap⟩).curry
  chart y := ((D.thinCellTrack y).comp ⟨Prod.swap,continuous_swap⟩).curry
  agree y z := by
    apply ContinuousMap.ext
    intro t
    exact D.thinCellTrack_boundary y t z

noncomputable def thinFirst : C(I×X.ThinStage (n+1),X.ThinStage (n+1)) :=
  D.firstThinData.descend.uncurry.comp ⟨Prod.swap,continuous_swap⟩

theorem thinFirst_old (t : I) (p : X.ThinStage n) :
    D.thinFirst (t,X.thinStageInclusion n p)=X.thinStageInclusion n (D.thin (t,p)) :=
  congrArg (fun F : C(I,X.ThinStage (n+1)) => F t)
    (D.firstThinData.descend_old p)

theorem thinFirst_chart (y : X.nonDegenerate (n+1)) (t : I)
    (p : (SimplexCategory.mk (n+1)).toTopObj) :
    D.thinFirst (t,X.thinStageCell y p)=D.thinCellTrack y (t,p) :=
  congrArg (fun F : C(I,X.ThinStage (n+1)) => F t)
    (D.firstThinData.descend_chart y p)

theorem fatFirst_projects (t : I) (p : X.FatStage (n+1)) :
    X.stageProjection (n+1) (D.projectedFatFirst.descend (t,p)) =
      D.thinFirst (t,X.stageProjection (n+1) p) := by
  rcases X.fatStage_point_cases n p with ⟨q,rfl⟩ | ⟨y,q,rfl⟩
  · rw [FatStageTimeGluing.descend_old,X.stageProjection_inclusion,D.thinFirst_old]
    change X.stageProjection (n+1) (X.fatStageInclusion n (D.left.track (t,q)))=_
    rw [X.stageProjection_inclusion,D.tracks]
  · rw [FatStageTimeGluing.descend_cell,X.stageProjection_cell,D.thinFirst_chart]
    exact D.cellCorrectionTrack_projection y t q

theorem fatSecond_projects (t : I) (p : X.FatStage (n+1)) :
    X.stageProjection (n+1) (D.projectedFatSecond.descend (t,p)) =
      D.thinFirst (1,X.stageProjection (n+1) p) := by
  rcases X.fatStage_point_cases n p with ⟨q,rfl⟩ | ⟨y,q,rfl⟩
  · rw [FatStageTimeGluing.descend_old,X.stageProjection_inclusion,D.thinFirst_old]
    change X.stageProjection (n+1) (X.fatStageInclusion n (D.left.retract (X.stageProjection n q)))=_
    rw [X.stageProjection_inclusion,D.thin_finish]
  · rw [FatStageTimeGluing.descend_cell,X.stageProjection_cell,D.thinFirst_chart]
    change X.stageProjection (n+1) (D.cellCorrectionTrack y (1,standardFatBlockTrack (n+1) (t,q)))=_
    rw [D.cellCorrectionTrack_projection,standardFatBlockTrack_stays]

private theorem thinFirst_start (p : X.ThinStage (n+1)) :
    D.thinFirst (0,p)=p := by
  obtain ⟨q,rfl⟩ := (X.nativeSkeleton (n+1)).toSSet.fatToOrdinary_surjective p
  change D.thinFirst (0,X.stageProjection (n+1) q)=X.stageProjection (n+1) q
  rw [←D.fatFirst_projects,first_start]

noncomputable def thinJoin : C(X.ThinStage (n+1),X.ThinStage (n+1)) :=
  D.thinFirst.comp ⟨fun q => (1,q),continuous_const.prodMk continuous_id⟩

private noncomputable def thinFirstHomotopy :
    (ContinuousMap.id (X.ThinStage (n+1))).Homotopy D.thinJoin :=
  ⟨D.thinFirst,D.thinFirst_start,fun _ => rfl⟩

noncomputable def next : FatSkeletalProjectionTrack X (n+1) where
  left := D.nextLeft
  thin := (D.thinFirstHomotopy.trans (ContinuousMap.Homotopy.refl D.thinJoin)).toContinuousMap
  tracks t q := by
    let E : (ContinuousMap.id (X.FatStage (n+1))).Homotopy (joinPoint D) :=
      ⟨D.projectedFatFirst.descend,first_start D,fun _ => rfl⟩
    let F : (joinPoint D).Homotopy (((nextThinMapData D).descend).comp (X.stageProjection (n+1))) :=
      ⟨D.projectedFatSecond.descend,second_start D,second_end D⟩
    change X.stageProjection (n+1) ((E.trans F) (t,q)) =
      (D.thinFirstHomotopy.trans (ContinuousMap.Homotopy.refl D.thinJoin))
        (t,X.stageProjection (n+1) q)
    rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact D.fatFirst_projects _ q
    · exact D.fatSecond_projects _ q

/-- Every actual finite-dimensional thin/fat skeletal comparison has
one single coherent pair of homotopies; projection commutes with
the entire left homotopy, not only its endpoints. -/
noncomputable def stages (X : SSet.{u}) : (n : Nat) → FatSkeletalProjectionTrack X n
  | 0 => base X
  | n+1 => (stages X n).next

end SSet.FatSkeletalProjectionTrack
