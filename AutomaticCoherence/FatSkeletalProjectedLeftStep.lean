module

public import Mathlib
public import AutomaticCoherence.FatSkeletalProjectedCellCorrection

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped unitInterval
namespace SSet
universe u
open CategoryTheory

namespace FatSkeletalProjectionTrack
variable {X : SSet.{u}} {n : Nat} (D : FatSkeletalProjectionTrack X n)

private noncomputable def nextThinMapData : ThinSkeletonGluing X n (X.FatStage (n+1)) where
  old := (X.fatStageInclusion n).comp D.left.retract
  chart y := (D.correctedCell y).comp (standardFatSection (n+1))
  agree y z := by
    obtain ⟨q,hq⟩ := (SSet.boundary.{u} (n+1)).toSSet.fatToOrdinary_surjective z
    have P : standardFatProjection (n+1)
      (standardFatSection (n+1) (standardThinProjection (n+1) (thinStandardBoundaryInclusion (n+1) z))) =
      standardFatProjection (n+1) (fatStandardBoundaryInclusion (n+1) q) := by
      rw [standardFatProjection_section,standardBoundary_projection,hq]
    change D.correctedCell y (standardFatSection (n+1)
        (standardThinProjection (n+1) (thinStandardBoundaryInclusion (n+1) z))) =
      X.fatStageInclusion n (D.left.retract (X.thinStageAttaching y z))
    rw [D.correctedCell_boundary_equal y q _ P,D.correctedCell_boundary,hq]

noncomputable def projectedFatFirst : FatStageTimeGluing X n (X.FatStage (n+1)) where
  old := (X.fatStageInclusion n).comp D.left.track
  chart := D.cellCorrectionTrack
  agree := D.cellCorrectionTrack_boundary

noncomputable def projectedFatSecond : FatStageTimeGluing X n (X.FatStage (n+1)) where
  old := (((X.fatStageInclusion n).comp D.left.retract).comp (X.stageProjection n)).comp
    ⟨Prod.snd,continuous_snd⟩
  chart y := (D.correctedCell y).comp (standardFatBlockTrack (n+1))
  agree y t q := by
    change D.correctedCell y (standardFatBlockTrack (n+1) (t,fatStandardBoundaryInclusion (n+1) q)) =
      X.fatStageInclusion n (D.left.retract (X.stageProjection n (X.fatStageAttaching y q)))
    have E := standardFatBlockTrack_stays (n+1) t (fatStandardBoundaryInclusion (n+1) q)
    rw [D.correctedCell_boundary_equal y q _ E,D.correctedCell_boundary,X.stageProjection_attach]

private noncomputable def joinPoint : C(X.FatStage (n+1),X.FatStage (n+1)) :=
  D.projectedFatFirst.descend.comp ⟨fun q => (1,q),continuous_const.prodMk continuous_id⟩

private theorem first_start (q : X.FatStage (n+1)) :
    D.projectedFatFirst.descend (0,q)=q := by
  rcases X.fatStage_point_cases n q with ⟨v,rfl⟩|⟨y,p,rfl⟩
  · rw [FatStageTimeGluing.descend_old]
    exact congrArg (X.fatStageInclusion n) (D.left.start v)
  · rw [FatStageTimeGluing.descend_cell]
    exact D.cellCorrectionTrack_zero y p

private theorem second_start (q : X.FatStage (n+1)) :
    D.projectedFatSecond.descend (0,q)=D.joinPoint q := by
  change D.projectedFatSecond.descend (0,q)=D.projectedFatFirst.descend (1,q)
  rcases X.fatStage_point_cases n q with ⟨v,rfl⟩|⟨y,p,rfl⟩
  · rw [FatStageTimeGluing.descend_old,FatStageTimeGluing.descend_old]
    change X.fatStageInclusion n (D.left.retract (X.stageProjection n v))=
      X.fatStageInclusion n (D.left.track (1,v))
    rw [D.left.finish]
  · rw [FatStageTimeGluing.descend_cell,FatStageTimeGluing.descend_cell]
    change D.correctedCell y (standardFatBlockTrack (n+1) (0,p)) =
      D.cellCorrectionTrack y (1,p)
    rw [standardFatBlockTrack_zero]
    rfl

private theorem second_end (q : X.FatStage (n+1)) :
    D.projectedFatSecond.descend (1,q)=D.nextThinMapData.descend (X.stageProjection (n+1) q) := by
  rcases X.fatStage_point_cases n q with ⟨v,rfl⟩|⟨y,p,rfl⟩
  · rw [FatStageTimeGluing.descend_old,X.stageProjection_inclusion]
    change X.fatStageInclusion n (D.left.retract (X.stageProjection n v)) =
      D.nextThinMapData.descend (SSet.nnToTop.map (X.nativeSkeletonStep n) (X.stageProjection n v))
    rw [ThinSkeletonGluing.descend_old]
    rfl
  · rw [FatStageTimeGluing.descend_cell,X.stageProjection_cell]
    change D.correctedCell y (standardFatBlockTrack (n+1) (1,p)) =
      D.nextThinMapData.descend (SSet.nnToTop.map (X.nativeSkeletonTopChart y)
        (standardThinSection (n+1) (standardFatProjection (n+1) p)))
    rw [standardFatBlockTrack_one,ThinSkeletonGluing.descend_chart]
    rfl

/-- The actual skeletal induction step for a left homotopy inverse.
A first track extends the old correction over each closed fat cell;
a second plainly descends because the corrected boundary map factors
through the fixed thin patch. No global fibration is assumed. -/
noncomputable def nextLeft : FatSkeletalLeftData X (n+1) := by
  let r := D.nextThinMapData.descend
  let E : (ContinuousMap.id (X.FatStage (n+1))).Homotopy D.joinPoint :=
    ⟨D.projectedFatFirst.descend,D.first_start,fun _ => rfl⟩
  let F : (D.joinPoint).Homotopy (r.comp (X.stageProjection (n+1))) :=
    ⟨D.projectedFatSecond.descend,D.second_start,D.second_end⟩
  let H := E.trans F
  exact ⟨r,H.toContinuousMap,H.apply_zero,H.apply_one⟩

end FatSkeletalProjectionTrack
end SSet
