module

public import Mathlib
public import AutomaticCoherence.FatSkeletalProjectedLeftStep

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace SSet.FatSkeletalProjectionTrack
universe u
open SimplexCategory unitInterval
open private cellSide cellSide_zero from FatSkeletalProjectedCellCorrection

variable {X : SSet.{u}} {n : Nat} (D : FatSkeletalProjectionTrack X n)

def radialOver (m : Nat) : BoundaryNDR.Over (FatCompatibleNDR.fatPair.{u} m)
    (FatCompatibleNDR.thinPair m) (standardFatProjection m) :=
  ⟨FatCompatibleNDR.pairs_height m,FatCompatibleNDR.pairs_move m⟩

theorem standardBoundary_map {m : Nat} (x : preboundary.{u} m) :
    (SSet.boundary.{u} m).toSSet.fatToOrdinary
      ((standardFatBoundaryHomeomorph m).symm x) =
    (standardThinBoundaryHomeomorph.{u} m).symm ((radialOver m).mapBoundary x) := by
  apply (standardThinBoundaryHomeomorph.{u} m).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change standardThinProjection m (thinStandardBoundaryInclusion m
      ((SSet.boundary.{u} m).toSSet.fatToOrdinary ((standardFatBoundaryHomeomorph m).symm x))) =
    standardFatProjection m x.val
  rw [←standardBoundary_projection,standardPreboundary_inverse_inclusion]

noncomputable def thinCellSide (y : X.nonDegenerate (n+1)) :
    C(I×simplexCoordinateBoundary (n+1),X.ThinStage (n+1)) :=
  (X.thinStageInclusion n).comp (D.thin.comp ⟨fun z =>
    (z.1,X.thinStageAttaching y ((standardThinBoundaryHomeomorph (n+1)).symm z.2)),
    continuous_fst.prodMk ((X.thinStageAttaching y).continuous.comp
      ((standardThinBoundaryHomeomorph (n+1)).symm.continuous.comp continuous_snd))⟩)

theorem cellSide_project (y : X.nonDegenerate (n+1)) (t : I) (x : preboundary.{u} (n+1)) :
    X.stageProjection (n+1) (cellSide D y (t,x)) =
      D.thinCellSide y (t,(radialOver (n+1)).mapBoundary x) := by
  change X.stageProjection (n+1) (X.fatStageInclusion n (D.left.track
      (t,X.fatStageAttaching y ((standardFatBoundaryHomeomorph (n+1)).symm x)))) = _
  rw [X.stageProjection_inclusion,D.tracks,X.stageProjection_attach,standardBoundary_map]
  rfl

private theorem thinCellSide_zero (y : X.nonDegenerate (n+1)) (x : simplexCoordinateBoundary (n+1)) :
    D.thinCellSide y (0,x)=X.thinStageCell y x.val := by
  have hb : standardFatSection.{u} (n+1) x.val ∈ preboundary.{u} (n+1) := by
    change standardFatProjection.{u} (n+1) (standardFatSection.{u} (n+1) x.val) ∈ simplexCoordinateBoundary (n+1)
    rw [standardFatProjection_section]
    exact x.property
  let q : preboundary.{u} (n+1) := ⟨standardFatSection _ x.val,hb⟩
  have eq : (radialOver (n+1)).mapBoundary q=x := by
    apply Subtype.ext
    exact standardFatProjection_section _ _
  rw [←eq,←D.cellSide_project y 0 q,cellSide_zero,X.stageProjection_cell]
  change X.thinStageCell y (standardFatProjection (n+1) q.val) =
    X.thinStageCell y (standardFatProjection (n+1) q.val)
  rfl

noncomputable def thinCellTrack (y : X.nonDegenerate (n+1)) :
    C(I×(SimplexCategory.mk (n+1)).toTopObj,X.ThinStage (n+1)) :=
  (FatCompatibleNDR.thinPair (n+1)).extendHomotopy (X.thinStageCell y)
    (D.thinCellSide y) (D.thinCellSide_zero y)

theorem cellCorrectionTrack_projection (y : X.nonDegenerate (n+1)) (t : I)
    (q : (StdBlockSimplex.{u} (n+1)).fatRealization) :
    X.stageProjection (n+1) (D.cellCorrectionTrack y (t,q)) =
      D.thinCellTrack y (t,standardFatProjection (n+1) q) :=
  (radialOver (n+1)).extendHomotopy_natural (X.stageProjection (n+1))
    (X.fatStageCell y) (X.thinStageCell y) (cellSide D y) (D.thinCellSide y)
    (cellSide_zero D y) (D.thinCellSide_zero y)
    (X.stageProjection_cell y) (D.cellSide_project y) t q

theorem thinCellTrack_boundary (y : X.nonDegenerate (n+1)) (t : I)
    (x : SSet.nnToTop.obj (SSet.boundary.{u} (n+1)).toSSet) :
    D.thinCellTrack y (t,standardThinProjection (n+1) (thinStandardBoundaryInclusion (n+1) x)) =
      X.thinStageInclusion n (D.thin (t,X.thinStageAttaching y x)) := by
  let q := standardThinBoundaryHomeomorph.{u} (n+1) x
  change D.thinCellTrack y (t,q.val)=_
  unfold thinCellTrack
  rw [BoundaryNDR.extendHomotopy_side]
  change X.thinStageInclusion n (D.thin (t,X.thinStageAttaching y
    ((standardThinBoundaryHomeomorph (n+1)).symm q)))=_
  rw [Homeomorph.symm_apply_apply]

end SSet.FatSkeletalProjectionTrack
