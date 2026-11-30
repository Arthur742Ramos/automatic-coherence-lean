module

public import Mathlib
public import AutomaticCoherence.SkeletonGeometricMaps
public import AutomaticCoherence.BoundaryNDRHomotopyExtension

@[expose] public section

open scoped unitInterval
namespace SSet
universe u

/-- A chosen left homotopy inverse to the actual fat→ordinary stage
comparison. The track runs from the fat identity to retract∘projection. -/
structure FatSkeletalLeftData (X : SSet.{u}) (n : Nat) where
  retract : C(X.ThinStage n,X.FatStage n)
  track : C(unitInterval × X.FatStage n,X.FatStage n)
  start : ∀ q, track (0,q)=q
  finish : ∀ q, track (1,q)=retract (X.stageProjection n q)

namespace FatSkeletalLeftData
variable {X : SSet.{u}} {n : Nat} (D : FatSkeletalLeftData X n)

abbrev preboundary (m : Nat) :=
  (standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m

private noncomputable def cellSide (y : X.nonDegenerate (n+1)) :
    C(unitInterval × (preboundary.{u} (n+1)),X.FatStage (n+1)) :=
  (X.fatStageInclusion n).comp (D.track.comp ⟨
    fun z => (z.1,X.fatStageAttaching y ((standardFatBoundaryHomeomorph (n+1)).symm z.2)),
    continuous_fst.prodMk ((X.fatStageAttaching y).continuous.comp
      ((standardFatBoundaryHomeomorph (n+1)).symm.continuous.comp continuous_snd))⟩)

private theorem cellSide_zero (y : X.nonDegenerate (n+1)) (q : preboundary.{u} (n+1)) :
    D.cellSide y (0,q)=X.fatStageCell y q.val := by
  change X.fatStageInclusion n (D.track (0,X.fatStageAttaching y
    ((standardFatBoundaryHomeomorph (n+1)).symm q))) = _
  rw [D.start,←X.fatStage_attach_comm,standardPreboundary_inverse_inclusion]

/-- Extend the old-stage correcting homotopy across the true fat cell
via its actual boundary cofibration. -/
noncomputable def cellCorrectionTrack (y : X.nonDegenerate (n+1)) :
    C(unitInterval × (StdBlockSimplex.{u} (n+1)).fatRealization,X.FatStage (n+1)) :=
  (standardFatBoundaryNDR (n+1)).extendHomotopy
    (X.fatStageCell y) (D.cellSide y) (D.cellSide_zero y)

theorem cellCorrectionTrack_zero (y : X.nonDegenerate (n+1)) (q : (StdBlockSimplex.{u} (n+1)).fatRealization) :
    D.cellCorrectionTrack y (0,q)=X.fatStageCell y q :=
  (standardFatBoundaryNDR (n+1)).extendHomotopy_bottom _ _ _ q

theorem cellCorrectionTrack_boundary (y : X.nonDegenerate (n+1)) (t : unitInterval)
    (q : (SSet.boundary.{u} (n+1)).toSSet.fatRealization) :
    D.cellCorrectionTrack y (t,fatStandardBoundaryInclusion (n+1) q) =
      X.fatStageInclusion n (D.track (t,X.fatStageAttaching y q)) := by
  let P := standardFatBoundaryHomeomorph.{u} (n+1) q
  have E : fatStandardBoundaryInclusion (n+1) q=P.val := rfl
  rw [E]
  have Q := (standardFatBoundaryNDR (n+1)).extendHomotopy_side (X.fatStageCell y)
    (D.cellSide y) (D.cellSide_zero y) t P
  change D.cellCorrectionTrack y (t,P.val) = D.cellSide y (t,P) at Q
  change D.cellCorrectionTrack y (t,P.val) =
      X.fatStageInclusion n (D.track (t,X.fatStageAttaching y q))
  rw [Q]
  change X.fatStageInclusion n (D.track (t,X.fatStageAttaching y
    ((standardFatBoundaryHomeomorph (n+1)).symm P))) = _
  rw [show (standardFatBoundaryHomeomorph (n+1)).symm P=q from
    (standardFatBoundaryHomeomorph (n+1)).symm_apply_apply q]

noncomputable def correctedCell (y : X.nonDegenerate (n+1)) :
    C((StdBlockSimplex.{u} (n+1)).fatRealization,X.FatStage (n+1)) :=
  (D.cellCorrectionTrack y).comp ⟨fun q => (1,q),continuous_const.prodMk continuous_id⟩

theorem correctedCell_boundary (y : X.nonDegenerate (n+1))
    (q : (SSet.boundary.{u} (n+1)).toSSet.fatRealization) :
    D.correctedCell y (fatStandardBoundaryInclusion (n+1) q) =
      X.fatStageInclusion n (D.retract (X.thinStageAttaching y
        ((SSet.boundary.{u} (n+1)).toSSet.fatToOrdinary q))) := by
  change D.cellCorrectionTrack y (1,fatStandardBoundaryInclusion (n+1) q)=_
  rw [D.cellCorrectionTrack_boundary,D.finish,X.stageProjection_attach]

/-- The corrected cell factors on the entire fat boundary through its
actual projection point. This is what allows block movement to glue
without a hidden choice of representatives. -/
theorem correctedCell_boundary_equal (y : X.nonDegenerate (n+1))
    (q : (SSet.boundary.{u} (n+1)).toSSet.fatRealization)
    (r : (StdBlockSimplex.{u} (n+1)).fatRealization)
    (eq : standardFatProjection (n+1) r =
      standardFatProjection (n+1) (fatStandardBoundaryInclusion (n+1) q)) :
    D.correctedCell y r = D.correctedCell y (fatStandardBoundaryInclusion (n+1) q) := by
  have mem : r ∈ preboundary.{u} (n+1) := by
    have Q : fatStandardBoundaryInclusion (n+1) q ∈ preboundary.{u} (n+1) :=
      (standardFatBoundaryHomeomorph (n+1) q).property
    change standardFatProjection (n+1) r ∈ simplexCoordinateBoundary (n+1)
    rw [eq]
    exact Q
  let r' := (standardFatBoundaryHomeomorph.{u} (n+1)).symm ⟨r,mem⟩
  have E : fatStandardBoundaryInclusion (n+1) r'=r := standardPreboundary_inverse_inclusion (n+1) ⟨r,mem⟩
  rw [←E,D.correctedCell_boundary,D.correctedCell_boundary]
  rw [←E,standardBoundary_projection,standardBoundary_projection] at eq
  have G := standardBoundary_projection_injective (n+1) eq
  rw [G]

end FatSkeletalLeftData
end SSet
