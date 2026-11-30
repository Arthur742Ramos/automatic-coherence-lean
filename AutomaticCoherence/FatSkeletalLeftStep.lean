module

public import Mathlib
public import AutomaticCoherence.FatSkeletalLocalCorrection

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped unitInterval
namespace SSet
universe u
open CategoryTheory

/-- Joint time gluing on a genuine fat skeletal attachment. Adjunction
to compact-open paths avoids any implicit assumption that products
preserve arbitrary quotient maps. -/
structure FatStageTimeGluing (X : SSet.{u}) (n : Nat) (T : Type*) [TopologicalSpace T] where
  old : C(unitInterval × X.FatStage n,T)
  chart : X.nonDegenerate (n+1) → C(unitInterval × (StdBlockSimplex (n+1)).fatRealization,T)
  agree : ∀ (y : X.nonDegenerate (n+1)) (t : unitInterval)
    (q : (SSet.boundary.{u} (n+1)).toSSet.fatRealization),
    chart y (t,fatStandardBoundaryInclusion (n+1) q) = old (t,X.fatStageAttaching y q)

namespace FatStageTimeGluing
variable {X : SSet.{u}} {n : Nat} {T : Type*} [TopologicalSpace T] (D : FatStageTimeGluing X n T)

private noncomputable def curryData : FatSkeletonGluing X n C(unitInterval,T) where
  old := (D.old.comp ⟨Prod.swap,continuous_swap⟩).curry
  chart y := ((D.chart y).comp ⟨Prod.swap,continuous_swap⟩).curry
  agree y p := by
    apply ContinuousMap.ext
    intro t
    exact D.agree y t p

noncomputable def descend : C(unitInterval × X.FatStage (n+1),T) :=
  D.curryData.descend.uncurry.comp ⟨Prod.swap,continuous_swap⟩

theorem descend_old (t : unitInterval) (q : X.FatStage n) :
    D.descend (t,X.fatStageInclusion n q) = D.old (t,q) :=
  congrArg (fun F : C(X.FatStage n,C(unitInterval,T)) => F q t) D.curryData.descend_old

theorem descend_cell (y : X.nonDegenerate (n+1)) (t : unitInterval)
    (q : (StdBlockSimplex.{u} (n+1)).fatRealization) :
    D.descend (t,X.fatStageCell y q) = D.chart y (t,q) :=
  congrArg (fun F : C((StdBlockSimplex (n+1)).fatRealization,C(unitInterval,T)) => F q t)
    (D.curryData.descend_top y)
end FatStageTimeGluing

/-- The actual fat stage is covered by the old stage and the attached
fat cells, including every old and newly degenerate original label. -/
theorem fatStage_point_cases (X : SSet.{u}) (n : Nat) (q : X.FatStage (n+1)) :
    (∃ p, X.fatStageInclusion n p=q) ∨
    (∃ (y : X.nonDegenerate (n+1)) (p : (StdBlockSimplex.{u} (n+1)).fatRealization),
      X.fatStageCell y p=q) := by
  refine Quot.inductionOn q ?_
  rintro ⟨⟨d,x⟩,p⟩
  by_cases h : x.val∈(X.nativeSkeleton n).obj (Opposite.op (SimplexCategory.mk d))
  · exact Or.inl ⟨(X.nativeSkeleton n).toSSet.fatCharacteristic ⟨x.val,h⟩ p,rfl⟩
  · obtain ⟨y,f,_,e,_⟩ := X.nextNativeSkeleton_core x.val x.property h
    exact Or.inr ⟨y,(StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel f) p,
      congrArg (fun z => (X.nativeSkeleton (n+1)).toSSet.fatCharacteristic z p) (Subtype.ext e.symm)⟩

namespace FatSkeletalLeftData
variable {X : SSet.{u}} {n : Nat} (D : FatSkeletalLeftData X n)

private noncomputable def nextThinMapData : ThinSkeletonGluing X n (X.FatStage (n+1)) where
  old := (X.fatStageInclusion n).comp D.retract
  chart y := (D.correctedCell y).comp (standardFatSection (n+1))
  agree y z := by
    obtain ⟨q,hq⟩ := (SSet.boundary.{u} (n+1)).toSSet.fatToOrdinary_surjective z
    have P : standardFatProjection (n+1)
      (standardFatSection (n+1) (standardThinProjection (n+1) (thinStandardBoundaryInclusion (n+1) z))) =
      standardFatProjection (n+1) (fatStandardBoundaryInclusion (n+1) q) := by
      rw [standardFatProjection_section,standardBoundary_projection,hq]
    change D.correctedCell y (standardFatSection (n+1)
        (standardThinProjection (n+1) (thinStandardBoundaryInclusion (n+1) z))) =
      X.fatStageInclusion n (D.retract (X.thinStageAttaching y z))
    rw [D.correctedCell_boundary_equal y q _ P,D.correctedCell_boundary,hq]

private noncomputable def stageFirst : FatStageTimeGluing X n (X.FatStage (n+1)) where
  old := (X.fatStageInclusion n).comp D.track
  chart := D.cellCorrectionTrack
  agree := D.cellCorrectionTrack_boundary

private noncomputable def stageSecond : FatStageTimeGluing X n (X.FatStage (n+1)) where
  old := (((X.fatStageInclusion n).comp D.retract).comp (X.stageProjection n)).comp
    ⟨Prod.snd,continuous_snd⟩
  chart y := (D.correctedCell y).comp (standardFatBlockTrack (n+1))
  agree y t q := by
    change D.correctedCell y (standardFatBlockTrack (n+1) (t,fatStandardBoundaryInclusion (n+1) q)) =
      X.fatStageInclusion n (D.retract (X.stageProjection n (X.fatStageAttaching y q)))
    have E := standardFatBlockTrack_stays (n+1) t (fatStandardBoundaryInclusion (n+1) q)
    rw [D.correctedCell_boundary_equal y q _ E,D.correctedCell_boundary,X.stageProjection_attach]

private noncomputable def joinPoint : C(X.FatStage (n+1),X.FatStage (n+1)) :=
  D.stageFirst.descend.comp ⟨fun q => (1,q),continuous_const.prodMk continuous_id⟩

private theorem first_start (q : X.FatStage (n+1)) :
    D.stageFirst.descend (0,q)=q := by
  rcases X.fatStage_point_cases n q with ⟨v,rfl⟩|⟨y,p,rfl⟩
  · rw [FatStageTimeGluing.descend_old]
    exact congrArg (X.fatStageInclusion n) (D.start v)
  · rw [FatStageTimeGluing.descend_cell]
    exact D.cellCorrectionTrack_zero y p

private theorem second_start (q : X.FatStage (n+1)) :
    D.stageSecond.descend (0,q)=D.joinPoint q := by
  change D.stageSecond.descend (0,q)=D.stageFirst.descend (1,q)
  rcases X.fatStage_point_cases n q with ⟨v,rfl⟩|⟨y,p,rfl⟩
  · rw [FatStageTimeGluing.descend_old,FatStageTimeGluing.descend_old]
    change X.fatStageInclusion n (D.retract (X.stageProjection n v))=
      X.fatStageInclusion n (D.track (1,v))
    rw [D.finish]
  · rw [FatStageTimeGluing.descend_cell,FatStageTimeGluing.descend_cell]
    change D.correctedCell y (standardFatBlockTrack (n+1) (0,p)) =
      D.cellCorrectionTrack y (1,p)
    rw [standardFatBlockTrack_zero]
    rfl

private theorem second_end (q : X.FatStage (n+1)) :
    D.stageSecond.descend (1,q)=D.nextThinMapData.descend (X.stageProjection (n+1) q) := by
  rcases X.fatStage_point_cases n q with ⟨v,rfl⟩|⟨y,p,rfl⟩
  · rw [FatStageTimeGluing.descend_old,X.stageProjection_inclusion]
    change X.fatStageInclusion n (D.retract (X.stageProjection n v)) =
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
noncomputable def next : FatSkeletalLeftData X (n+1) := by
  let r := D.nextThinMapData.descend
  let E : (ContinuousMap.id (X.FatStage (n+1))).Homotopy D.joinPoint :=
    ⟨D.stageFirst.descend,D.first_start,fun _ => rfl⟩
  let F : (D.joinPoint).Homotopy (r.comp (X.stageProjection (n+1))) :=
    ⟨D.stageSecond.descend,D.second_start,D.second_end⟩
  let H := E.trans F
  exact ⟨r,H.toContinuousMap,H.apply_zero,H.apply_one⟩

end FatSkeletalLeftData
end SSet
