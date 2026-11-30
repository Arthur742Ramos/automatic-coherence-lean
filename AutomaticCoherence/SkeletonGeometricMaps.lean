module

public import Mathlib
public import AutomaticCoherence.ThinSkeletonTopologicalPushout

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

abbrev FatStage (X : SSet.{u}) (n : Nat) := (X.nativeSkeleton n).toSSet.fatRealization
noncomputable abbrev ThinStage (X : SSet.{u}) (n : Nat) := SSet.nnToTop.obj (X.nativeSkeleton n).toSSet

noncomputable def fatStageInclusion (X : SSet.{u}) (n : Nat) : C(X.FatStage n,X.FatStage (n+1)) :=
  fatRealizationMap (X.nativeSkeletonStep n)
noncomputable def thinStageInclusion (X : SSet.{u}) (n : Nat) : C(X.ThinStage n,X.ThinStage (n+1)) :=
  (SSet.nnToTop.map (X.nativeSkeletonStep n)).hom
noncomputable def fatStageCell (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1)) :
    C((StdBlockSimplex (n+1)).fatRealization,X.FatStage (n+1)) :=
  fatRealizationMap (X.nativeSkeletonTopChart y)

noncomputable def thinStageCell (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1)) :
    C((mk (n+1)).toTopObj,X.ThinStage (n+1)) :=
  (SSet.nnToTop.map (X.nativeSkeletonTopChart y)).hom.comp (standardThinSection (n+1))

noncomputable def stageProjection (X : SSet.{u}) (n : Nat) : C(X.FatStage n,X.ThinStage n) :=
  (X.nativeSkeleton n).toSSet.fatToOrdinary

noncomputable def fatStageAttaching (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1)) :
    C((SSet.boundary.{u} (n+1)).toSSet.fatRealization,X.FatStage n) :=
  fatRealizationMap (X.nativeSkeletonAttach y)

noncomputable def thinStageAttaching (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1)) :
    C(SSet.nnToTop.obj (SSet.boundary.{u} (n+1)).toSSet,X.ThinStage n) :=
  (SSet.nnToTop.map (X.nativeSkeletonAttach y)).hom

noncomputable def fatStandardBoundaryInclusion (m : Nat) :
    C((SSet.boundary.{u} m).toSSet.fatRealization,(StdBlockSimplex.{u} m).fatRealization) :=
  fatRealizationMap (SSet.boundary.{u} m).ι

noncomputable def thinStandardBoundaryInclusion (m : Nat) :
    C(SSet.nnToTop.obj (SSet.boundary.{u} m).toSSet,SSet.nnToTop.obj (StdBlockSimplex.{u} m)) :=
  (SSet.nnToTop.map (SSet.boundary.{u} m).ι).hom

theorem fatRealizationMap_comp {A B C : SSet.{u}} (F : A ⟶ B) (G : B ⟶ C) (p : A.fatRealization) :
    fatRealizationMap (F≫G) p=fatRealizationMap G (fatRealizationMap F p) := by
  refine Quot.inductionOn p ?_
  rintro ⟨⟨d,x⟩,p⟩
  rfl

theorem fatStage_attach_comm (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1))
    (q : (SSet.boundary.{u} (n+1)).toSSet.fatRealization) :
    X.fatStageCell y (fatStandardBoundaryInclusion (n+1) q) =
      X.fatStageInclusion n (X.fatStageAttaching y q) := by
  exact (fatRealizationMap_comp _ _ q).symm.trans
    ((congrArg (fun g : (SSet.boundary.{u} (n+1)).toSSet ⟶ (X.nativeSkeleton (n+1)).toSSet =>
      fatRealizationMap g q) (X.nativeSkeletonChart_square y)).trans (fatRealizationMap_comp _ _ q))

theorem stageProjection_inclusion (X : SSet.{u}) (n : Nat) (q : X.FatStage n) :
    X.stageProjection (n+1) (X.fatStageInclusion n q) =
      X.thinStageInclusion n (X.stageProjection n q) :=
  fatToOrdinary_map _ _

theorem stageProjection_cell (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1))
    (q : (StdBlockSimplex.{u} (n+1)).fatRealization) :
    X.stageProjection (n+1) (X.fatStageCell y q) =
      X.thinStageCell y (standardFatProjection (n+1) q) := by
  change (X.nativeSkeleton (n+1)).toSSet.fatToOrdinary (fatRealizationMap (X.nativeSkeletonTopChart y) q) =
      SSet.nnToTop.map (X.nativeSkeletonTopChart y) (standardThinSection (n+1) (standardFatProjection (n+1) q))
  rw [fatToOrdinary_map,←standardThinProjection_fat,standardThinSection_projection]

theorem stageProjection_attach (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1))
    (q : (SSet.boundary.{u} (n+1)).toSSet.fatRealization) :
    X.stageProjection n (X.fatStageAttaching y q) =
      X.thinStageAttaching y ((SSet.boundary.{u} (n+1)).toSSet.fatToOrdinary q) :=
  fatToOrdinary_map _ _

theorem standardPreboundary_inverse_inclusion (m : Nat)
    (q : ((standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m :
      Set (StdBlockSimplex.{u} m).fatRealization)) :
    fatStandardBoundaryInclusion m ((standardFatBoundaryHomeomorph.{u} m).symm q) = q.val :=
  congrArg Subtype.val ((standardFatBoundaryHomeomorph.{u} m).apply_symm_apply q)

theorem standardBoundary_projection (m : Nat)
    (q : (SSet.boundary.{u} m).toSSet.fatRealization) :
    standardFatProjection.{u} m (fatStandardBoundaryInclusion m q) =
      standardThinProjection.{u} m (thinStandardBoundaryInclusion m
        ((SSet.boundary.{u} m).toSSet.fatToOrdinary q)) := by
  rw [←standardThinProjection_fat]
  exact congrArg (standardThinProjection m) (fatToOrdinary_map _ _)

theorem standardBoundary_projection_injective (m : Nat) :
    Function.Injective (fun q => standardThinProjection.{u} m (thinStandardBoundaryInclusion m q)) :=
  (standardThinHomeomorph.{u} m).injective.comp (SSet.boundary.{u} m).realization_injective

end SSet
