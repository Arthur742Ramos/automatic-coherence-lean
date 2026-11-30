module

public import Mathlib
public import AutomaticCoherence.BoundaryNDRRelativeProjectedLift

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval
universe u

/-- A left homotopy inverse with the additional strict identity that
its entire projected track descends to the thin stage at every time. -/
structure FatSkeletalProjectionTrack (X : SSet.{u}) (n : Nat) where
  left : FatSkeletalLeftData X n
  thin : C(I × X.ThinStage n,X.ThinStage n)
  tracks : ∀ t q, X.stageProjection n (left.track (t,q))=thin (t,X.stageProjection n q)

namespace FatSkeletalProjectionTrack
variable {X : SSet.{u}} {n : Nat} (D : FatSkeletalProjectionTrack X n)

theorem thin_start (p : X.ThinStage n) : D.thin (0,p)=p := by
  obtain ⟨q,rfl⟩ := (X.nativeSkeleton n).toSSet.fatToOrdinary_surjective p
  change D.thin (0,X.stageProjection n q)=X.stageProjection n q
  rw [←D.tracks,D.left.start]

theorem thin_finish (p : X.ThinStage n) : D.thin (1,p)=X.stageProjection n (D.left.retract p) := by
  obtain ⟨q,rfl⟩ := (X.nativeSkeleton n).toSSet.fatToOrdinary_surjective p
  change D.thin (1,X.stageProjection n q)=X.stageProjection n (D.left.retract (X.stageProjection n q))
  rw [←D.tracks,D.left.finish]

open private zeroTo stageZeroCore stageZeroCore_label stageZeroFatChart stageZeroFatCharts from FatSkeletalLeftBase

private theorem base_track (X : SSet.{u}) (t : I) (p : X.FatStage 0) :
    X.stageProjection 0 (X.fatSkeletalLeftBase.track (t,p))=X.stageProjection 0 p := by
  refine Quot.inductionOn p ?_
  rintro ⟨⟨d,x⟩,q⟩
  let Y := (X.nativeSkeleton 0).toSSet
  change Y.fatToOrdinary ((stageZeroFatCharts X).descend (Y.fatCharacteristic x q) t) =
    Y.fatToOrdinary (Y.fatCharacteristic x q)
  rw [FatRealizationChartMap.descend_chart]
  change Y.fatToOrdinary (Y.fatVariableBlockHomotopy (zeroTo _) (stageZeroCore X x) (t,q)) = _
  rw [Y.fatToOrdinary_fatVariableBlockHomotopy,←Y.characteristicMapAt_naturality,stageZeroCore_label]
  rfl

noncomputable def base (X : SSet.{u}) : FatSkeletalProjectionTrack X 0 :=
  ⟨X.fatSkeletalLeftBase,⟨Prod.snd,continuous_snd⟩,base_track X⟩

end FatSkeletalProjectionTrack
end SSet
