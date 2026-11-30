module

public import Mathlib
public import AutomaticCoherence.ThinStandardBoundary

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- The exact ordinary topological skeletal attaching family. Top
charts use actual coordinate simplices, and the boundary condition
uses the geometric realization of the literal simplicial boundary. -/
structure ThinSkeletonGluing (X : SSet.{u}) (n : Nat) (T : Type*) [TopologicalSpace T] where
  old : C(SSet.nnToTop.obj (X.nativeSkeleton n).toSSet,T)
  chart : X.nonDegenerate (n+1) → C((SimplexCategory.mk (n+1)).toTopObj,T)
  agree : ∀ (y : X.nonDegenerate (n+1))
      (z : SSet.nnToTop.obj (SSet.boundary.{u} (n+1)).toSSet),
    chart y (standardThinProjection (n+1) (SSet.nnToTop.map (SSet.boundary.{u} (n+1)).ι z)) =
      old (SSet.nnToTop.map (X.nativeSkeletonAttach y) z)

namespace ThinSkeletonGluing
open SimplexCategory
variable {X : SSet.{u}} {n : Nat} {T : Type*} [TopologicalSpace T] (B : ThinSkeletonGluing X n T)

private noncomputable def fatData : FatSkeletonGluing X n T where
  old := B.old.comp (X.nativeSkeleton n).toSSet.fatToOrdinary
  chart y := (B.chart y).comp (standardFatProjection (n+1))
  agree y z := by
    change B.chart y (standardFatProjection (n+1) (fatRealizationMap (SSet.boundary.{u} (n+1)).ι z)) =
      B.old ((X.nativeSkeleton n).toSSet.fatToOrdinary (fatRealizationMap (X.nativeSkeletonAttach y) z))
    rw [←standardThinProjection_fat,fatToOrdinary_map,fatToOrdinary_map]
    exact B.agree y _

private noncomputable def appChart (a : SimplexCategory)
    (x : (X.nativeSkeleton (n+1)).toSSet.obj (op a)) : C(a.toTopObj,T) :=
  B.fatData.descend.comp ((X.nativeSkeleton (n+1)).toSSet.fatCharacteristicAt a x)

private theorem appChart_old {a : SimplexCategory} (x : (X.nativeSkeleton n).toSSet.obj (op a))
    (p : a.toTopObj) :
    B.appChart a ((X.nativeSkeletonStep n).app (op a) x) p =
      B.old ((X.nativeSkeleton n).toSSet.characteristicMapAt a x p) := by
  induction a using SimplexCategory.rec with
  | mk d =>
    have H := congrArg (fun F : C((X.nativeSkeleton n).toSSet.fatRealization,T) =>
      F ((X.nativeSkeleton n).toSSet.fatCharacteristic x p)) B.fatData.descend_old
    exact H

private theorem appChart_top {a : SimplexCategory} (y : X.nonDegenerate (n+1))
    (f : a ⟶ SimplexCategory.mk (n+1)) (p : a.toTopObj) :
    B.appChart a ((X.nativeSkeletonTopChart y).app (op a) (stdSimplex.objEquiv.symm f)) p =
      B.chart y (toTopMap f p) := by
  induction a using SimplexCategory.rec with
  | mk d =>
    have H := congrArg (fun F : C((StdBlockSimplex (n+1)).fatRealization,T) =>
      F ((StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel f) p)) (B.fatData.descend_top y)
    exact H

private noncomputable def chartData : RealizationChartMap (X.nativeSkeleton (n+1)).toSSet T where
  chart := B.appChart
  agree {a b} f x p := by
    let H := (X.nativeSkeleton (n+1)).toSSet
    by_cases h : x.val ∈ (X.nativeSkeleton n).obj (op b)
    · let z : (X.nativeSkeleton n).toSSet.obj (op b) := ⟨x.val,h⟩
      have e : (X.nativeSkeletonStep n).app (op b) z=x := Subtype.ext rfl
      rw [←e,B.appChart_old]
      have eq : H.map f.op ((X.nativeSkeletonStep n).app (op b) z) =
        (X.nativeSkeletonStep n).app (op a) ((X.nativeSkeleton n).toSSet.map f.op z) :=
        (ConcreteCategory.congr_hom ((X.nativeSkeletonStep n).naturality f.op) z).symm
      change B.appChart a (H.map f.op ((X.nativeSkeletonStep n).app (op b) z)) p = _
      rw [eq,B.appChart_old,(X.nativeSkeleton n).toSSet.characteristicMapAt_naturality]
    · have H : ∃ (y : X.nonDegenerate (n+1)) (g : b ⟶ SimplexCategory.mk (n+1)), x.val=X.map g.op y.val := by
        induction b using SimplexCategory.rec with
        | mk k =>
          obtain ⟨y,g,_,eq,_⟩ := X.nextNativeSkeleton_core x.val x.property h
          exact ⟨y,g,eq⟩
      obtain ⟨y,g,eq⟩ := H
      let z : (StdBlockSimplex (n+1)).obj (op b) := stdSimplex.objEquiv.symm g
      have e : (X.nativeSkeletonTopChart y).app (op b) z=x := Subtype.ext eq.symm
      rw [←e]
      change B.appChart a ((X.nativeSkeleton (n+1)).toSSet.map f.op
        ((X.nativeSkeletonTopChart y).app (op b) (stdSimplex.objEquiv.symm g))) p =
        B.appChart b ((X.nativeSkeletonTopChart y).app (op b) (stdSimplex.objEquiv.symm g)) (toTopMap f p)
      have hF : (X.nativeSkeleton (n+1)).toSSet.map f.op
          ((X.nativeSkeletonTopChart y).app (op b) (stdSimplex.objEquiv.symm g)) =
        (X.nativeSkeletonTopChart y).app (op a) (stdSimplex.objEquiv.symm (f≫g)) :=
        (ConcreteCategory.congr_hom ((X.nativeSkeletonTopChart y).naturality f.op) z).symm
      rw [hF,B.appChart_top,B.appChart_top,toTopMap_comp_point]

/-- Realization of the actual thin skeletal pushout, with exact
ordinary degeneracies respected in addition to literal faces. -/
noncomputable def descend : C(SSet.nnToTop.obj (X.nativeSkeleton (n+1)).toSSet,T) :=
  B.chartData.descend

theorem descend_old (q : SSet.nnToTop.obj (X.nativeSkeleton n).toSSet) :
    B.descend (SSet.nnToTop.map (X.nativeSkeletonStep n) q) = B.old q := by
  obtain ⟨d,x,p,rfl⟩ := (X.nativeSkeleton n).toSSet.exists_characteristic_preimage q
  rw [characteristicMapAt_map,descend,RealizationChartMap.descend_characteristic]
  exact B.appChart_old x p

theorem descend_chart (y : X.nonDegenerate (n+1)) (p : (SimplexCategory.mk (n+1)).toTopObj) :
    B.descend (SSet.nnToTop.map (X.nativeSkeletonTopChart y) (standardThinSection (n+1) p)) =
      B.chart y p := by
  change B.descend (SSet.nnToTop.map (X.nativeSkeletonTopChart y) ((StdBlockSimplex (n+1)).characteristicMapAt
    (SimplexCategory.mk (n+1)) (stdSimplex.objEquiv.symm (𝟙 _)) p))=_
  rw [characteristicMapAt_map,descend,RealizationChartMap.descend_characteristic]
  change B.appChart _ ((X.nativeSkeletonTopChart y).app _ (stdSimplex.objEquiv.symm (𝟙 _))) p=_
  rw [B.appChart_top,toTopMap_id_point]

end ThinSkeletonGluing
end SSet
