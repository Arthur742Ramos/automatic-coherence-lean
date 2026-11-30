module

public import Mathlib
public import AutomaticCoherence.FatRealizationContinuousDescent

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- The actual topological attaching cocone for the fat realization.
The top cell and its attaching boundary both retain all original
degeneracies, not only the finite thin simplex. -/
structure FatSkeletonGluing (X : SSet.{u}) (n : Nat) (T : Type*) [TopologicalSpace T] where
  old : C((X.nativeSkeleton n).toSSet.fatRealization,T)
  chart : X.nonDegenerate (n+1) → C((StdBlockSimplex (n+1)).fatRealization,T)
  agree : ∀ (y : X.nonDegenerate (n+1)) (q : (SSet.boundary.{u} (n+1)).toSSet.fatRealization),
    chart y (fatRealizationMap (SSet.boundary.{u} (n+1)).ι q) =
      old (fatRealizationMap (X.nativeSkeletonAttach y) q)

namespace FatSkeletonGluing
variable {X : SSet.{u}} {n : Nat} {T : Type*} [TopologicalSpace T] (B : FatSkeletonGluing X n T)

private noncomputable def chartMap (d : Nat) (x : (X.nativeSkeleton (n+1)).toSSet.obj (op (SimplexCategory.mk d))) :
    C((SimplexCategory.mk d).toTopObj,T) := by
  classical
  exact if h : x.val∈(X.nativeSkeleton n).obj (op (SimplexCategory.mk d)) then
    B.old.comp ((X.nativeSkeleton n).toSSet.fatCharacteristic ⟨x.val,h⟩)
    else
      let core := X.nextNativeSkeleton_core x.val x.property h
      (B.chart core.choose).comp ((StdBlockSimplex (n+1)).fatCharacteristic
        (stdBlockLabel core.choose_spec.choose))

private theorem chartMap_old {d : Nat} (x : (X.nativeSkeleton n).toSSet.obj (op (SimplexCategory.mk d))) :
    B.chartMap d ((X.nativeSkeletonStep n).app _ x) =
      B.old.comp ((X.nativeSkeleton n).toSSet.fatCharacteristic x) := by
  classical
  have h : ((X.nativeSkeletonStep n).app _ x).val ∈ (X.nativeSkeleton n).obj (op (SimplexCategory.mk d)) :=
    x.property
  unfold chartMap
  rw [dif_pos h]
  rfl

private theorem chartMap_top {d : Nat} (y : X.nonDegenerate (n+1)) (f : SimplexCategory.mk d ⟶ SimplexCategory.mk (n+1)) :
    B.chartMap d ((X.nativeSkeletonTopChart y).app _ (stdBlockLabel f)) =
      (B.chart y).comp ((StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel f)) := by
  classical
  let x := ((X.nativeSkeletonTopChart y).app _ (stdBlockLabel f))
  by_cases epi : Epi f
  · have hn : x.val ∉ (X.nativeSkeleton n).obj (op (SimplexCategory.mk d)) :=
      fun m => ((boundary_map_mem_previous f y).mp m) epi
    change B.chartMap d x = _
    unfold chartMap
    rw [dif_neg hn]
    let C := X.nextNativeSkeleton_core x.val x.property hn
    letI : Epi f := epi
    have E := C.choose_spec.choose_spec.2.2 y f rfl
    calc
      _ = (B.chart C.choose).comp ((StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel f)) :=
        congrArg (fun e : SimplexCategory.mk d ⟶ SimplexCategory.mk (n+1) => (B.chart C.choose).comp
         ((StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel e))) E.2
      _ = _ := congrArg (fun z => (B.chart z).comp
        ((StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel f))) E.1
  · have h : x.val ∈ (X.nativeSkeleton n).obj (op (SimplexCategory.mk d)) := (boundary_map_mem_previous f y).mpr epi
    change B.chartMap d x = _
    unfold chartMap
    rw [dif_pos h]
    have hBd : stdBlockLabel f ∈ (SSet.boundary.{u} (n+1)).obj (op (SimplexCategory.mk d)) :=
      fun E => epi (epi_iff_surjective.mpr E)
    apply ContinuousMap.ext
    intro p
    have H := B.agree y ((SSet.boundary.{u} (n+1)).toSSet.fatCharacteristic ⟨stdBlockLabel f,hBd⟩ p)
    rw [fatRealizationMap_chart,fatRealizationMap_chart] at H
    exact H.symm

private noncomputable def FatChartData : FatRealizationChartMap (X.nativeSkeleton (n+1)).toSSet T where
  chart := B.chartMap
  agree {k d} g mono x p := by
    let H := (X.nativeSkeleton (n+1)).toSSet
    by_cases h : x.val∈(X.nativeSkeleton n).obj (op (SimplexCategory.mk d))
    · let v : (X.nativeSkeleton n).toSSet.obj (op (SimplexCategory.mk d)) := ⟨x.val,h⟩
      have e : (X.nativeSkeletonStep n).app _ v=x := Subtype.ext rfl
      rw [←e,B.chartMap_old]
      have eq : H.map g.op ((X.nativeSkeletonStep n).app _ v) =
        (X.nativeSkeletonStep n).app _ ((X.nativeSkeleton n).toSSet.map g.op v) :=
        (ConcreteCategory.congr_hom ((X.nativeSkeletonStep n).naturality g.op) v).symm
      change B.chartMap k (H.map g.op ((X.nativeSkeletonStep n).app _ v)) p = _
      rw [eq,B.chartMap_old]
      exact congrArg B.old ((X.nativeSkeleton n).toSSet.fatCharacteristic_mono_naturality g v p)
    · obtain ⟨y,f,_,eq,_⟩ := X.nextNativeSkeleton_core x.val x.property h
      have e : (X.nativeSkeletonTopChart y).app _ (stdBlockLabel f)=x := Subtype.ext eq.symm
      rw [←e,B.chartMap_top]
      have nty : H.map g.op ((X.nativeSkeletonTopChart y).app _ (stdBlockLabel f)) =
        (X.nativeSkeletonTopChart y).app _ (stdBlockLabel (g≫f)) :=
        (ConcreteCategory.congr_hom ((X.nativeSkeletonTopChart y).naturality g.op) (stdBlockLabel f)).symm
      change B.chartMap k (H.map g.op ((X.nativeSkeletonTopChart y).app _ (stdBlockLabel f))) p = _
      rw [nty,B.chartMap_top]
      exact congrArg (B.chart y) ((StdBlockSimplex (n+1)).fatCharacteristic_mono_naturality g
        (stdBlockLabel f) p)

/-- Descend through the actual fat quotient using unique old/epi-core
choices and checking every legitimate monic face relation. -/
noncomputable def descend : C((X.nativeSkeleton (n+1)).toSSet.fatRealization,T) :=
  (B.FatChartData).descend

theorem descend_old : B.descend.comp (fatRealizationMap (X.nativeSkeletonStep n))=B.old := by
  apply FatRealizationChartMap.continuousMap_ext
  intro d x p
  change B.descend (fatRealizationMap (X.nativeSkeletonStep n)
    ((X.nativeSkeleton n).toSSet.fatCharacteristic x p)) = _
  rw [fatRealizationMap_chart,descend,FatRealizationChartMap.descend_chart]
  change B.chartMap d ((X.nativeSkeletonStep n).app _ x) p = _
  rw [B.chartMap_old]
  rfl

theorem descend_top (y : X.nonDegenerate (n+1)) :
    B.descend.comp (fatRealizationMap (X.nativeSkeletonTopChart y))=B.chart y := by
  apply FatRealizationChartMap.continuousMap_ext
  intro d x p
  let f := stdSimplex.objEquiv x
  change B.descend (fatRealizationMap (X.nativeSkeletonTopChart y)
    ((StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel f) p)) = _
  rw [fatRealizationMap_chart,descend,FatRealizationChartMap.descend_chart]
  change B.chartMap d ((X.nativeSkeletonTopChart y).app _ (stdBlockLabel f)) p = _
  rw [B.chartMap_top]
  rfl

/-- The actual topological universal property of the skeletal attaching
family, independent of any claim about homotopy invariance yet. -/
theorem descend_unique (F : C((X.nativeSkeleton (n+1)).toSSet.fatRealization,T))
    (old : F.comp (fatRealizationMap (X.nativeSkeletonStep n))=B.old)
    (top : ∀ y, F.comp (fatRealizationMap (X.nativeSkeletonTopChart y))=B.chart y) :
    F=B.descend := by
  apply FatRealizationChartMap.continuousMap_ext
  intro d x p
  rw [descend,FatRealizationChartMap.descend_chart]
  change _ = B.chartMap d x p
  by_cases h : x.val∈(X.nativeSkeleton n).obj (op (SimplexCategory.mk d))
  · let v : (X.nativeSkeleton n).toSSet.obj (op (SimplexCategory.mk d)) := ⟨x.val,h⟩
    have e : (X.nativeSkeletonStep n).app _ v=x := Subtype.ext rfl
    rw [←e,B.chartMap_old]
    exact congrArg (fun f : C((X.nativeSkeleton n).toSSet.fatRealization,T) =>
      f ((X.nativeSkeleton n).toSSet.fatCharacteristic v p)) old
  · obtain ⟨y,g,_,eg,_⟩ := X.nextNativeSkeleton_core x.val x.property h
    have e : (X.nativeSkeletonTopChart y).app _ (stdBlockLabel g)=x := Subtype.ext eg.symm
    rw [←e,B.chartMap_top]
    exact congrArg (fun f : C((StdBlockSimplex (n+1)).fatRealization,T) =>
      f ((StdBlockSimplex (n+1)).fatCharacteristic (stdBlockLabel g) p)) (top y)

end FatSkeletonGluing
end SSet
