module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.FatSkeletalLeftStep

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory

private def zeroTo (a : SimplexCategory) : a ⟶ mk 0 :=
  SimplexCategory.const a (mk 0) 0

private theorem zeroTo_unique {a : SimplexCategory} (f : a ⟶ mk 0) : f=zeroTo a := by
  apply Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  have x : (f.toOrderHom i).val<1 := (f.toOrderHom i).isLt
  have y : ((zeroTo a).toOrderHom i).val<1 := ((zeroTo a).toOrderHom i).isLt
  omega

private def stageZeroCore (X : SSet.{u}) {a : SimplexCategory}
    (x : (X.nativeSkeleton 0).toSSet.obj (op a)) :
    (X.nativeSkeleton 0).toSSet.obj (op (mk 0)) :=
  (X.nativeSkeleton 0).toSSet.map (SimplexCategory.const (mk 0) a 0).op x

private theorem stageZeroCore_of_label (X : SSet.{u}) {a : SimplexCategory}
    (x : (X.nativeSkeleton 0).toSSet.obj (op a)) (y : X.obj (op (mk 0)))
    (ex : X.map (zeroTo a).op y = x.val) :
    (stageZeroCore X x).val=y := by
  change X.map (SimplexCategory.const (mk 0) a 0).op x.val = _
  rw [←ex,←FunctorToTypes.map_comp_apply,←op_comp]
  have e : SimplexCategory.const (mk 0) a 0 ≫ zeroTo a = 𝟙 (mk 0) :=
    (zeroTo_unique _).trans (zeroTo_unique _).symm
  rw [e,op_id,FunctorToTypes.map_id_apply]

private theorem stageZeroCore_label (X : SSet.{u}) {a : SimplexCategory}
    (x : (X.nativeSkeleton 0).toSSet.obj (op a)) :
    (X.nativeSkeleton 0).toSSet.map (zeroTo a).op (stageZeroCore X x)=x := by
  obtain ⟨k,hk,f,y,e⟩ := x.property
  have f0 : k=0 := Nat.le_zero.mp hk
  subst k
  have W := (zeroTo_unique f) ▸ e
  apply Subtype.ext
  change X.map (zeroTo a).op (stageZeroCore X x).val=x.val
  rw [X.stageZeroCore_of_label x y W,W]

private theorem stageZeroCore_naturality (X : SSet.{u}) {a b : SimplexCategory} (f : a ⟶ b)
    (x : (X.nativeSkeleton 0).toSSet.obj (op b)) :
    stageZeroCore X ((X.nativeSkeleton 0).toSSet.map f.op x)=stageZeroCore X x := by
  apply Subtype.ext
  apply X.stageZeroCore_of_label
  have ex := congrArg Subtype.val (X.stageZeroCore_label x)
  change X.map (zeroTo b).op (stageZeroCore X x).val=x.val at ex
  change X.map (zeroTo a).op (stageZeroCore X x).val=X.map f.op x.val
  rw [←ex,←FunctorToTypes.map_comp_apply,←op_comp,zeroTo_unique (f≫zeroTo b)]

private theorem toTopObj_zero_subsingleton : Subsingleton (mk 0).toTopObj where
  allEq p q := by
    apply toTopObj.ext
    funext j
    have e : j=0 := by
      apply Fin.ext
      have h : j.val<1 := j.isLt
      change j.val=0
      omega
    subst j
    have vP : p.val 0=1 := by
      have H := p.property
      change (∑ j : Fin 1,p.val j)=1 at H
      simpa only [Fin.sum_univ_one] using H
    have vQ : q.val 0=1 := by
      have H := q.property
      change (∑ j : Fin 1,q.val j)=1 at H
      simpa only [Fin.sum_univ_one] using H
    exact vP.trans vQ.symm

private noncomputable def fixedVertexCoordinate : (mk 0).toTopObj :=
  standardBarycenter (mk 0)

private noncomputable def stageZeroThinCharts (X : SSet.{u}) :
    RealizationChartMap (X.nativeSkeleton 0).toSSet (X.FatStage 0) where
  chart a x := ContinuousMap.const a.toTopObj
    ((X.nativeSkeleton 0).toSSet.fatCharacteristic (stageZeroCore X x) fixedVertexCoordinate)
  agree f x p := by
    change (X.nativeSkeleton 0).toSSet.fatCharacteristic
        (stageZeroCore X ((X.nativeSkeleton 0).toSSet.map f.op x)) fixedVertexCoordinate =
      (X.nativeSkeleton 0).toSSet.fatCharacteristic (stageZeroCore X x) fixedVertexCoordinate
    rw [X.stageZeroCore_naturality f x]

private noncomputable def stageZeroFatChart (X : SSet.{u}) {d : Nat}
    (x : (X.nativeSkeleton 0).toSSet.obj (op (mk d))) :
    C(unitInterval × (mk d).toTopObj,X.FatStage 0) :=
  (X.nativeSkeleton 0).toSSet.fatVariableBlockHomotopy (zeroTo (mk d)) (stageZeroCore X x)

private noncomputable def stageZeroFatCharts (X : SSet.{u}) :
    FatRealizationChartMap (X.nativeSkeleton 0).toSSet C(unitInterval,X.FatStage 0) where
  chart _ x := ((stageZeroFatChart X x).comp ⟨Prod.swap,continuous_swap⟩).curry
  agree f mono x p := by
    apply ContinuousMap.ext
    intro t
    let Y := (X.nativeSkeleton 0).toSSet
    change Y.fatVariableBlockHomotopy (zeroTo _) (stageZeroCore X (Y.map f.op x)) (t,p) =
      Y.fatVariableBlockHomotopy (zeroTo _) (stageZeroCore X x) (t,toTopMap f p)
    rw [X.stageZeroCore_naturality f x,←Y.fatVariableBlockHomotopy_naturality_fine f,zeroTo_unique (f≫zeroTo _)]

/-- Unconditional base for the actual finite-dimensional fat→ordinary
left-inverse induction; no connectedness or nonempty space premise. -/
noncomputable def fatSkeletalLeftBase (X : SSet.{u}) : FatSkeletalLeftData X 0 := by
  let r := (stageZeroThinCharts X).descend
  let H := (stageZeroFatCharts X).descend.uncurry.comp ⟨Prod.swap,continuous_swap⟩
  refine ⟨r,H,?_,?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    rintro ⟨⟨d,x⟩,p⟩
    let Y := (X.nativeSkeleton 0).toSSet
    change ((stageZeroFatCharts X).descend (Y.fatCharacteristic x p)) 0 = Y.fatCharacteristic x p
    rw [FatRealizationChartMap.descend_chart]
    change Y.fatVariableBlockHomotopy (zeroTo (mk d)) (stageZeroCore X x) (0,p) = _
    rw [Y.fatVariableBlockHomotopy_zero,X.stageZeroCore_label x]
  · intro q
    refine Quot.inductionOn q ?_
    rintro ⟨⟨d,x⟩,p⟩
    let Y := (X.nativeSkeleton 0).toSSet
    change ((stageZeroFatCharts X).descend (Y.fatCharacteristic x p)) 1 =
      (stageZeroThinCharts X).descend (Y.characteristicMapAt (mk d) x p)
    rw [FatRealizationChartMap.descend_chart,RealizationChartMap.descend_characteristic]
    change Y.fatVariableBlockHomotopy (zeroTo (mk d)) (stageZeroCore X x) (1,p) =
      Y.fatCharacteristic (stageZeroCore X x) fixedVertexCoordinate
    rw [Y.fatVariableBlockHomotopy_one]
    exact congrArg (Y.fatCharacteristic (stageZeroCore X x)) (toTopObj_zero_subsingleton.allEq _ _)

/-- Every finite-dimensional actual skeletal stage has a native left
homotopy inverse for its own fat-to-ordinary comparison. -/
noncomputable def fatSkeletalLeft (X : SSet.{u}) : (n : Nat) → FatSkeletalLeftData X n
  | 0 => X.fatSkeletalLeftBase
  | n+1 => (X.fatSkeletalLeft n).next

end SSet
