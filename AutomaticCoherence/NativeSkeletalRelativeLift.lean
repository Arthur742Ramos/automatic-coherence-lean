module

public import AutomaticCoherence.NativeSkeletonSimplicialPushout
public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory
universe u

def nativeCellIn {X : SSet.{u}} (A : X.Subcomplex) {n : Nat}
    (y : X.obj (op (mk n))) (hy : y∈ A.obj (op (mk n))) : StdBlockSimplex n ⟶ A.toSSet where
  app a := ↾fun z => ⟨X.map (stdSimplex.objEquiv z).op y,A.map _ hy⟩
  naturality a b f := by
    ext z
    apply Subtype.ext
    change X.map (f.unop≫stdSimplex.objEquiv z).op y=X.map f (X.map (stdSimplex.objEquiv z).op y)
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

theorem core_mem_of_epi {X : SSet.{u}} (A : X.Subcomplex) {a b : SimplexCategory}
    (f : a ⟶ b) [Epi f] (y : X.obj (op b)) (h : X.map f.op y∈A.obj (op a)) :
    y∈A.obj (op b) := by
  obtain ⟨⟨g,e⟩⟩ := isSplitEpi_of_epi f
  have p := A.map g.op h
  change X.map g.op (X.map f.op y)∈A.obj (op b) at p
  rw [←FunctorToTypes.map_comp_apply,←op_comp,e,op_id,FunctorToTypes.map_id_apply] at p
  exact p

structure RelativeSkeletalLift {X K L : SSet.{u}} {A : X.Subcomplex}
    (p : K⟶L) (uA : A.toSSet⟶K) (v : X⟶L) (n : Nat) where
  map : (X.nativeSkeleton n).toSSet⟶K
  over : map≫p=(X.nativeSkeleton n).ι≫v
  old : ∀ a (x : (X.nativeSkeleton n).toSSet.obj a) (h : x.val∈A.obj a),
    map.app a x=uA.app a ⟨x.val,h⟩

theorem nativeSkeleton_cases {X : SSet.{u}} {n : Nat} {a : SimplexCategoryᵒᵖ}
    (x : (X.nativeSkeleton (n+1)).toSSet.obj a) :
    x.val∈(X.nativeSkeleton n).obj a ∨
      ∃ (y : X.nonDegenerate (n+1)) (f : a.unop ⟶ mk (n+1)),
        Epi f ∧ x.val=X.map f.op y.val := by
  by_cases h : x.val∈(X.nativeSkeleton n).obj a
  · exact Or.inl h
  · apply Or.inr
    rcases a with ⟨a⟩
    induction a using SimplexCategory.rec
    obtain ⟨y,f,epi,e,_⟩ := X.nextNativeSkeleton_core x.val x.property h
    exact ⟨y,f,epi,e⟩

namespace RelativeSkeletalLift
variable {X K L : SSet.{u}} {A : X.Subcomplex} {p : K⟶L} {uA : A.toSSet⟶K} {v : X⟶L}
    {n : Nat} (f : RelativeSkeletalLift p uA v n) (square : CommSq uA A.ι p v)

private theorem chart_square (y : X.nonDegenerate (n+1)) :
    CommSq (X.nativeSkeletonAttach y≫f.map) (SSet.boundary.{u} (n+1)).ι p
      (X.nativeSkeletonTopChart y≫(X.nativeSkeleton (n+1)).ι≫v) := ⟨by
  rw [Category.assoc,f.over,←Category.assoc,←Category.assoc,←Category.assoc]
  have e : (X.nativeSkeleton n).ι=X.nativeSkeletonStep n≫(X.nativeSkeleton (n+1)).ι := rfl
  rw [e,←Category.assoc,←nativeSkeletonChart_square]⟩

private theorem old_chart_coherent (y : X.nonDegenerate (n+1))
    (hy : y.val∈A.obj (op (SimplexCategory.mk (n+1)))) :
    (SSet.boundary.{u} (n+1)).ι≫(nativeCellIn A y.val hy≫uA)=X.nativeSkeletonAttach y≫f.map := by
  apply NatTrans.ext
  funext a
  ext z
  exact (f.old a ((X.nativeSkeletonAttach y).app a z)
    (A.map (stdSimplex.objEquiv z.val).op hy)).symm

noncomputable def nextChart [HasLiftingProperty (SSet.boundary.{u} (n+1)).ι p]
    (y : X.nonDegenerate (n+1)) : StdBlockSimplex (n+1)⟶K := by
  classical
  exact if hy : y.val∈A.obj (op (SimplexCategory.mk (n+1))) then nativeCellIn A y.val hy≫uA
    else (chart_square f y).lift

theorem nextChart_agree [HasLiftingProperty (SSet.boundary.{u} (n+1)).ι p] (y : X.nonDegenerate (n+1)) :
    (SSet.boundary.{u} (n+1)).ι≫f.nextChart y=X.nativeSkeletonAttach y≫f.map := by
  classical
  by_cases hy : y.val∈A.obj (op (SimplexCategory.mk (n+1)))
  · rw [nextChart,dif_pos hy]
    exact f.old_chart_coherent y hy
  · rw [nextChart,dif_neg hy]
    exact (chart_square f y).fac_left

include square in
theorem nextChart_over [HasLiftingProperty (SSet.boundary.{u} (n+1)).ι p] (y : X.nonDegenerate (n+1)) :
    f.nextChart y≫p=X.nativeSkeletonTopChart y≫(X.nativeSkeleton (n+1)).ι≫v := by
  classical
  by_cases hy : y.val∈A.obj (op (SimplexCategory.mk (n+1)))
  · rw [nextChart,dif_pos hy,Category.assoc,square.w,←Category.assoc,←Category.assoc]
    rfl
  · rw [nextChart,dif_neg hy]
    exact (chart_square f y).fac_right

noncomputable def nextGluing [HasLiftingProperty (SSet.boundary.{u} (n+1)).ι p] :
    NativeSkeletonGluing X n K :=
  ⟨f.map,f.nextChart,f.nextChart_agree⟩

/-- Relative successor stage respecting an arbitrary old simplicial
subcomplex and the prescribed target map. No finite cardinality assumed. -/
noncomputable def next (square : CommSq uA A.ι p v) [HasLiftingProperty (SSet.boundary.{u} (n+1)).ι p] :
    RelativeSkeletalLift p uA v (n+1) where
  map := f.nextGluing.descend
  over := by
    apply NatTrans.ext
    funext a
    ext x
    rcases nativeSkeleton_cases x with old|⟨y,g,_,eq⟩
    · let z : (X.nativeSkeleton n).toSSet.obj a := ⟨x.val,old⟩
      have e : (X.nativeSkeletonStep n).app a z=x := Subtype.ext rfl
      have he := congrFun (congrArg (fun M => M.app a) f.nextGluing.descend_old) z
      change f.nextGluing.descend.app a ((X.nativeSkeletonStep n).app a z)=f.map.app a z at he
      rw [e] at he
      change p.app a (f.nextGluing.descend.app a x)=v.app a x.val
      rw [he]
      exact congrFun (congrArg (fun M => M.app a) f.over) z
    · let z := stdSimplex.objEquiv.{u}.symm g
      have e : (X.nativeSkeletonTopChart y).app a z=x := by
        apply Subtype.ext
        change X.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm g)).op y.val=x.val
        rw [Equiv.apply_symm_apply]
        exact eq.symm
      have he := congrFun (congrArg (fun M => M.app a) (f.nextGluing.descend_chart y)) z
      change f.nextGluing.descend.app a ((X.nativeSkeletonTopChart y).app a z)=(f.nextChart y).app a z at he
      rw [e] at he
      change p.app a (f.nextGluing.descend.app a x)=v.app a x.val
      rw [he]
      have h := congrFun (congrArg (fun M => M.app a) (f.nextChart_over square y)) z
      change p.app a ((f.nextChart y).app a z)=v.app a ((X.nativeSkeletonTopChart y).app a z).val at h
      rw [e] at h
      exact h
  old a x ha := by
    rcases nativeSkeleton_cases x with old|⟨y,g,epi,eq⟩
    · let z : (X.nativeSkeleton n).toSSet.obj a := ⟨x.val,old⟩
      have e : (X.nativeSkeletonStep n).app a z=x := Subtype.ext rfl
      have he := congrFun (congrArg (fun M => M.app a) f.nextGluing.descend_old) z
      change f.nextGluing.descend.app a ((X.nativeSkeletonStep n).app a z)=f.map.app a z at he
      rw [e] at he
      exact he.trans (f.old a z ha)
    · letI := epi
      have hy : y.val∈A.obj (op (SimplexCategory.mk (n+1))) := core_mem_of_epi A g y.val (eq ▸ ha)
      let z := stdSimplex.objEquiv.{u}.symm g
      have e : (X.nativeSkeletonTopChart y).app a z=x := by
        apply Subtype.ext
        change X.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm g)).op y.val=x.val
        rw [Equiv.apply_symm_apply]
        exact eq.symm
      have he := congrFun (congrArg (fun M => M.app a) (f.nextGluing.descend_chart y)) z
      change f.nextGluing.descend.app a ((X.nativeSkeletonTopChart y).app a z)=(f.nextChart y).app a z at he
      rw [e] at he
      change f.nextGluing.descend.app a x=(uA.app a ⟨x.val,ha⟩)
      rw [he]
      rw [nextChart,dif_pos hy]
      apply congrArg (uA.app a)
      apply Subtype.ext
      change X.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm g)).op y.val=x.val
      rw [Equiv.apply_symm_apply]
      exact eq.symm

theorem next_coherent [HasLiftingProperty (SSet.boundary.{u} (n+1)).ι p] :
    X.nativeSkeletonStep n≫(f.next square).map=f.map := f.nextGluing.descend_old

end RelativeSkeletalLift
end SSet
