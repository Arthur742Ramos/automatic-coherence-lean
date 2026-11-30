module

public import Mathlib
public import AutomaticCoherence.NativeSkeletonAttachments

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

theorem nextNativeSkeleton_core_any (X : SSet.{u}) {n : Nat} {a : SimplexCategory}
    (x : X.obj (op a)) (hi : x ∈ (X.nativeSkeleton (n+1)).obj (op a))
    (lo : x ∉ (X.nativeSkeleton n).obj (op a)) :
    ∃ (y : X.nonDegenerate (n+1)) (f : a ⟶ mk (n+1)),
      Epi f ∧ x=X.map f.op y.val ∧
      ∀ (z : X.nonDegenerate (n+1)) (g : a ⟶ mk (n+1)) [Epi g],
        x=X.map g.op z.val → y=z ∧ f=g := by
  induction a using SimplexCategory.rec
  exact X.nextNativeSkeleton_core x hi lo

/-- A cocone on the actual skeletal attaching maps. Each new
nondegenerate simplex has one standard simplex object, and its whole
simplicial boundary is attached to the previous skeleton. -/
structure NativeSkeletonGluing (X : SSet.{u}) (n : Nat) (Y : SSet.{u}) where
  old : (X.nativeSkeleton n).toSSet ⟶ Y
  chart : ∀ _ : X.nonDegenerate (n+1), StdBlockSimplex (n+1) ⟶ Y
  agree : ∀ y : X.nonDegenerate (n+1),
    (SSet.boundary.{u} (n+1)).ι ≫ chart y = X.nativeSkeletonAttach y ≫ old

namespace NativeSkeletonGluing
variable {X Y : SSet.{u}} {n : Nat} (B : NativeSkeletonGluing X n Y)

noncomputable def descendApp (a : SimplexCategoryᵒᵖ)
    (x : (X.nativeSkeleton (n+1)).toSSet.obj a) : Y.obj a := by
  classical
  exact if h : x.val∈(X.nativeSkeleton n).obj a then B.old.app a ⟨x.val,h⟩
    else
      let core := nextNativeSkeleton_core_any X x.val x.property h
      (B.chart core.choose).app a (stdSimplex.objEquiv.symm core.choose_spec.choose)

theorem descendApp_old {a : SimplexCategoryᵒᵖ}
    (x : (X.nativeSkeleton n).toSSet.obj a) :
    B.descendApp a ((X.nativeSkeletonStep n).app a x)=B.old.app a x := by
  classical
  have h : ((X.nativeSkeletonStep n).app a x).val ∈ (X.nativeSkeleton n).obj a := x.property
  unfold descendApp
  rw [dif_pos h]
  rfl

theorem descendApp_chart {a : SimplexCategoryᵒᵖ} (y : X.nonDegenerate (n+1))
    (z : (StdBlockSimplex.{u} (n+1)).obj a) :
    B.descendApp a ((X.nativeSkeletonTopChart y).app a z) = (B.chart y).app a z := by
  classical
  let f := stdSimplex.objEquiv z
  by_cases epi : Epi f
  · have hn : ((X.nativeSkeletonTopChart y).app a z).val ∉ (X.nativeSkeleton n).obj a :=
      fun m => ((boundary_map_mem_previous f y).mp m) epi
    unfold descendApp
    rw [dif_neg hn]
    let C := nextNativeSkeleton_core_any X (X.map f.op y.val)
      ((X.nativeSkeletonTopChart y).app a z).property hn
    change (B.chart C.choose).app a (stdSimplex.objEquiv.symm C.choose_spec.choose) = _
    letI : Epi f := epi
    have eq := C.choose_spec.choose_spec.2.2 y f rfl
    calc
      _ = (B.chart C.choose).app a z :=
        congrArg (fun g => (B.chart C.choose).app a (stdSimplex.objEquiv.symm g)) eq.2
      _ = _ := congrArg (fun w => (B.chart w).app a z) eq.1
  · have h : ((X.nativeSkeletonTopChart y).app a z).val ∈ (X.nativeSkeleton n).obj a :=
      (boundary_map_mem_previous f y).mpr epi
    unfold descendApp
    rw [dif_pos h]
    have hd : z∈(SSet.boundary.{u} (n+1)).obj a :=
      fun S => epi (epi_iff_surjective.mpr S)
    have H := ConcreteCategory.congr_hom (congrArg (fun G : (SSet.boundary.{u} (n+1)).toSSet ⟶ Y => G.app a)
      (B.agree y)) ⟨z,hd⟩
    exact H.symm

/-- The actual simplicial skeletal pushout map to any target. The
formula does not require an arbitrary choice of non-epi attachment,
which is handled by exact agreement on the boundary. -/
noncomputable def descend :
    (X.nativeSkeleton (n+1)).toSSet ⟶ Y where
  app a := ↾B.descendApp a
  naturality {a b} f := by
    ext x
    change B.descendApp b ((X.nativeSkeleton (n+1)).toSSet.map f x) =
      Y.map f (B.descendApp a x)
    by_cases h : x.val∈(X.nativeSkeleton n).obj a
    · let v : (X.nativeSkeleton n).toSSet.obj a := ⟨x.val,h⟩
      have e : (X.nativeSkeletonStep n).app a v=x := Subtype.ext rfl
      rw [←e,B.descendApp_old]
      have eq : (X.nativeSkeleton (n+1)).toSSet.map f ((X.nativeSkeletonStep n).app a v) =
        (X.nativeSkeletonStep n).app b ((X.nativeSkeleton n).toSSet.map f v) :=
        ConcreteCategory.congr_hom ((X.nativeSkeletonStep n).naturality f) v
      rw [eq,B.descendApp_old]
      exact ConcreteCategory.congr_hom (B.old.naturality f) v
    · obtain ⟨y,g,_,eg,_⟩ := nextNativeSkeleton_core_any X x.val x.property h
      let z : (StdBlockSimplex.{u} (n+1)).obj a := stdSimplex.objEquiv.symm g
      have e : (X.nativeSkeletonTopChart y).app a z=x := Subtype.ext eg.symm
      rw [←e,B.descendApp_chart]
      have eq : (X.nativeSkeleton (n+1)).toSSet.map f ((X.nativeSkeletonTopChart y).app a z) =
        (X.nativeSkeletonTopChart y).app b ((StdBlockSimplex.{u} (n+1)).map f z) :=
        (ConcreteCategory.congr_hom ((X.nativeSkeletonTopChart y).naturality f) z).symm
      rw [eq,B.descendApp_chart]
      exact ConcreteCategory.congr_hom ((B.chart y).naturality f) z

theorem descend_old : X.nativeSkeletonStep n ≫ B.descend = B.old := by
  apply NatTrans.ext
  funext a
  ext x
  exact B.descendApp_old x

theorem descend_chart (y : X.nonDegenerate (n+1)) :
    X.nativeSkeletonTopChart y ≫ B.descend = B.chart y := by
  apply NatTrans.ext
  funext a
  ext z
  exact B.descendApp_chart y z

/-- Uniqueness for the actual attaching family, so this genuinely
characterizes a simplicial pushout and not just existence of a map. -/
theorem descend_unique (g : (X.nativeSkeleton (n+1)).toSSet ⟶ Y)
    (old : X.nativeSkeletonStep n ≫ g=B.old)
    (chart : ∀ y, X.nativeSkeletonTopChart y ≫ g=B.chart y) :
    g=B.descend := by
  apply NatTrans.ext
  funext a
  ext x
  by_cases h : x.val∈(X.nativeSkeleton n).obj a
  · let v : (X.nativeSkeleton n).toSSet.obj a := ⟨x.val,h⟩
    have e : (X.nativeSkeletonStep n).app a v=x := Subtype.ext rfl
    rw [←e]
    have H := ConcreteCategory.congr_hom (congrArg (fun f : (X.nativeSkeleton n).toSSet ⟶ Y => f.app a) old) v
    exact H.trans (B.descendApp_old v).symm
  · obtain ⟨y,g',_,eg,_⟩ := nextNativeSkeleton_core_any X x.val x.property h
    let z : (StdBlockSimplex.{u} (n+1)).obj a := stdSimplex.objEquiv.symm g'
    have e : (X.nativeSkeletonTopChart y).app a z=x := Subtype.ext eg.symm
    rw [←e]
    have H := ConcreteCategory.congr_hom (congrArg (fun f : StdBlockSimplex (n+1) ⟶ Y => f.app a) (chart y)) z
    exact H.trans (B.descendApp_chart y z).symm

end NativeSkeletonGluing
end SSet
