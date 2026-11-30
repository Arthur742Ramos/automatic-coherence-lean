module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.NativeSkeletalRelativeLift

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory
universe u

def zeroTo (a : SimplexCategory) : a⟶mk 0 := SimplexCategory.const a (mk 0) 0

theorem zeroTo_unique {a : SimplexCategory} (f : a⟶mk 0) : f=zeroTo a := by
  apply Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  have h := (f.toOrderHom i).isLt
  have h' := ((zeroTo a).toOrderHom i).isLt
  change (f.toOrderHom i).val < 1 at h
  change ((zeroTo a).toOrderHom i).val < 1 at h'
  omega

def zeroCore {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : (X.nativeSkeleton 0).toSSet.obj a) :
    X.obj (op (mk 0)) := X.map (SimplexCategory.const (mk 0) a.unop 0).op x.val

theorem zeroCore_of {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : (X.nativeSkeleton 0).toSSet.obj a)
    (y : X.obj (op (mk 0))) (e : X.map (zeroTo a.unop).op y=x.val) : zeroCore x=y := by
  unfold zeroCore; rw [←e,←FunctorToTypes.map_comp_apply,←op_comp]
  have H : SimplexCategory.const (mk 0) a.unop 0≫zeroTo a.unop=𝟙 (mk 0) :=
    (zeroTo_unique _).trans (zeroTo_unique _).symm
  rw [H,op_id,FunctorToTypes.map_id_apply]

theorem zeroCore_eq {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : (X.nativeSkeleton 0).toSSet.obj a) :
    X.map (zeroTo a.unop).op (zeroCore x)=x.val := by
  obtain ⟨k,hn,f,y,e⟩ := x.property
  have e0 : k=0 := Nat.le_zero.mp hn
  subst k
  rw [zeroTo_unique f] at e
  rw [zeroCore_of x y e,e]

theorem zeroCore_natural {X : SSet.{u}} {a b : SimplexCategoryᵒᵖ} (f : a⟶b)
    (x : (X.nativeSkeleton 0).toSSet.obj a) :
    zeroCore ((X.nativeSkeleton 0).toSSet.map f x)=zeroCore x := by
  apply zeroCore_of
  change X.map (zeroTo b.unop).op (zeroCore x)=X.map f x.val
  conv_rhs => rw [←zeroCore_eq x]
  have e : (zeroTo b.unop).op=(zeroTo a.unop).op≫f := by
    change _=(f.unop≫zeroTo a.unop).op
    rw [zeroTo_unique (f.unop≫zeroTo a.unop)]
  rw [e,FunctorToTypes.map_comp_apply]

theorem vertex_surj_of_boundary_zero {K L : SSet.{u}} (p : K⟶L)
    [HasLiftingProperty (SSet.boundary.{u} 0).ι p] :
    Function.Surjective (p.app (op (mk 0))) := by
  intro y
  have absent (a : SimplexCategoryᵒᵖ) (x : (SSet.boundary.{u} 0).toSSet.obj a) : False := by
    apply x.property
    intro I
    refine ⟨0,?_⟩
    apply Fin.ext
    have h := ((stdSimplex.objEquiv x.val).toOrderHom 0).isLt
    have l := I.isLt
    change ((stdSimplex.objEquiv x.val).toOrderHom 0).val=I.val
    change ((stdSimplex.objEquiv x.val).toOrderHom 0).val<1 at h
    omega
  let u0 : (SSet.boundary.{u} 0).toSSet⟶K :=
    { app := fun a => ↾fun x => False.elim (absent a x), naturality := by
        intro a b f; ext x; exact False.elim (absent a x) }
  let v0 : StdBlockSimplex 0⟶L :=
    { app := fun a => ↾fun x => L.map (stdSimplex.objEquiv x).op y
      naturality := by
        intro a b f; ext x
        change L.map (f.unop≫stdSimplex.objEquiv x).op y=L.map f (L.map _ y)
        rw [op_comp,FunctorToTypes.map_comp_apply]; rfl }
  let sq : CommSq u0 (SSet.boundary.{u} 0).ι p v0 := ⟨by
    apply NatTrans.ext
    funext a
    ext x
    exact False.elim (absent a x)⟩
  let id := stdSimplex.objEquiv.{u}.symm (𝟙 (mk 0))
  refine ⟨sq.lift.app _ id,?_⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op (mk 0))) id
  change p.app _ (sq.lift.app _ id)=L.map (stdSimplex.objEquiv id).op y at e
  have ee : stdSimplex.objEquiv id=𝟙 (mk 0) := Equiv.apply_symm_apply _ _
  rw [ee] at e
  exact e.trans (ConcreteCategory.congr_hom (L.map_id (op (mk 0))) y)

/-- The relative skeletal lift at dimension zero, keeping all old
vertices and their degeneracies while lifting the new ones. -/
noncomputable def RelativeSkeletalLift.zero {X K L : SSet.{u}} {A : X.Subcomplex}
    {p : K⟶L} {uA : A.toSSet⟶K} {v : X⟶L} (sq : CommSq uA A.ι p v)
    [HasLiftingProperty (SSet.boundary.{u} 0).ι p] : RelativeSkeletalLift p uA v 0 := by
  classical
  let atVertex : X.obj (op (SimplexCategory.mk 0)) → K.obj (op (SimplexCategory.mk 0)) := fun y =>
    if h : y∈ A.obj _ then uA.app _ ⟨y,h⟩ else (vertex_surj_of_boundary_zero p (v.app _ y)).choose
  have chain y : p.app _ (atVertex y)=v.app _ y := by
    unfold atVertex
    split
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) ⟨y,by assumption⟩
    · exact (vertex_surj_of_boundary_zero p (v.app _ y)).choose_spec
  let map₀ : (X.nativeSkeleton 0).toSSet⟶K :=
    { app := fun a => ↾fun x => K.map (zeroTo a.unop).op (atVertex (zeroCore x))
      naturality := by
        intro a b f; ext x
        change K.map (zeroTo b.unop).op (atVertex (zeroCore ((X.nativeSkeleton 0).toSSet.map f x))) =
          K.map f (K.map (zeroTo a.unop).op (atVertex (zeroCore x)))
        have e : (zeroTo b.unop).op=(zeroTo a.unop).op≫f := by
          change _=(f.unop≫zeroTo a.unop).op
          rw [zeroTo_unique (f.unop≫zeroTo a.unop)]
        rw [zeroCore_natural,e,FunctorToTypes.map_comp_apply] }
  refine ⟨map₀,?_,?_⟩
  · apply NatTrans.ext
    funext a
    ext x
    change p.app a (K.map (zeroTo a.unop).op (atVertex (zeroCore x)))=v.app a x.val
    have pp := ConcreteCategory.congr_hom (p.naturality (zeroTo a.unop).op) (atVertex (zeroCore x))
    change p.app a (K.map (zeroTo a.unop).op (atVertex (zeroCore x)))=
      L.map (zeroTo a.unop).op (p.app _ (atVertex (zeroCore x))) at pp
    rw [pp]
    change L.map (zeroTo a.unop).op (p.app _ (atVertex (zeroCore x)))=v.app a x.val
    have vv := ConcreteCategory.congr_hom (v.naturality (zeroTo a.unop).op) (zeroCore x)
    change v.app a (X.map (zeroTo a.unop).op (zeroCore x))=
      L.map (zeroTo a.unop).op (v.app _ (zeroCore x)) at vv
    rw [chain,←vv]
    change v.app a (X.map (zeroTo a.unop).op (zeroCore x))=v.app a x.val
    rw [zeroCore_eq]
  · intro a x hx
    have hc : zeroCore x∈A.obj (op (SimplexCategory.mk 0)) := A.map (SimplexCategory.const (SimplexCategory.mk 0) a.unop 0).op hx
    change K.map (zeroTo a.unop).op (atVertex (zeroCore x))=uA.app a ⟨x.val,hx⟩
    have uu := ConcreteCategory.congr_hom (uA.naturality (zeroTo a.unop).op) ⟨zeroCore x,hc⟩
    change uA.app a (A.toSSet.map (zeroTo a.unop).op ⟨zeroCore x,hc⟩)=
      K.map (zeroTo a.unop).op (uA.app _ ⟨zeroCore x,hc⟩) at uu
    rw [show atVertex (zeroCore x)=uA.app _ ⟨zeroCore x,hc⟩ from dif_pos hc,←uu]
    apply congrArg (uA.app a)
    apply Subtype.ext
    exact zeroCore_eq x

end SSet
