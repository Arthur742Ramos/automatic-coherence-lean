module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.OrdinaryPathObjectRelative

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

abbrev Time (a : SimplexCategory) := Fin (a.len+1) →o Fin 2

def timeMap {a b : SimplexCategoryᵒᵖ} (f : a⟶b) (t : Time a.unop) : Time b.unop :=
  t.comp f.unop.toOrderHom

/-- Native objectwise product with the ordered simplicial interval. -/
def cylinder (X : SSet.{u}) : SSet.{u} where
  obj a := X.obj a × ULift.{u} (Time a.unop)
  map f := ↾fun v => (X.map f v.1,ULift.up (timeMap f v.2.down))
  map_id a := by
    ext v : 3; apply Prod.ext
    · exact ConcreteCategory.congr_hom (X.map_id a) v.1
    · rfl
  map_comp f g := by
    ext v : 3; apply Prod.ext
    · exact ConcreteCategory.congr_hom (X.map_comp f g) v.1
    · rfl

def atTime (X : SSet.{u}) (t : Fin 2) : X⟶cylinder X where
  app a := ↾fun x => (x,ULift.up (timeConstant a.unop t))
  naturality _ _ _ := rfl

def cylinderProj (X : SSet.{u}) : cylinder X⟶X where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

def pathUncurry {X Y : SSet.{u}} (H : X⟶pathObject Y) : cylinder X⟶Y where
  app a := ↾fun v => (H.app a v.1).app a (prismPoint a.unop v.2.down)
  naturality a b f := by
    ext v : 3
    have eq := ConcreteCategory.congr_hom (H.naturality f) v.1
    change H.app b (X.map f v.1)=prismMap f.unop≫H.app a v.1 at eq
    change (H.app b (X.map f v.1)).app b (prismPoint b.unop (timeMap f v.2.down)) =
      Y.map f ((H.app a v.1).app a (prismPoint a.unop v.2.down))
    rw [eq]
    exact ConcreteCategory.congr_hom ((H.app a v.1).naturality f) (prismPoint a.unop v.2.down)

def pathCurry {X Y : SSet.{u}} (F : cylinder X⟶Y) : X⟶pathObject Y where
  app a := ↾fun x =>
    { app := fun b => ↾fun p => F.app b (X.map (projection (a:=b.unop) (b:=a.unop) p).op x,
        ULift.up (time (a:=b.unop) (b:=a.unop) p))
      naturality := by
        intro b c f
        ext p : 3
        let g := (projection (a:=b.unop) (b:=a.unop) p).op
        have e : (projection (a:=c.unop) (b:=a.unop) ((Prism.{u} a.unop).map f p)).op = g≫f := rfl
        change F.app c (X.map (projection (a:=c.unop) (b:=a.unop) ((Prism.{u} a.unop).map f p)).op x,_) = _
        rw [e,FunctorToTypes.map_comp_apply]
        exact ConcreteCategory.congr_hom (F.naturality f)
          ((X.map g x,ULift.up (time (a:=b.unop) (b:=a.unop) p)) : X.obj b × ULift.{u} (Time b.unop)) }
  naturality a b f := by
    ext x : 3; apply NatTrans.ext
    funext c
    ext p : 3
    let g := (projection (a:=c.unop) (b:=b.unop) p).op
    have e : (projection (a:=c.unop) (b:=a.unop) ((prismMap f.unop).app c p)).op=f≫g := rfl
    change F.app c (X.map g (X.map f x),_) =
      F.app c (X.map (projection (a:=c.unop) (b:=a.unop) ((prismMap f.unop).app c p)).op x,_)
    rw [e,FunctorToTypes.map_comp_apply]
    rfl

theorem atTime_uncurry {X Y : SSet.{u}} (H : X⟶pathObject Y) (t : Fin 2) :
    atTime X t≫pathUncurry H=H≫eval Y t := rfl

theorem curry_eval {X Y : SSet.{u}} (F : cylinder X⟶Y) (t : Fin 2) :
    pathCurry F≫eval Y t=atTime X t≫F := by
  apply NatTrans.ext; funext a; ext x : 3
  let p := prismPoint a.unop (timeConstant a.unop t)
  have e : (projection (a:=a.unop) (b:=a.unop) p).op=𝟙 a := rfl
  change F.app a (X.map (projection (a:=a.unop) (b:=a.unop) p).op x,
      ULift.up (time (a:=a.unop) (b:=a.unop) p))=F.app a (x,ULift.up (timeConstant a.unop t))
  rw [e,FunctorToTypes.map_id_apply]; rfl

theorem curry_uncurry {X Y : SSet.{u}} (H : X⟶pathObject Y) :
    pathCurry (pathUncurry H)=H := by
  apply NatTrans.ext; funext a; ext x : 3
  apply NatTrans.ext; funext b; ext p : 3
  let g := (projection (a:=b.unop) (b:=a.unop) p).op
  let t := prismPoint b.unop (time (a:=b.unop) (b:=a.unop) p)
  have q := ConcreteCategory.congr_hom (H.naturality g) x
  change H.app b (X.map g x)=prismMap g.unop≫H.app a x at q
  change (H.app b (X.map g x)).app b t=(H.app a x).app b p
  rw [q]
  have e : (prismMap g.unop).app b t=p := by
    apply ULift.ext; apply OrderHom.ext; funext k
    rfl
  change (H.app a x).app b ((prismMap g.unop).app b t)=_
  rw [e]

theorem uncurry_curry {X Y : SSet.{u}} (F : cylinder X⟶Y) :
    pathUncurry (pathCurry F)=F := by
  apply NatTrans.ext; funext a; ext v : 3
  let p := prismPoint a.unop v.2.down
  have e : (projection (a:=a.unop) (b:=a.unop) p).op=𝟙 a := rfl
  change F.app a (X.map (projection (a:=a.unop) (b:=a.unop) p).op v.1,
      ULift.up (time (a:=a.unop) (b:=a.unop) p))=F.app a v
  rw [e,FunctorToTypes.map_id_apply]; rfl

theorem curry_post {X Y Z : SSet.{u}} (F : cylinder X⟶Y) (p : Y⟶Z) :
    pathCurry (F≫p)=pathCurry F≫pathObjectMap p := rfl

theorem curry_const {X Y : SSet.{u}} (f : X⟶Y) :
    pathCurry (cylinderProj X≫f)=f≫constantPath Y := by
  apply NatTrans.ext; funext a; ext x : 3
  apply NatTrans.ext; funext b; ext p : 3
  let g := (projection (a:=b.unop) (b:=a.unop) p).op
  exact ConcreteCategory.congr_hom (f.naturality g) x

end SSet.OrdinaryKanMappingPath
