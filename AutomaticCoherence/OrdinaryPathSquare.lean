module

public import Mathlib
public import AutomaticCoherence.OrdinaryPathCylinder

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

def cylinderEnds (X : SSet.{u}) : (cylinder X).Subcomplex where
  obj a := {v | ∃ t : Fin 2, ∀ k, v.2.down k=t}
  map f p hp := by
    obtain ⟨t,h⟩ := hp
    exact ⟨t,fun i => h (f.unop.toOrderHom i)⟩

def endInCylinder (X : SSet.{u}) (t : Fin 2) : X⟶(cylinderEnds X).toSSet where
  app a := ↾fun x => ⟨(atTime X t).app a x,⟨t,fun _ => rfl⟩⟩
  naturality _ _ _ := rfl

def endIndex {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (p : (cylinderEnds X).toSSet.obj a) : Fin 2 :=
  p.val.2.down 0

theorem end_is_constant {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (p : (cylinderEnds X).toSSet.obj a) (k) :
    p.val.2.down k=endIndex p := by
  obtain ⟨t,h⟩ := p.property
  exact (h k).trans (h 0).symm

theorem end_coverage {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (p : (cylinderEnds X).toSSet.obj a) :
    (endInCylinder X (endIndex p)).app a p.val.1=p := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply ULift.ext; apply OrderHom.ext; funext k
    exact (end_is_constant p k).symm

theorem end_maps_ext {X Y : SSet.{u}} {f g : (cylinderEnds X).toSSet⟶Y}
    (e : ∀ t, endInCylinder X t≫f=endInCylinder X t≫g) : f=g := by
  apply NatTrans.ext; funext a; ext p
  have q : f.app a ((endInCylinder X (endIndex p)).app a p.val.1)=
      g.app a ((endInCylinder X (endIndex p)).app a p.val.1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e (endIndex p)) a) p.val.1
  rw [end_coverage] at q
  exact q

def glueSides {X Y : SSet.{u}} (S : Fin 2 → (X⟶Y)) : (cylinderEnds X).toSSet⟶Y where
  app a := ↾fun p => (S (endIndex p)).app a p.val.1
  naturality a b f := by
    ext p
    let q := (cylinderEnds X).toSSet.map f p
    have e : endIndex q=endIndex p := end_is_constant p (f.unop.toOrderHom 0)
    change (S (endIndex q)).app b (X.map f p.val.1)=Y.map f ((S (endIndex p)).app a p.val.1)
    rw [e]
    exact ConcreteCategory.congr_hom ((S (endIndex p)).naturality f) p.val.1

theorem glueSides_face {X Y : SSet.{u}} (S : Fin 2 → (X⟶Y)) (t : Fin 2) :
    endInCylinder X t≫glueSides S=S t := rfl

/-- An actual ordinary square with its lower face and the two side
faces prescribed, relative to the entire prescribed image square. -/
theorem pathSquare_fill_over {X K L : SSet.{u}} (p : K⟶L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (B : cylinder X⟶K) (S : Fin 2 → (X⟶pathObject K))
    (W : cylinder X⟶pathObject L)
    (corner : ∀ t, S t≫eval K 0=atTime X t≫B)
    (sides : ∀ t, S t≫pathObjectMap p=atTime X t≫W)
    (bottom : B≫p=W≫eval L 0) :
    ∃ F : cylinder X⟶pathObject K,
      F≫eval K 0=B ∧ F≫pathObjectMap p=W ∧ ∀ t, atTime X t≫F=S t := by
  let A := cylinderEnds X
  let U := glueSides S
  have oldstart : U≫eval K 0=A.ι≫B := by
    apply end_maps_ext; intro t
    rw [←Category.assoc,glueSides_face,←Category.assoc]
    exact corner t
  have oldover : U≫pathObjectMap p=A.ι≫W := by
    apply end_maps_ext; intro t
    rw [←Category.assoc,glueSides_face,←Category.assoc]
    exact sides t
  obtain ⟨F,h0,hS,hW⟩ := extend_path_on_subcomplex_over A p horns U B W oldstart oldover bottom
  refine ⟨F,hS,hW,fun t => ?_⟩
  have fac : atTime X t=endInCylinder X t≫A.ι := rfl
  rw [fac,Category.assoc,h0,glueSides_face]

theorem square_top_endpoint {X K : SSet.{u}} {F : cylinder X⟶pathObject K}
    {S : Fin 2 → (X⟶pathObject K)} (side : ∀ t, atTime X t≫F=S t) (t : Fin 2) :
    pathCurry (F≫eval K 1)≫eval K t=S t≫eval K 1 := by
  rw [curry_eval,←Category.assoc,side]

theorem uncurry_post {X K L : SSet.{u}} (H : X⟶pathObject K) (p : K⟶L) :
    pathUncurry (H≫pathObjectMap p)=pathUncurry H≫p := rfl

theorem uncurry_const {X Y : SSet.{u}} (f : X⟶Y) :
    pathUncurry (f≫constantPath Y)=cylinderProj X≫f := by
  rw [←curry_const,uncurry_curry]

/-- Native pointwise maximum of both interval coordinates. This is
an actual simplicial map, not reparameterization of geometric tracks. -/
def cylinderMax (X : SSet.{u}) : cylinder (cylinder X)⟶cylinder X where
  app _ := ↾fun q => (q.1.1,ULift.up ⟨fun k => max (q.1.2.down k) (q.2.down k),
    fun _ _ h => max_le_max (q.1.2.down.monotone h) (q.2.down.monotone h)⟩)
  naturality _ _ _ := rfl

theorem max_bottom (X : SSet.{u}) :
    atTime (cylinder X) 0≫cylinderMax X=𝟙 _ := by
  apply NatTrans.ext; funext a; ext q; apply Prod.ext
  · rfl
  · apply ULift.ext; apply OrderHom.ext; funext k
    change max (q.2.down k) 0=q.2.down k
    exact max_eq_left (Fin.zero_le _)

theorem max_top (X : SSet.{u}) :
    atTime (cylinder X) 1≫cylinderMax X=cylinderProj X≫atTime X 1 := by
  apply NatTrans.ext; funext a; ext q; apply Prod.ext
  · rfl
  · apply ULift.ext; apply OrderHom.ext; funext k
    change max (q.2.down k) 1=1
    exact max_eq_right (show q.2.down k≤1 from Fin.le_last _)

def cylinderMap {X Y : SSet.{u}} (f : X⟶Y) : cylinder X⟶cylinder Y where
  app a := ↾fun q => (f.app a q.1,q.2)
  naturality a b g := by
    ext q; apply Prod.ext
    · exact ConcreteCategory.congr_hom (f.naturality g) q.1
    · rfl

theorem curry_pre {X Y Z : SSet.{u}} (f : X⟶Y) (F : cylinder Y⟶Z) :
    pathCurry (cylinderMap f≫F)=f≫pathCurry F := by
  apply NatTrans.ext; funext a; ext x
  apply NatTrans.ext; funext b; ext q
  let g := (projection (a:=b.unop) (b:=a.unop) q).op
  have nat := ConcreteCategory.congr_hom (f.naturality g) x
  change f.app b (X.map g x)=Y.map g (f.app a x) at nat
  exact congrArg (fun y => F.app b (y,ULift.up (time (a:=b.unop) (b:=a.unop) q))) nat

theorem max_side_zero (X : SSet.{u}) :
    cylinderMap (atTime X 0)≫cylinderMax X=𝟙 _ := by
  apply NatTrans.ext; funext a; ext q; apply Prod.ext
  · rfl
  · apply ULift.ext; apply OrderHom.ext; funext k
    change max 0 (q.2.down k)=q.2.down k
    exact max_eq_right (Fin.zero_le _)

theorem max_side_one (X : SSet.{u}) :
    cylinderMap (atTime X 1)≫cylinderMax X=cylinderProj X≫atTime X 1 := by
  apply NatTrans.ext; funext a; ext q; apply Prod.ext
  · rfl
  · apply ULift.ext; apply OrderHom.ext; funext k
    change max 1 (q.2.down k)=1
    exact max_eq_left (show q.2.down k≤1 from Fin.le_last _)

end SSet.OrdinaryKanMappingPath
