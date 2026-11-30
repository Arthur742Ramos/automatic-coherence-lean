module

public import Mathlib
public import AutomaticCoherence.SingularPrismSideRealization

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath OrderedPrismMass
universe u

noncomputable def realizeSingularBoundarySide {Y : TopCat.{u}} {m : ℕ}
    (H : (SSet.boundary.{u} (m+1)).toSSet ⟶ pathObject (TopCat.nnToSSet.obj Y)) :
    C(I×simplexCoordinateBoundary (m+1),Y) :=
  (singularEvaluator (ordinaryPrismSideToCylinder (m+1) ≫ pathUncurry H)).comp
    (standardPrismSide m)

private def toSide {m : ℕ} {a : SimplexCategory}
    (b : (SSet.boundary.{u} (m+1)).toSSet.obj (op a)) :
    Prism.{u} a ⟶ (ordinaryPrismSide.{u} (m+1)).toSSet where
  app c := ↾fun p => ⟨(prismMap (stdSimplex.objEquiv b.val)).app c p,by
    have hb := b.property
    change ¬ Function.Surjective (stdSimplex.objEquiv b.val).toOrderHom at hb
    intro surj
    exact hb (fun y => let ⟨i,e⟩ := surj y; ⟨(p.down i).1,e⟩)⟩
  naturality a c f := by
    ext p
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((prismMap (stdSimplex.objEquiv b.val)).naturality f) p

private theorem toSide_uncurry {Y : SSet.{u}} {m : ℕ} {a : SimplexCategory}
    (H : (SSet.boundary.{u} (m+1)).toSSet ⟶ pathObject Y)
    (b : (SSet.boundary.{u} (m+1)).toSSet.obj (op a)) :
    toSide b ≫ ordinaryPrismSideToCylinder (m+1) ≫ pathUncurry H=H.app _ b := by
  apply NatTrans.ext; funext c p
  let g := projection (a:=c.unop) (b:=a) p
  let t := prismPoint c.unop (time (a:=c.unop) (b:=a) p)
  have Hb := ConcreteCategory.congr_hom (H.naturality g.op) b
  change H.app c (((SSet.boundary.{u} (m+1)).toSSet).map g.op b)
    = prismMap g ≫ H.app _ b at Hb
  have E : markedLabel ((prismMap (stdSimplex.objEquiv b.val)).app c p)
      ((toSide b).app c p).property = ((SSet.boundary.{u} (m+1)).toSSet).map g.op b := by
    apply Subtype.ext; apply stdSimplex.objEquiv.injective
    change stdSimplex.objEquiv (projectedLabel ((prismMap (stdSimplex.objEquiv b.val)).app c p)) =
      g ≫ stdSimplex.objEquiv b.val
    rw [projectedLabel,Equiv.apply_symm_apply]
    rfl
  change (H.app c (markedLabel ((prismMap (stdSimplex.objEquiv b.val)).app c p)
    ((toSide b).app c p).property)).app c t=(H.app _ b).app c p
  rw [E,Hb]
  rfl

theorem realizeSingularBoundarySide_eval {Y : TopCat.{u}} {m d : ℕ}
    (H : (SSet.boundary.{u} (m+1)).toSSet ⟶ pathObject (TopCat.nnToSSet.obj Y))
    (b : (SSet.boundary.{u} (m+1)).toSSet.obj (op (mk d))) (t : I) (x : (mk d).toTopObj)
    (hx : toTopMap (stdSimplex.objEquiv b.val) x ∈ simplexCoordinateBoundary (m+1)) :
    realizeSingularBoundarySide H (t,⟨toTopMap (stdSimplex.objEquiv b.val) x,hx⟩) =
      singularPrismRealization (H.app _ b) (t,x) := by
  let f := stdSimplex.objEquiv b.val
  let Q := ordinaryPrismSideToCylinder.{u} (m+1) ≫ pathUncurry H
  let P := standardPrism.{u} d (t,x)
  have e : standardPrismSide.{u} m (t,⟨toTopMap f x,hx⟩)=SSet.nnToTop.map (toSide b) P := by
    apply (ordinaryPrismSide.{u} (m+1)).realization_injective
    rw [standardPrismSide_inclusion]
    have comp : toSide b ≫ (ordinaryPrismSide.{u} (m+1)).ι=prismMap f := rfl
    have e' := DFunLike.congr_fun (congrArg (fun q => (SSet.nnToTop.map q).hom) comp) P
    simp only [Functor.map_comp] at e'
    change SSet.nnToTop.map (ordinaryPrismSide.{u} (m+1)).ι (SSet.nnToTop.map (toSide b) P) =
      SSet.nnToTop.map (prismMap f) P at e'
    rw [e']
    have N := standardPrism_natural.{u} (n:=d) (m:=m+1) f.toOrderHom (t,x)
    exact N.symm
  change singularEvaluator Q (standardPrismSide.{u} m (t,⟨toTopMap f x,hx⟩)) =
    singularEvaluator (H.app _ b) P
  rw [e]
  obtain ⟨k,q,y,eq⟩ := (Prism.{u} (mk d)).exists_characteristic_preimage P
  erw [←eq,characteristicMapAt_map,singularEvaluator_chart,singularEvaluator_chart]
  have hh := ConcreteCategory.congr_hom (NatTrans.congr_app (toSide_uncurry H b) (op (mk k))) q
  exact congrArg (fun c => (Y.nnToSSetObjEquiv _ c) y) hh

theorem singularPrismRealization_endpoint {Y : TopCat.{u}} {d : ℕ}
    (G : Prism.{u} (mk d) ⟶ TopCat.nnToSSet.obj Y) (t : Fin 2) (x : (mk d).toTopObj) :
    singularPrismRealization G ((if t=0 then 0 else 1),x)=
      Y.nnToSSetObjEquiv _ ((eval _ t).app (op (mk d)) G) x := by
  change singularEvaluator G (standardPrism.{u} d ((if t=0 then 0 else 1),x))=_
  rw [standardPrism_end]
  exact singularEvaluator_chart G (prismPoint (mk d) (timeConstant (mk d) t)) x

end SSet
