module

public import Mathlib
public import AutomaticCoherence.OrdinaryPathCylinder
public import AutomaticCoherence.NativeRealizedEdge
public import AutomaticCoherence.FatVariableBlockHomotopy

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath
universe u

noncomputable def intervalRead : C((mk 1).toTopObj,I) :=
  ⟨fun x => symm (toTopObjOneHomeo x),continuous_symm.comp toTopObjOneHomeo.continuous⟩

private theorem intervalRead_vertex (t : Fin 2) :
    intervalRead (toTopMap (SimplexCategory.const (mk 0) (mk 1) t)
      (default : (mk 0).toTopObj))=if t=0 then 0 else 1 := by
  open HigherLambdaModel.Lambda.ExtensionalKan in
  fin_cases t
  · have e : SimplexCategory.const (mk 0) (mk 1) (0 : Fin 2)=δ (1 : Fin 2) := by
      apply Hom.ext; apply OrderHom.ext; funext i
      have e : i=0 := by apply Fin.ext; change i.val=0; have h:=i.isLt; change i.val<1 at h; omega
      rw [e]; rfl
    change intervalRead (toTopMap (SimplexCategory.const (mk 0) (mk 1) (0 : Fin 2)) _) = 0
    rw [e,←edgeParameter_zero]
    change symm (toTopObjOneHomeo (toTopObjOneHomeo.symm (symm 0)))=0
    rw [Homeomorph.apply_symm_apply,symm_symm]
  · have e : SimplexCategory.const (mk 0) (mk 1) (1 : Fin 2)=δ (0 : Fin 2) := by
      apply Hom.ext; apply OrderHom.ext; funext i
      have e : i=0 := by apply Fin.ext; change i.val=0; have h:=i.isLt; change i.val<1 at h; omega
      rw [e]; rfl
    change intervalRead (toTopMap (SimplexCategory.const (mk 0) (mk 1) (1 : Fin 2)) _) = 1
    rw [e,←edgeParameter_one]
    change symm (toTopObjOneHomeo (toTopObjOneHomeo.symm (symm 1)))=1
    rw [Homeomorph.apply_symm_apply,symm_symm]

theorem intervalRead_constant (a : SimplexCategory) (t : Fin 2) (p : a.toTopObj) :
    intervalRead (toTopMap (SimplexCategory.const a (mk 1) t) p)=if t=0 then 0 else 1 := by
  let g := SimplexCategory.const a (mk 0) 0
  have e : g≫SimplexCategory.const (mk 0) (mk 1) t=SimplexCategory.const a (mk 1) t := rfl
  rw [←e,toTopMap_comp_point,show toTopMap g p=default from Subsingleton.elim _ _,
    intervalRead_vertex]

def timeOrdinal {a b : SimplexCategory} (p : (Prism.{u} b).obj (op a)) : a⟶mk 1 :=
  Hom.mk (time (a:=a) (b:=b) p)

noncomputable def geometricPrismCoordinate {n : Nat} {a : SimplexCategory}
    (p : (Prism.{u} (mk n)).obj (op a)) : C(a.toTopObj,I × (mk n).toTopObj) :=
  ⟨fun x => (intervalRead (toTopMap (timeOrdinal (a:=a) (b:=mk n) p) x),
      toTopMap (projection (a:=a) (b:=mk n) p) x),
    (intervalRead.continuous.comp (continuous_toTopMap _)).prodMk (continuous_toTopMap _)⟩

/-- A single genuine continuous homotopy parametrizes one ordinary
simplicial prism in the singular object. This works in every standard
simplex dimension and every domain simplicial degree. -/
noncomputable def singularOrdinaryPrism {Y : TopCat.{u}} {n : Nat}
    (H : C(I × (mk n).toTopObj,Y)) : Prism.{u} (mk n)⟶TopCat.nnToSSet.obj Y where
  app a := ↾fun p => (Y.nnToSSetObjEquiv a).symm (H.comp (geometricPrismCoordinate p))
  naturality a b f := by
    ext p
    apply (Y.nnToSSetObjEquiv b).injective
    apply ContinuousMap.ext; intro x
    change (Y.nnToSSetObjEquiv b) ((Y.nnToSSetObjEquiv b).symm
      (H.comp (geometricPrismCoordinate ((Prism.{u} (mk n)).map f p)))) x =
      ((Y.nnToSSetObjEquiv a) ((Y.nnToSSetObjEquiv a).symm
        (H.comp (geometricPrismCoordinate p)))) (toTopMap f.unop x)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change H (intervalRead (toTopMap (f.unop≫timeOrdinal (a:=a.unop) (b:=mk n) p) x),
      toTopMap (f.unop≫projection (a:=a.unop) (b:=mk n) p) x)=_
    rw [toTopMap_comp_point,toTopMap_comp_point]
    rfl

theorem singularOrdinaryPrism_end {Y : TopCat.{u}} {n : Nat}
    (H : C(I × (mk n).toTopObj,Y)) (t : Fin 2)
    (x : (mk n).toTopObj) :
    Y.nnToSSetObjEquiv (op (mk n)) ((singularOrdinaryPrism H).app _
      (prismPoint (mk n) (timeConstant (mk n) t))) x=H (if t=0 then 0 else 1,x) := by
  change (Y.nnToSSetObjEquiv _) ((Y.nnToSSetObjEquiv _).symm (H.comp
    (geometricPrismCoordinate (prismPoint (mk n) (timeConstant (mk n) t))))) x=_
  rw [Equiv.apply_symm_apply]
  change H (intervalRead (toTopMap (SimplexCategory.const (mk n) (mk 1) t) x),
      toTopMap (𝟙 (mk n)) x)=_
  rw [intervalRead_constant,toTopMap_id_point]

end SSet
