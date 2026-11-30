module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.SingularOrdinaryPrism
public import AutomaticCoherence.OrdinaryBoundaryFacets
public import AutomaticCoherence.SingularUnitBoundaryLift

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath
universe u

noncomputable def singularCharacteristic {Y : TopCat.{u}} {n : Nat}
    (T : (TopCat.nnToSSet.obj Y).obj (op (mk n))) : Δ[n]⟶TopCat.nnToSSet.obj Y where
  app _ := ↾fun x => (TopCat.nnToSSet.obj Y).map (stdSimplex.objEquiv x).op T
  naturality a b f := by
    ext x
    change (TopCat.nnToSSet.obj Y).map (f.unop≫stdSimplex.objEquiv x).op T =
      (TopCat.nnToSSet.obj Y).map f ((TopCat.nnToSSet.obj Y).map _ T)
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

theorem singularOrdinaryPrism_eval {Y : TopCat.{u}} {n : Nat}
    (H : C(I × (mk n).toTopObj,Y)) (t : Fin 2)
    {T : (TopCat.nnToSSet.obj Y).obj (op (mk n))}
    (eq : ∀ x, H (if t=0 then 0 else 1,x)=Y.nnToSSetObjEquiv _ T x) :
    mapOfCell _ n (singularOrdinaryPrism H)≫eval _ t=singularCharacteristic T := by
  apply NatTrans.ext; funext a; ext p
  apply (Y.nnToSSetObjEquiv a).injective
  apply ContinuousMap.ext; intro x
  let f := stdSimplex.objEquiv p
  let q := (prismMap f).app a (prismPoint a.unop (timeConstant a.unop t))
  change (Y.nnToSSetObjEquiv a) ((Y.nnToSSetObjEquiv a).symm
    (H.comp (geometricPrismCoordinate q))) x = (Y.nnToSSetObjEquiv _) T (toTopMap f x)
  rw [Equiv.apply_symm_apply]
  change H (intervalRead (toTopMap (SimplexCategory.const a.unop (mk 1) t) x), toTopMap f x)=_
  rw [intervalRead_constant,eq]

theorem singularOrdinaryPrism_boundary_const {Y : TopCat.{u}} {m : Nat}
    (H : C(I × (mk (m+1)).toTopObj,Y))
    (T : (TopCat.nnToSSet.obj Y).obj (op (mk (m+1))))
    (h : ∀ s x, x∈simplexCoordinateBoundary (m+1) → H (s,x)=Y.nnToSSetObjEquiv _ T x) :
    (SSet.boundary.{u} (m+1)).ι≫mapOfCell _ (m+1) (singularOrdinaryPrism H) =
      (SSet.boundary.{u} (m+1)).ι≫singularCharacteristic T≫constantPath _ := by
  apply NatTrans.ext; funext a; ext p
  apply NatTrans.ext; funext b; ext q
  apply (Y.nnToSSetObjEquiv b).injective
  apply ContinuousMap.ext; intro z
  let f := stdSimplex.objEquiv p.val
  let f' := projection (a:=b.unop) (b:=a.unop) q
  let q' := (prismMap f).app b q
  change (Y.nnToSSetObjEquiv b) ((Y.nnToSSetObjEquiv b).symm
    (H.comp (geometricPrismCoordinate q'))) z =
    (Y.nnToSSetObjEquiv _) T (toTopMap f (toTopMap f' z))
  rw [Equiv.apply_symm_apply]
  change H (intervalRead (toTopMap (timeOrdinal (a:=b.unop) (b:=mk (m+1)) q') z),
    toTopMap (f'≫f) z)=_
  rw [toTopMap_comp_point]
  apply h
  obtain ⟨i,g,e⟩ := boundary_has_facet p
  change g≫δ i=f at e
  rw [←e,toTopMap_comp_point]
  exact ⟨i,topFace_omitted i (toTopMap g (toTopMap f' z))⟩

/-- Convert actual geometric endpoint-fixed continuous homotopy of
two standard singular simplices to an ordinary simplicial homotopy
fixed on the entire standard simplicial boundary (all degeneracies
and all restriction dimensions, not just pointwise geometric slices). -/
theorem singularOrdinaryHomotopyRel {Y : TopCat.{u}} {m : Nat}
    (T U : (TopCat.nnToSSet.obj Y).obj (op (mk (m+1))))
    (H : ((Y.nnToSSetObjEquiv _) T).HomotopyRel ((Y.nnToSSetObjEquiv _) U)
       (simplexCoordinateBoundary (m+1))) :
    ∃ F : Δ[m+1]⟶pathObject (TopCat.nnToSSet.obj Y),
      F≫eval _ 0=singularCharacteristic T ∧ F≫eval _ 1=singularCharacteristic U ∧
      (SSet.boundary.{u} (m+1)).ι≫F=
      (SSet.boundary.{u} (m+1)).ι≫singularCharacteristic T≫constantPath _ := by
  let h : C(I × (mk (m+1)).toTopObj,Y) := H.toHomotopy.toContinuousMap
  refine ⟨mapOfCell _ (m+1) (singularOrdinaryPrism h),?_,?_,?_⟩
  · apply singularOrdinaryPrism_eval (t:=0)
    intro x
    exact H.apply_zero x
  · apply singularOrdinaryPrism_eval (t:=1)
    intro x
    exact H.apply_one x
  · apply singularOrdinaryPrism_boundary_const
    intro s x hx
    exact H.prop' s x hx

end SSet
