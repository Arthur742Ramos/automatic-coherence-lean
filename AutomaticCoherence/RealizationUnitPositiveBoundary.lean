module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.SingularPrismSideExact
public import AutomaticCoherence.RealizationUnitStrictBoundary
public import AutomaticCoherence.TopologicalRelativeApproximationSide
public import AutomaticCoherence.FatCompatibleNDRPairs
public import AutomaticCoherence.RelativeUnitApproximationInterface

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath
universe u

private noncomputable def cellChar {X : SSet.{u}} {n : ℕ} (T : X.obj (op (mk n))) :
    Δ[n] ⟶ X where
  app _ := ↾fun x => X.map (stdSimplex.objEquiv x).op T
  naturality a b f := by
    ext x
    change X.map (f.unop≫stdSimplex.objEquiv x).op T =
      X.map f (X.map _ T)
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

private theorem cellChar_of_map {X : SSet.{u}} {n : ℕ} (F : Δ[n] ⟶ X) :
    cellChar (F.app _ (stdSimplex.objEquiv.symm (𝟙 (mk n))))=F := by
  apply NatTrans.ext; funext a x
  let f := stdSimplex.objEquiv x
  let j := stdSimplex.objEquiv.{u}.symm (𝟙 (mk n))
  have H := ConcreteCategory.congr_hom (F.naturality f.op) j
  have J : (Δ[n] : SSet.{u}).map f.op j=x := by
    apply stdSimplex.objEquiv.injective
    change stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (f≫𝟙 _))=f
    rw [Equiv.apply_symm_apply,Category.comp_id]
  change F.app a ((Δ[n] : SSet.{u}).map f.op j)=X.map f.op (F.app _ j) at H
  rw [J] at H
  exact H.symm

private theorem b_ext {X : SSet.{u}} {m : ℕ}
    (a : X.obj (op (mk (m+1)))) (b : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (ha : ∀ i, X.map (δ i).op a=b.app _ (OrdinaryBoundaryData.facetID i)) :
    (SSet.boundary.{u} (m+1)).ι≫cellChar a=b := by
  apply NatTrans.ext; funext d p
  obtain ⟨i,g,e⟩ := boundary_has_facet p
  have cap : ((SSet.boundary.{u} (m+1)).toSSet).map g.op (OrdinaryBoundaryData.facetID i)=p := by
    apply Subtype.ext; apply stdSimplex.objEquiv.injective
    exact (Equiv.apply_symm_apply _ _).trans e
  have eq := ConcreteCategory.congr_hom (b.naturality g.op) (OrdinaryBoundaryData.facetID i)
  change b.app d (((SSet.boundary.{u} (m+1)).toSSet).map g.op (OrdinaryBoundaryData.facetID i))
    = X.map g.op (b.app _ (OrdinaryBoundaryData.facetID i)) at eq
  change X.map (stdSimplex.objEquiv p.val).op a=b.app d p
  rw [cap,←ha i] at eq
  rw [←e,op_comp,FunctorToTypes.map_comp_apply]
  exact eq.symm

theorem strict_side_of_geometric_relative_unit (X : SSet.{u}) (m : ℕ)
    (h : X.HasGeometricRelativeUnitApproximation m) :
    HasStrictSideExtensionAt (nnSSetTopAdj.unit.app X) (m+1) := by
  intro b H target h₀ h₁
  let Y := SSet.nnToTop.obj X
  let j := nnSSetTopAdj.unit.app X
  let T := target.app _ (stdSimplex.objEquiv.symm (𝟙 (mk (m+1))))
  let targetMap := Y.nnToSSetObjEquiv (op (mk (m+1))) T
  have tChar : singularCharacteristic T=target := cellChar_of_map target
  let S := realizeSingularBoundarySide H
  let idFacet (i : Fin (m+2)) := OrdinaryBoundaryData.facetID.{u} i
  let faces (i : Fin (m+2)) := b.app _ (idFacet i)
  have sideAt (i : Fin (m+2)) (t : Fin 2) (x : (mk m).toTopObj) :
      S ((if t=0 then 0 else 1),⟨toTopMap (δ i) x,⟨i,topFace_omitted i x⟩⟩)=
        Y.nnToSSetObjEquiv _ ((H≫eval _ t).app _ (idFacet i)) x := by
    let p := idFacet i
    have e : stdSimplex.objEquiv p.val=δ i := Equiv.apply_symm_apply _ _
    have r := realizeSingularBoundarySide_eval H p (if t=0 then 0 else 1) x
      (show toTopMap (stdSimplex.objEquiv p.val) x∈simplexCoordinateBoundary (m+1) from
        e ▸ ⟨i,topFace_omitted i x⟩)
    have r' : S ((if t=0 then 0 else 1),⟨toTopMap (δ i) x,⟨i,topFace_omitted i x⟩⟩) =
        singularPrismRealization (H.app _ p) ((if t=0 then 0 else 1),x) := by simpa only [e] using r
    exact r'.trans (singularPrismRealization_endpoint (H.app _ p) t x)
  have endAgreement (x : simplexCoordinateBoundary (m+1)) : S (1,x)=targetMap x.val := by
    obtain ⟨i,hi⟩ := x.property
    obtain ⟨z,hz⟩ := topFace_image i x.val hi
    have sub : (⟨toTopMap (δ i) z,⟨i,topFace_omitted i z⟩⟩ : simplexCoordinateBoundary (m+1))=x :=
      Subtype.ext hz
    have a := sideAt i 1 z
    have en : (1 : Fin 2) ≠ 0 := by decide
    simp only [en,if_false,sub,h₁,←tChar] at a
    have q : stdSimplex.objEquiv (idFacet i).val=δ i := Equiv.apply_symm_apply _ _
    change S (1,x)=Y.nnToSSetObjEquiv _
      ((TopCat.nnToSSet.obj Y).map (stdSimplex.objEquiv (idFacet i).val).op T) z at a
    rw [q] at a
    exact a.trans (congrArg targetMap hz)
  let P (N : C((mk (m+1)).toTopObj,Y)) :=
      ∃ a : X.obj (op (mk (m+1))), (∀ i, X.map (δ i).op a=faces i) ∧
        N=X.characteristicMapAt (mk (m+1)) a
  have approx (R : C((mk (m+1)).toTopObj,Y))
      (start : ∀ x : simplexCoordinateBoundary (m+1), R x.val=S (0,x)) :
      ∃ N, P N ∧ Nonempty (R.HomotopyRel N (simplexCoordinateBoundary (m+1))) := by
    let U := (Y.nnToSSetObjEquiv (op (mk (m+1)))).symm R
    have Ueq : Y.nnToSSetObjEquiv _ U=R := Equiv.apply_symm_apply _ _
    have aligned (i : Fin (m+2)) :
        (TopCat.nnToSSet.obj Y).map (δ i).op U=j.app _ (faces i) := by
      apply (Y.nnToSSetObjEquiv _).injective
      apply ContinuousMap.ext; intro x
      change Y.nnToSSetObjEquiv (op (mk (m+1))) U (toTopMap (δ i) x)=_
      rw [Ueq,start ⟨toTopMap (δ i) x,⟨i,topFace_omitted i x⟩⟩]
      have a := sideAt i 0 x
      simp only [ite_true,h₀] at a
      exact a
    obtain ⟨a,fa,rel⟩ := h U faces aligned
    refine ⟨X.characteristicMapAt (mk (m+1)) a,⟨a,fa,rfl⟩,?_⟩
    rwa [Ueq] at rel
  obtain ⟨N,⟨a,fa,eN⟩,V,e₀,e₁,eSide⟩ :=
    BoundaryNDR.strict_side_of_relative_approximation (FatCompatibleNDR.thinPair (m+1))
      targetMap S endAgreement P approx
  let W := mapOfCell _ (m+1) (singularOrdinaryPrism V)
  refine ⟨cellChar a,W,b_ext a b fa,singularPrism_boundary_of_realize_side H V eSide,?_,?_⟩
  · have e : W≫eval _ 0=singularCharacteristic (j.app _ a) := by
      apply singularOrdinaryPrism_eval
      intro x
      erw [if_pos rfl,e₀,eN,X.realizationUnit_characteristic]
    change W≫eval (TopCat.nnToSSet.obj Y) 0=cellChar a≫j
    rw [e]
    apply NatTrans.ext; funext d x
    exact (ConcreteCategory.congr_hom (j.naturality (stdSimplex.objEquiv x).op) a).symm
  · change W≫eval (TopCat.nnToSSet.obj Y) 1=target
    rw [←tChar]
    apply singularOrdinaryPrism_eval
    intro x
    change V (1,x)=_
    exact e₁ x

end SSet
