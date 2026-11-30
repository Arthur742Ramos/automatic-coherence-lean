module

public import Mathlib
public import AutomaticCoherence.SingularPrismSideTransport
public import AutomaticCoherence.OrdinaryBoundaryGluing

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath
universe u

theorem singularPrism_boundary_of_realize_side {Y : TopCat.{u}} {m : ℕ}
    (H : (SSet.boundary.{u} (m+1)).toSSet ⟶ pathObject (TopCat.nnToSSet.obj Y))
    (V : C(I×(mk (m+1)).toTopObj,Y))
    (matchSide : ∀ (s : I) (x : simplexCoordinateBoundary (m+1)),
      V (s,x.val)=realizeSingularBoundarySide H (s,x)) :
    (SSet.boundary.{u} (m+1)).ι ≫ mapOfCell _ (m+1) (singularOrdinaryPrism V)=H := by
  apply NatTrans.ext; funext a; ext b
  apply NatTrans.ext; funext c; ext q
  apply (Y.nnToSSetObjEquiv c).injective
  apply ContinuousMap.ext; intro z
  let f := stdSimplex.objEquiv b.val
  have e (x : a.unop.toTopObj) : toTopMap f x ∈ simplexCoordinateBoundary (m+1) := by
    obtain ⟨i,g,hg⟩ := boundary_has_facet b
    change g≫δ i=f at hg
    rw [←hg,toTopMap_comp_point]
    exact ⟨i,topFace_omitted i _⟩
  have ea : op (mk a.unop.len)=a := by simp
  generalize h : a.unop.len = d at ea
  subst a
  let coords := geometricPrismCoordinate q z
  have E := realizeSingularBoundarySide_eval H b coords.1 coords.2 (e coords.2)
  have Q := singularOrdinaryPrism_realization (H.app _ b)
  have Eq := ConcreteCategory.congr_hom (NatTrans.congr_app Q c) q
  have R := congrArg (fun l => (Y.nnToSSetObjEquiv c l) z) Eq
  change (Y.nnToSSetObjEquiv _) ((Y.nnToSSetObjEquiv _).symm
    (V.comp (geometricPrismCoordinate ((prismMap f).app c q)))) z=_
  rw [Equiv.apply_symm_apply]
  change V (coords.1,toTopMap ((projection (a:=c.unop) (b:=mk d) q)≫f) z)=_
  rw [toTopMap_comp_point]
  change V (coords.1,toTopMap f coords.2)=_
  rw [matchSide coords.1 ⟨toTopMap f coords.2,e coords.2⟩, E]
  have R' := R
  change (Y.nnToSSetObjEquiv c) ((Y.nnToSSetObjEquiv c).symm
    ((singularPrismRealization (H.app _ b)).comp (geometricPrismCoordinate q))) z = _ at R'
  rwa [Equiv.apply_symm_apply] at R'

end SSet
