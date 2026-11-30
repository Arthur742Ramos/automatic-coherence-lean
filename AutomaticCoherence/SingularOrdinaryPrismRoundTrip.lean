module

public import Mathlib
public import AutomaticCoherence.OrderedPrismTranspose
public import AutomaticCoherence.RealizationUnitFaithfulSimplex
public import AutomaticCoherence.SingularOrdinaryRelative

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath OrderedPrismMass
universe u

noncomputable def singularEvaluator {Y : TopCat.{u}} {X : SSet.{u}}
    (G : X ⟶ TopCat.nnToSSet.obj Y) : C(SSet.nnToTop.obj X,Y) :=
  ((nnSSetTopAdj.homEquiv X Y).symm G).hom

theorem singularEvaluator_chart {Y : TopCat.{u}} {X : SSet.{u}}
    (G : X ⟶ TopCat.nnToSSet.obj Y) {d : ℕ} (q : X.obj (op (mk d))) (z : (mk d).toTopObj) :
    singularEvaluator G (X.characteristicMapAt _ q z)=Y.nnToSSetObjEquiv _ (G.app _ q) z := by
  let F := (nnSSetTopAdj.homEquiv X Y).symm G
  have e : nnSSetTopAdj.unit.app X ≫ TopCat.nnToSSet.map F=G := by
    exact (nnSSetTopAdj.homEquiv_unit X Y F).symm.trans (Equiv.apply_symm_apply _ _)
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op (mk d))) q
  let T := (nnSSetTopAdj.unit.app X).app (op (mk d)) q
  change (TopCat.nnToSSet.map F).app (op (mk d)) T=G.app _ q at e'
  rw [←e']
  change singularEvaluator G (X.characteristicMapAt _ q z) =
    F ((SSet.nnToTop.obj X).nnToSSetObjEquiv _ T z)
  rw [X.realizationUnit_characteristic d q]
  rfl

noncomputable def singularPrismRealization {Y : TopCat.{u}} {n : Nat}
    (G : Prism.{u} (mk n) ⟶ TopCat.nnToSSet.obj Y) :
    C(I×(mk n).toTopObj,Y) := (singularEvaluator G).comp (standardPrism.{u} n)

/-- Realizing then transposing an arbitrary native singular ordinary prism
preserves every literal simplex, not just its endpoint or homotopy class. -/
theorem singularOrdinaryPrism_realization {Y : TopCat.{u}} {n : Nat}
    (G : Prism.{u} (mk n) ⟶ TopCat.nnToSSet.obj Y) :
    singularOrdinaryPrism (singularPrismRealization G)=G := by
  apply NatTrans.ext; funext a; ext p : 3
  have ea : op (mk a.unop.len)=a := by simp
  generalize h : a.unop.len = d at ea
  subst a
  apply (Y.nnToSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  change (Y.nnToSSetObjEquiv _) ((Y.nnToSSetObjEquiv _).symm
    ((singularPrismRealization G).comp (geometricPrismCoordinate p))) z=_
  rw [Equiv.apply_symm_apply]
  change singularEvaluator G (standardPrism.{u} n (geometricPrismCoordinate p z))=_
  rw [standardPrism_coordinates,singularEvaluator_chart]
  rfl

end SSet
