import OrderedPrismTranspose
import RealizationUnitFaithfulSimplex
import SingularOrdinaryRelative

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath OrderedPrismMass
universe u

noncomputable def singularEvaluator {Y : TopCat.{u}} {X : SSet.{u}}
    (G : X ⟶ TopCat.toSSet.obj Y) : C(SSet.toTop.obj X,Y) :=
  ((sSetTopAdj.homEquiv X Y).symm G).hom

theorem singularEvaluator_chart {Y : TopCat.{u}} {X : SSet.{u}}
    (G : X ⟶ TopCat.toSSet.obj Y) {d : ℕ} (q : X.obj (op (mk d))) (z : (mk d).toTopObj) :
    singularEvaluator G (X.characteristicMapAt _ q z)=Y.toSSetObjEquiv _ (G.app _ q) z := by
  let F := (sSetTopAdj.homEquiv X Y).symm G
  have e : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map F=G := by
    exact (sSetTopAdj.homEquiv_unit X Y F).symm.trans (Equiv.apply_symm_apply _ _)
  have e' := congrFun (congrArg (fun g => g.app (op (mk d))) e) q
  let T := (sSetTopAdj.unit.app X).app (op (mk d)) q
  change (TopCat.toSSet.map F).app (op (mk d)) T=G.app _ q at e'
  rw [←e']
  change singularEvaluator G (X.characteristicMapAt _ q z) =
    F ((SSet.toTop.obj X).toSSetObjEquiv _ T z)
  rw [X.realizationUnit_characteristic d q]
  rfl

noncomputable def singularPrismRealization {Y : TopCat.{u}} {n : Nat}
    (G : Prism.{u} (mk n) ⟶ TopCat.toSSet.obj Y) :
    C(I×(mk n).toTopObj,Y) := (singularEvaluator G).comp (standardPrism.{u} n)

/-- Realizing then transposing an arbitrary native singular ordinary prism
preserves every literal simplex, not just its endpoint or homotopy class. -/
theorem singularOrdinaryPrism_realization {Y : TopCat.{u}} {n : Nat}
    (G : Prism.{u} (mk n) ⟶ TopCat.toSSet.obj Y) :
    singularOrdinaryPrism (singularPrismRealization G)=G := by
  apply NatTrans.ext; funext a p
  have ea : op (mk a.unop.len)=a := by simp
  generalize h : a.unop.len = d at ea
  subst a
  apply (Y.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  change (Y.toSSetObjEquiv _) ((Y.toSSetObjEquiv _).symm
    ((singularPrismRealization G).comp (geometricPrismCoordinate p))) z=_
  rw [Equiv.apply_symm_apply]
  change singularEvaluator G (standardPrism.{u} n (geometricPrismCoordinate p z))=_
  rw [standardPrism_coordinates,singularEvaluator_chart]

end SSet
