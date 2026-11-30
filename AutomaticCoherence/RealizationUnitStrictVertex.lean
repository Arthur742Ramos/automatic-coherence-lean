module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.RealizationUnitStrictBoundary
public import AutomaticCoherence.RealizationUnitRelativeLow

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory
universe u

private def vertexCharacteristic {X : SSet.{u}} (a : X.obj (op (mk 0))) : Δ[0]⟶X where
  app c := ↾fun w => X.map (stdSimplex.objEquiv w).op a
  naturality c d f := by
    ext w
    change X.map (f.unop≫stdSimplex.objEquiv w).op a =
      X.map f (X.map (stdSimplex.objEquiv w).op a)
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

private theorem vertex_unit_natural (X : SSet.{u}) (a : X.obj (op (mk 0))) :
    vertexCharacteristic a≫nnSSetTopAdj.unit.app X=
      singularCharacteristic ((nnSSetTopAdj.unit.app X).app _ a) := by
  apply NatTrans.ext
  funext c
  ext w
  exact ConcreteCategory.congr_hom ((nnSSetTopAdj.unit.app X).naturality (stdSimplex.objEquiv w).op) a

private theorem singular_vertex_map_exact {Y : TopCat.{u}}
    (σ : Δ[0]⟶TopCat.nnToSSet.obj Y) :
    singularCharacteristic (σ.app (op (mk 0)) (stdSimplex.objEquiv.symm (𝟙 (mk 0))))=σ := by
  let I := stdSimplex.objEquiv.{u}.symm (𝟙 (mk 0))
  apply NatTrans.ext
  funext a
  ext w
  let f := stdSimplex.objEquiv w
  have e : (Δ[0] : SSet.{u}).map f.op I=w := by
    apply stdSimplex.objEquiv.injective
    change stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (f≫𝟙 _))=f
    rw [Equiv.apply_symm_apply,Category.comp_id]
  have eq := ConcreteCategory.congr_hom (σ.naturality f.op) I
  change σ.app a ((Δ[0] : SSet.{u}).map f.op I)=
    (TopCat.nnToSSet.obj Y).map f.op (σ.app (op (mk 0)) I) at eq
  rw [e] at eq
  exact eq.symm

private theorem ordinary_empty_boundary {Y : SSet.{u}}
    (a b : (SSet.boundary.{u} 0).toSSet⟶Y) : a=b := by
  apply NatTrans.ext
  funext c
  ext w
  exfalso
  have absent := w.property
  change ¬Function.Surjective (stdSimplex.objEquiv w.val).toOrderHom at absent
  apply absent
  intro i
  refine ⟨0,?_⟩
  apply Fin.ext
  have h := (stdSimplex.objEquiv w.val |>.toOrderHom 0).isLt
  change ((stdSimplex.objEquiv w.val).toOrderHom 0).val<1 at h
  have h' := i.isLt
  change i.val < 1 at h'
  omega

/-- Actual empty-boundary lifting criterion for the realization unit.
Every actual singular vertex is connected from a genuine unit vertex.
This does not assert that the unit is surjective on vertices. -/
theorem realizationUnit_strictSideExtensionAt_zero (X : SSet.{u}) :
    HasStrictSideExtensionAt (nnSSetTopAdj.unit.app X) 0 := by
  intro b H σ _ _
  let T := σ.app (op (mk 0)) (stdSimplex.objEquiv.symm (𝟙 (mk 0)))
  obtain ⟨a,W,h₀,h₁⟩ := X.realizationUnit_vertex_homotopy_lift T
  refine ⟨vertexCharacteristic a,W,ordinary_empty_boundary _ _,ordinary_empty_boundary _ _,?_,?_⟩
  · exact h₀.trans (vertex_unit_natural X a).symm
  · exact h₁.trans (singular_vertex_map_exact σ)

end SSet.OrdinaryKanMappingPath
