module

public import Mathlib
public import AutomaticCoherence.NativeTetraClassFatDiskClass
public import AutomaticCoherence.NativeSingularTriangleClassFullness
public import AutomaticCoherence.RelativeUnitApproximationInterface

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath
universe u

/-- A singular disk with four literal original native faces is
homotopic RELATIVE TO THE WHOLE STANDARD BOUNDARY to one actual
native Kan tetrahedron with precisely those original faces. -/
theorem singularUnit_tetrahedron_class_full (X : SSet.{u}) [SSet.KanComplex X]
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk 3)))
    (label : Fin 4 → X.obj (op (mk 2)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ N : X.obj (op (mk 3)), (∀ i, X.map (δ i).op N=label i) ∧
      Nonempty (((SSet.nnToTop.obj X).nnToSSetObjEquiv _ T).HomotopyRel
        (X.characteristicMapAt (mk 3) N) (simplexCoordinateBoundary 3)) := by
  obtain ⟨G,geom,⟨rel⟩⟩ := X.singularUnit_has_exact_fat_track_lift T label faces
  let shell := X.singularUnitBoundaryLift T label faces
  let F (i : Fin 4) : StdBlockSimplex.{u} 2 ⟶ X := standardCofaceToBoundary i ≫ shell
  have geom' (i : Fin 4) (p : (mk 2).toTopObj) :
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} 2 p) := by
    change G (toTopMap (δ i) p)=fatRealizationMap (F i)
      ((StdBlockSimplex.{u} 2).fatCharacteristic (stdBlockLabel (𝟙 _)) p)
    erw [geom,fatRealizationMap_chart]
    have app : (F i).app (op (mk 2)) (stdBlockLabel (𝟙 _)) = label i := by
      have coface_eval : (standardCofaceToBoundary.{u} i).app (op (mk 2)) (stdBlockLabel (𝟙 _)) =
          standardBoundaryFacet i := by
        apply Subtype.ext
        apply stdSimplex.objEquiv.injective
        exact Category.id_comp (δ i)
      change shell.app _ ((standardCofaceToBoundary.{u} i).app _ (stdBlockLabel (𝟙 _)))=_
      rw [coface_eval]
      exact X.singularUnitBoundaryLift_facet T label faces i
    rw [app]
  obtain ⟨N,eq,⟨h⟩⟩ := NativeDescendantPairs.fat_disk_class_full G F geom' shell (fun _ => rfl)
  let top := stdBlockLabel.{u} (𝟙 (mk 3))
  refine ⟨N.app _ top,?_,⟨(rel.trans h).cast rfl (realizedStandardMap_chart N)⟩⟩
  intro i
  have nat := ConcreteCategory.congr_hom (N.naturality (δ i).op) top
  have fac : (Δ[3] : SSet.{u}).map (δ i).op top=(standardBoundaryFacet i).val := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id (δ i)
  have edge := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op (mk 2))) (standardBoundaryFacet i)
  change N.app _ (standardBoundaryFacet i).val=shell.app _ (standardBoundaryFacet i) at edge
  change N.app _ ((Δ[3] : SSet.{u}).map (δ i).op top)=X.map (δ i).op (N.app _ top) at nat
  rw [←nat,fac,edge]
  exact X.singularUnitBoundaryLift_facet T label faces i

/-- The actual tetrahedron relative realization-unit lift as an exact
ordinary singular cylinder, retaining all four native faces and their
whole simplicial boundary over every restriction. -/
theorem relativeUnitApproximation_tetrahedra (X : SSet.{u}) [SSet.KanComplex X] :
    X.HasOrdinaryRelativeUnitApproximation 2 :=
  X.geometricRelativeUnitApproximation_to_ordinary 2 X.singularUnit_tetrahedron_class_full

end SSet
