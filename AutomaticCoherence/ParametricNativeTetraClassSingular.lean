module

public import Mathlib
public import AutomaticCoherence.ParametricNativeTetraClassFatDiskClass
public import AutomaticCoherence.NativeSingularTriangleClassFullness
public import AutomaticCoherence.RelativeUnitApproximationInterface

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath
universe u

/-- A singular disk with all literal original native faces is
homotopic RELATIVE TO THE WHOLE STANDARD BOUNDARY to one actual
native Kan simplex with precisely those original faces. -/
theorem singularUnit_simplex_class_full (X : SSet.{u}) [SSet.KanComplex X] (m : Nat)
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ N : X.obj (op (mk (m+1))), (∀ i, X.map (δ i).op N=label i) ∧
      Nonempty (((SSet.nnToTop.obj X).nnToSSetObjEquiv _ T).HomotopyRel
        (X.characteristicMapAt (mk (m+1)) N) (simplexCoordinateBoundary (m+1))) := by
  obtain ⟨G,geom,⟨rel⟩⟩ := X.singularUnit_has_exact_fat_track_lift T label faces
  let shell := X.singularUnitBoundaryLift T label faces
  let F (i : Fin (m+2)) : StdBlockSimplex.{u} m ⟶ X := standardCofaceToBoundary i ≫ shell
  have geom' (i : Fin (m+2)) (p : (mk m).toTopObj) :
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p) := by
    change G (toTopMap (δ i) p)=fatRealizationMap (F i)
      ((StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel (𝟙 _)) p)
    erw [geom,fatRealizationMap_chart]
    have app : (F i).app (op (mk m)) (stdBlockLabel (𝟙 _)) = label i := by
      have coface_eval : (standardCofaceToBoundary.{u} i).app (op (mk m)) (stdBlockLabel (𝟙 _)) =
          standardBoundaryFacet i := by
        apply Subtype.ext
        apply stdSimplex.objEquiv.injective
        exact Category.id_comp (δ i)
      change shell.app _ ((standardCofaceToBoundary.{u} i).app _ (stdBlockLabel (𝟙 _)))=_
      rw [coface_eval]
      exact X.singularUnitBoundaryLift_facet T label faces i
    rw [app]
  obtain ⟨N,eq,⟨h⟩⟩ := NativeParametricDescendantPairs.fat_disk_class_full G F geom' shell (fun _ => rfl)
  let top := stdBlockLabel.{u} (𝟙 (mk (m+1)))
  refine ⟨N.app _ top,?_,⟨(rel.trans h).cast rfl (realizedStandardMap_chart N)⟩⟩
  intro i
  have nat := ConcreteCategory.congr_hom (N.naturality (δ i).op) top
  have fac : (Δ[m+1] : SSet.{u}).map (δ i).op top=(standardBoundaryFacet i).val := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id (δ i)
  have edge := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op (mk m))) (standardBoundaryFacet i)
  change N.app _ (standardBoundaryFacet i).val=shell.app _ (standardBoundaryFacet i) at edge
  change N.app _ ((Δ[m+1] : SSet.{u}).map (δ i).op top)=X.map (δ i).op (N.app _ top) at nat
  rw [←nat,fac,edge]
  exact X.singularUnitBoundaryLift_facet T label faces i

/-- Every positive degree: one original unrefined native simplex with
the prescribed faces and one actual ordinary singular prism fixed
on the entire original simplicial boundary. -/
theorem relativeUnitApproximation_all_positive (X : SSet.{u}) [SSet.KanComplex X] (m : Nat) :
    X.HasOrdinaryRelativeUnitApproximation m :=
  X.geometricRelativeUnitApproximation_to_ordinary m (X.singularUnit_simplex_class_full m)

end SSet
