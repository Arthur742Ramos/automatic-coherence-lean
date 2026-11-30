module

public import Mathlib
public import AutomaticCoherence.ExactNativeBoundaryShell

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

private theorem representativeCoface_label_eq {m : Nat} (i : Fin (m+2)) :
    (standardCofaceToBoundary.{u} i).app (op (mk m)) (stdBlockLabel (𝟙 (mk m))) =
      standardBoundaryFacet i := by
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  exact Category.id_comp (δ i)

/-- The singular-unit shell yields one actual native extension on a
finite source grid, with its boundary factoring through the *true*
standard shell. The theorem deliberately leaves the separate erasure
of the finite subdivision unresolved. -/
theorem singularUnit_has_exact_native_grid (X : SSet.{u}) {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    let shell := X.singularUnitBoundaryLift T label faces
    let chart (i : Fin (m+2)) := standardCofaceToBoundary.{u} i ≫ shell
    ∃ (G : C((mk (m+1)).toTopObj,X.fatRealization)) (k : Nat),
      ∃ (D : ExactFacetSubdivisionTags X m k G chart)
        (geom : ∀ (i : Fin (m+2)) (p : (mk m).toTopObj),
          G (toTopMap (δ i) p)=fatRealizationMap (chart i) (standardFatSection.{u} m p)),
        D.sourceBoundary.ι ≫ D.nativeLabels = D.shellLabels geom ≫ shell := by
  let shell := X.singularUnitBoundaryLift T label faces
  let chart (i : Fin (m+2)) := standardCofaceToBoundary.{u} i ≫ shell
  obtain ⟨G,hG⟩ := X.singularUnit_has_exact_fat_filling T label faces
  have geom (i : Fin (m+2)) (p : (mk m).toTopObj) :
      G (toTopMap (δ i) p)=fatRealizationMap (chart i) (standardFatSection.{u} m p) := by
    rw [hG i p]
    change X.fatCharacteristic (label i) p =
      X.fatCharacteristic (shell.app _ ((standardCofaceToBoundary.{u} i).app _ (stdBlockLabel (𝟙 (mk m))))) p
    rw [representativeCoface_label_eq,X.singularUnitBoundaryLift_facet T label faces i]
  obtain ⟨k,⟨D⟩⟩ := X.exact_facet_subdivision_tags m G chart geom
  exact ⟨G,k,D,geom,D.nativeLabels_factor_shell geom shell (fun _ => rfl)⟩

end SSet
