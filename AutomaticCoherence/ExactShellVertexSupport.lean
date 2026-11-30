module

public import Mathlib
public import AutomaticCoherence.NativeLastVertexCarrier

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

namespace ExactFacetSubdivisionTags
open private shellApp shellApp_eq localBoundary from ExactNativeBoundaryShell

variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

private theorem shell_facet_vertex_coord {m : Nat} (i : Fin (m+2))
    (s : (StdBlockSimplex.{u} m).obj (op (SimplexCategory.mk 0))) :
    stdSimplex.obj₀Equiv.{u} (n := m+1)
      ((standardCofaceToBoundary.{u} i).app (op (SimplexCategory.mk 0)) s).val =
      i.succAbove (stdSimplex.obj₀Equiv.{u} (n := m) s) := rfl

/-- The true standard shell map selects a vertex in the ORIGINAL
geometric positive support at every physical boundary grid vertex.
It does not select an arbitrary vertex of a named facet. -/
theorem shellLabels_vertex_positive
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (p : D.sourceBoundary.toSSet.obj (op (SimplexCategory.mk 0))) :
    0 < (p.val.down.val 0).coord.val
      (stdSimplex.obj₀Equiv.{u} (n := m+1) ((D.shellLabels geom).app _ p).val) := by
  let v := p.val.down.val 0
  obtain ⟨i,hi⟩ := p.property
  obtain ⟨t,dt,inside⟩ := hi
  have hi : p.val ∈ (D.sourceFacet i).obj (op (SimplexCategory.mk 0)) := ⟨t,dt,inside⟩
  have hv : v.val∈t := inside 0
  have V : v.coord∈standardCell (m+1) (k+1) t := v.coord_mem hv
  have vh := standardCell_on_deleted_vertex i dt V
  let q := pullbackDeletedVertex i ⟨v.coord,vh⟩
  let h := D.facetTag i v vh
  have star : standardChartFlagLift.{u} m q ∈ nerveCoordinateOpenStar _ h :=
    D.facetStar i t dt v hv v.coord V
  have inSupport := standardChart_star_lastVertex_in_support q h star
  let P := (D.facetLabels i).app (op (SimplexCategory.mk 0)) ⟨p.val,hi⟩
  let E := CategoryTheory.nerveEquiv (RegularFlagFace (StdBlockSimplex.{u} m))
  have eq : P=E.symm h := by
    apply E.injective
    rw [E.apply_symm_apply]
    rfl
  change 0 < v.coord.val (stdSimplex.obj₀Equiv.{u} (n := m+1) (shellApp D _ p).val)
  rw [shellApp_eq D geom _ i hi]
  let s := (StdBlockSimplex.{u} m).secondFlagOriginalLastVertex.app (op (SimplexCategory.mk 0)) P
  change 0 < v.coord.val (stdSimplex.obj₀Equiv.{u} (n := m+1)
    ((standardCofaceToBoundary.{u} i).app _ s).val)
  have push : toTopMap (δ i) q=v.coord := push_pullbackDeletedVertex i ⟨v.coord,vh⟩
  rw [shell_facet_vertex_coord,←push,topFace_atImage]
  change 0 < q.val (stdSimplex.obj₀Equiv.{u} (n := m) ((StdBlockSimplex.{u} m).secondFlagOriginalLastVertex.app _ P))
  rw [eq]
  exact inSupport

end ExactFacetSubdivisionTags
end SSet
