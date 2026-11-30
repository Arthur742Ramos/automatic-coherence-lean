module

public import Mathlib
public import AutomaticCoherence.OrderedDescendantGridHomeomorphism
public import AutomaticCoherence.DescendantBoundaryAmbientTrack

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet.ExactFacetSubdivisionTags
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
universe u

open private Stock stockDimension stockVertex stockChart stockChar stockCard sortedStock sortedStock_mem stock_geometric_preimage from OrderedDescendantGridHomeomorphism

variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

/-- The actual ordered grid realizes the simplex with precisely the
affine coordinate map that was used in its open-star labelling. -/
noncomputable def coordinateHomeomorph : SSet.nnToTop.obj D.source ≃ₜ (SimplexCategory.mk (m+1)).toTopObj :=
  orderedGridHomeomorph D.vertexOrder

theorem coordinateHomeomorph_apply (x : SSet.nnToTop.obj D.source) :
    D.coordinateHomeomorph x = D.coordinateMap x := rfl

/-- Exact geometric preimage of a true original facet under the
same grid homeomorphism, not just a map into that face. -/
theorem coordinate_facet_iff (z : SSet.nnToTop.obj D.source) (i : Fin (m+2)) :
    (D.coordinateMap z).val i=0 ↔ z∈Set.range (D.facetInclusion i) := by
  constructor
  · intro h
    let q := D.coordinateMap z
    obtain ⟨T,dT,mT⟩ := standardFace_cover_at_depth (m+1) (k+1) q ({i}ᶜ : Finset (Fin (m+2)))
      (fun j hj => by
        have eq : j=i := by simpa using hj
        simpa only [eq] using h)
    let C : Stock (m+1) k := ⟨T,dT.mono (Finset.subset_univ _)⟩
    obtain ⟨w,eq⟩ := stock_geometric_preimage.{u} D.vertexOrder C q mT
    have mem : stockChart.{u} D.vertexOrder C ∈
        (D.sourceFacet i).obj (op (SimplexCategory.mk (stockDimension C))) := by
      refine ⟨T,dT,?_⟩
      letI := D.vertexOrder
      intro j
      exact (sortedStock_mem C _).mp (((sortedStock C).orderIsoOfFin (stockCard C) j).property)
    let p := (D.sourceFacet i).toSSet.characteristicMapAt _ ⟨stockChart.{u} D.vertexOrder C,mem⟩ w
    refine ⟨p,?_⟩
    apply D.coordinateHomeomorph.injective
    change D.coordinateMap (SSet.nnToTop.map (D.sourceFacet i).ι
      ((D.sourceFacet i).toSSet.characteristicMapAt _ ⟨stockChart.{u} D.vertexOrder C,mem⟩ w))=q
    rw [characteristicMapAt_map]
    exact eq
  · rintro ⟨y,rfl⟩
    exact D.facet_coordinate_zero i y

/-- The realization's marked boundary consists of exactly the
original coordinate boundary, including all intersections. -/
theorem coordinate_boundary_iff (z : SSet.nnToTop.obj D.source) :
    D.coordinateMap z∈simplexCoordinateBoundary (m+1) ↔ z∈Set.range D.boundaryInclusion := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨p,hp⟩ := (D.coordinate_facet_iff z i).mp hi
    exact ⟨D.facetToBoundary i p,(D.facetToBoundary_comp i p).trans hp⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨i,z,rfl⟩ := D.facetToBoundary_cover p
    rw [D.facetToBoundary_comp]
    exact ⟨i,D.facet_coordinate_zero i z⟩

end SSet.ExactFacetSubdivisionTags
