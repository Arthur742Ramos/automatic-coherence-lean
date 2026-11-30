module

public import Mathlib
public import AutomaticCoherence.DescendantBoundaryAmbientTrack

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval RegularFlagCommonCarrier
universe u

theorem standardThinProjection_map {m n : Nat} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (p : SSet.nnToTop.obj (StdBlockSimplex.{u} m)) :
    standardThinProjection.{u} n (SSet.nnToTop.map (SSet.stdSimplex.{u}.map f) p) =
      toTopMap f (standardThinProjection.{u} m p) := by
  obtain ⟨d,g,q,rfl⟩ := (StdBlockSimplex.{u} m).exists_characteristic_preimage p
  let h := stdSimplex.objEquiv g
  have e : (SSet.stdSimplex.{u}.map f).app (op (SimplexCategory.mk d)) g =
      stdSimplex.objEquiv.symm (h ≫ f) := rfl
  erw [characteristicMapAt_map,e,standardThinProjection_chart]
  change toTopMap (h ≫ f) q =
    toTopMap f (standardThinProjection.{u} m ((StdBlockSimplex.{u} m).characteristicMapAt
      (SimplexCategory.mk d) (stdSimplex.objEquiv.symm h) q))
  erw [standardThinProjection_chart,toTopMap_comp_point]

theorem standardProjection_flagLift (n : Nat) (p : (SimplexCategory.mk n).toTopObj) :
    standardThinProjection.{u} n (projection (StdBlockSimplex.{u} n) (standardChartFlagLift.{u} n p))=p := by
  change standardThinProjection.{u} n ((StdBlockSimplex.{u} n).fatToOrdinary
    ((StdBlockSimplex.{u} n).secondFlagOrderComplexHomeomorph (standardChartFlagLift.{u} n p)))=_
  rw [standardThinProjection_fat]
  have H := (StdBlockSimplex.{u} n).secondFlagOrderComplexHomeomorph.apply_symm_apply (standardFatSection.{u} n p)
  change (StdBlockSimplex.{u} n).secondFlagOrderComplexHomeomorph (standardChartFlagLift.{u} n p)=_ at H
  rw [H,standardFatProjection_section]

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

variable (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
  G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))

include geom in
/-- The ambient boundary motion has a single continuous lift into the
original coordinate simplex. It starts exactly at the geometric grid
map and stays in each literal deleted-vertex facet on that facet,
including at points of intersections. -/
theorem native_approximation_with_lifted_boundary :
    ∃ (H : ((projection X).comp D.globalStart).Homotopy
        ((SSet.nnToTop.map X.secondFlagOriginalLastVertex).hom.comp D.globalEnd))
      (L : C(I × SSet.nnToTop.obj D.sourceBoundary.toSSet,(SimplexCategory.mk (m+1)).toTopObj)),
    (∀ x, L (0,x)=D.coordinateMap (D.boundaryInclusion x)) ∧
    (∀ x, L (1,x)=((standardThinBoundaryHomeomorph.{u} (m+1))
      (SSet.nnToTop.map (D.shellLabels geom) x)).val) ∧
    (∀ t x, L (t,x) ∈ simplexCoordinateBoundary (m+1)) ∧
    (∀ (i : Fin (m+2)) (t : I) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet),
      (L (t,D.facetToBoundary i z)).val i=0) ∧
    (∀ (orig : (SSet.boundary.{u} (m+1)).toSSet ⟶ X),
      (∀ i, standardCofaceToBoundary.{u} i ≫ orig = F i) →
      ∀ (t : I) (x : SSet.nnToTop.obj D.sourceBoundary.toSSet),
        ∀ (marked : L (t,x) ∈ simplexCoordinateBoundary (m+1)),
        H (t,D.boundaryInclusion x) =
          SSet.nnToTop.map orig ((standardThinBoundaryHomeomorph.{u} (m+1)).symm ⟨L (t,x),marked⟩)) := by
  obtain ⟨h,b,c,E⟩ := D.coherent_ambient_boundary_track geom
  let L := (standardThinProjection.{u} (m+1)).comp b.toContinuousMap
  have zeroFacet (i : Fin (m+2)) (t : I) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
      (L (t,D.facetToBoundary i z)).val i=0 := by
    change (standardThinProjection.{u} (m+1) (b (t,D.facetToBoundary i z))).val i=0
    rw [(E i t z).2,standardThinProjection_map]
    exact topFace_omitted _ _
  refine ⟨h,L,?_,?_,?_,zeroFacet,?_⟩
  · intro x
    change standardThinProjection.{u} (m+1) (b (0,x))=_
    rw [b.apply_zero]
    exact standardProjection_flagLift _ _
  · intro x
    change standardThinProjection.{u} (m+1) (b (1,x))=_
    rw [b.apply_one]
    apply congrArg (standardThinProjection.{u} (m+1))
    have e := congrArg (fun f => SSet.nnToTop.map f x) (D.boundaryAmbientLabels_lastVertex geom)
    simp only [Functor.map_comp] at e
    exact e
  · intro t x
    obtain ⟨i,z,rfl⟩ := D.facetToBoundary_cover x
    exact ⟨i,zeroFacet i t z⟩
  · intro orig faced t x marked
    obtain ⟨i,z,rfl⟩ := D.facetToBoundary_cover x
    rw [D.facetToBoundary_comp,(E i t z).1,←faced i]
    let q := c i (t,z)
    have B : (standardThinBoundaryHomeomorph.{u} (m+1))
        (SSet.nnToTop.map (standardCofaceToBoundary.{u} i) q) =
      (⟨L (t,D.facetToBoundary i z),marked⟩ : simplexCoordinateBoundary (m+1)) := by
      apply Subtype.ext
      change standardThinProjection.{u} (m+1)
        (SSet.nnToTop.map (SSet.boundary.{u} (m+1)).ι
          (SSet.nnToTop.map (standardCofaceToBoundary.{u} i) q)) =
        standardThinProjection.{u} (m+1) (b (t,D.facetToBoundary i z))
      rw [(E i t z).2]
      have square := congrArg (fun f => SSet.nnToTop.map f q) (standardCofaceToBoundary_inclusion i)
      simp only [Functor.map_comp] at square
      rw [←square]
      rfl
    have point := (standardThinBoundaryHomeomorph.{u} (m+1)).symm_apply_eq.mpr B.symm
    calc
      _ = SSet.nnToTop.map orig (SSet.nnToTop.map (standardCofaceToBoundary.{u} i) q) := by
        change SSet.nnToTop.map (standardCofaceToBoundary.{u} i ≫ orig) q = _
        rw [Functor.map_comp]
        rfl
      _ = _ := (congrArg (fun P => SSet.nnToTop.map orig P) point).symm

end ExactFacetSubdivisionTags
end SSet
