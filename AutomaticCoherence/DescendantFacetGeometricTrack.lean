module

public import Mathlib
public import AutomaticCoherence.DescendantGeometricApproximation
public import AutomaticCoherence.CarrierBlendNaturality
public import AutomaticCoherence.ExactNativeBoundaryShell

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet.ExactFacetSubdivisionTags
open SimplexCategory unitInterval RegularFlagCommonCarrier
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
universe u

open private flagLift_facetEvaluation from ExactFacetSubdivisionTags
open private facet_vertex_zero from ExactFacetNativeGrid

variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

noncomputable def facetInclusion (i : Fin (m+2)) :
    C(SSet.nnToTop.obj (D.sourceFacet i).toSSet,SSet.nnToTop.obj D.source) :=
  (SSet.nnToTop.map (D.sourceFacet i).ι).hom

theorem facet_coordinate_zero (i : Fin (m+2)) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
    (D.coordinateMap (D.facetInclusion i z)).val i=0 := by
  obtain ⟨d,C,w,rfl⟩ := (D.sourceFacet i).toSSet.exists_characteristic_preimage z
  unfold facetInclusion coordinateMap
  have chart :
    SSet.nnToTop.map (D.sourceFacet i).ι ((D.sourceFacet i).toSSet.characteristicMapAt
      (SimplexCategory.mk d) C w)= D.source.characteristicMapAt (SimplexCategory.mk d) C.val w :=
    characteristicMapAt_map _ _ _ _
  change ((orderedDescendantCoordinates (m+1) k D.vertexOrder).descend
    (SSet.nnToTop.map (D.sourceFacet i).ι ((D.sourceFacet i).toSSet.characteristicMapAt
      (SimplexCategory.mk d) C w))).val i=0
  rw [chart]
  have coords : (orderedDescendantCoordinates (m+1) k D.vertexOrder).descend
      (D.source.characteristicMapAt (SimplexCategory.mk d) C.val w)=
        affineBlend w (fun j => (C.val.down.val j).coord) :=
    (orderedDescendantCoordinates (m+1) k D.vertexOrder).descend_characteristic
      (SimplexCategory.mk d) C.val w
  rw [coords]
  change (∑ j : Fin (d+1), w.val j*(C.val.down.val j).coord.val i)=0
  apply Finset.sum_eq_zero
  intro j _
  rw [facet_vertex_zero D i C j,mul_zero]

noncomputable def facetCoordinates (i : Fin (m+2)) :
    C(SSet.nnToTop.obj (D.sourceFacet i).toSSet,(SimplexCategory.mk m).toTopObj) :=
  (pullbackDeletedVertex i).comp
    ⟨fun x => ⟨D.coordinateMap (D.facetInclusion i x),D.facet_coordinate_zero i x⟩,
      ((D.coordinateMap.comp (D.facetInclusion i)).continuous.subtype_mk _)⟩

theorem facetCoordinates_chart (i : Fin (m+2)) {d : Nat}
    (p : (D.sourceFacet i).toSSet.obj (op (SimplexCategory.mk d)))
    (w : (SimplexCategory.mk d).toTopObj) :
    ∃ q : {z : (SimplexCategory.mk (m+1)).toTopObj // z.val i=0},
      q.val=affineBlend w (fun j => (p.val.down.val j).coord) ∧
        D.facetCoordinates i ((D.sourceFacet i).toSSet.characteristicMapAt
          (SimplexCategory.mk d) p w)=pullbackDeletedVertex i q := by
  let z := (D.sourceFacet i).toSSet.characteristicMapAt (SimplexCategory.mk d) p w
  let q : {z : (SimplexCategory.mk (m+1)).toTopObj // z.val i=0} := ⟨D.coordinateMap (D.facetInclusion i z),D.facet_coordinate_zero i z⟩
  refine ⟨q,?_,rfl⟩
  change (orderedDescendantCoordinates (m+1) k D.vertexOrder).descend
    (SSet.nnToTop.map (D.sourceFacet i).ι ((D.sourceFacet i).toSSet.characteristicMapAt
      (SimplexCategory.mk d) p w))=_
  rw [characteristicMapAt_map]
  exact (orderedDescendantCoordinates (m+1) k D.vertexOrder).descend_characteristic
    (SimplexCategory.mk d) p.val w

theorem local_common_carrier (i : Fin (m+2)) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
    Nonempty (Witness (StdBlockSimplex.{u} m)
      (standardChartFlagLift.{u} m (D.facetCoordinates i z))
      (SSet.nnToTop.map (D.facetLabels i) z)) := by
  obtain ⟨d,C,w,rfl⟩ := (D.sourceFacet i).toSSet.exists_characteristic_preimage z
  obtain ⟨q,hq,he⟩ := D.facetCoordinates_chart i C w
  obtain ⟨T,dt,mem⟩ := C.property
  have c : q.val ∈ standardCell (m+1) (k+1) T :=
    hq ▸ blend_active_mem_standardCell w _ mem
  rw [he,characteristicMapAt_map]
  apply witness_of_stars
  intro j
  exact D.facetStar i T dt (C.val.down.val j) (mem j) q.val c

theorem facet_label_track_start
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (i : Fin (m+2)) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
    SSet.nnToTop.map (regularSecondNerveMap (F i))
      (standardChartFlagLift.{u} m (D.facetCoordinates i z)) =
      continuousLabels (X:=X) (G:=G) (D.coordinateMap (D.facetInclusion i z)) :=
  flagLift_facetEvaluation G i (F i) (geom i) _

theorem facet_label_track_end (i : Fin (m+2)) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
    SSet.nnToTop.map (regularSecondNerveMap (F i)) (SSet.nnToTop.map (D.facetLabels i) z) =
      SSet.nnToTop.map D.globalLabels (D.facetInclusion i z) := by
  have h := congrArg (fun f => SSet.nnToTop.map f z) (D.labels_factor_facet i)
  simp only [Functor.map_comp] at h
  exact h.symm

end SSet.ExactFacetSubdivisionTags
