module

public import Mathlib
public import AutomaticCoherence.SingularUnitBoundaryLift
public import AutomaticCoherence.TopologicalFaceCoordinates

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

private theorem stdSection_inPreboundary (m : Nat) (q : simplexCoordinateBoundary m) :
    standardFatSection.{u} m q.val ∈
      (standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m := by
  change standardFatProjection.{u} m (standardFatSection.{u} m q.val) ∈ simplexCoordinateBoundary m
  rw [standardFatProjection_section.{u}]
  exact q.property

/-- The exact standard fat section restricted to the thin coordinate
boundary, with values in the actual fat simplicial attaching boundary. -/
noncomputable def standardFatBoundarySection (m : Nat) :
    C(simplexCoordinateBoundary m,(SSet.boundary.{u} m).toSSet.fatRealization) :=
  ⟨fun q => (standardFatBoundaryHomeomorph.{u} m).symm
      ⟨standardFatSection m q.val,stdSection_inPreboundary m q⟩,
    (standardFatBoundaryHomeomorph.{u} m).symm.continuous.comp
      (((standardFatSection.{u} m).continuous.comp continuous_subtype_val).subtype_mk
        (stdSection_inPreboundary m))⟩

theorem standardFatBoundarySection_facet {m : Nat} (i : Fin (m+2)) (p : (mk m).toTopObj) :
    standardFatBoundarySection.{u} (m+1) ⟨toTopMap (δ i) p,⟨i,topFace_omitted i p⟩⟩ =
      (SSet.boundary.{u} (m+1)).toSSet.fatCharacteristic (standardBoundaryFacet i) p := by
  apply (SSet.boundary.{u} (m+1)).fatRealization_injective
  let q : simplexCoordinateBoundary (m+1) := ⟨toTopMap (δ i) p,⟨i,topFace_omitted i p⟩⟩
  let r : FatSkeletalLeftData.preboundary.{u} (m+1) :=
    ⟨standardFatSection.{u} (m+1) q.val,stdSection_inPreboundary (m+1) q⟩
  have E : fatStandardBoundaryInclusion (m+1) (standardFatBoundarySection.{u} (m+1) q) =
    standardFatSection.{u} (m+1) q.val := standardPreboundary_inverse_inclusion (m+1) r
  change fatStandardBoundaryInclusion (m+1) (standardFatBoundarySection.{u} (m+1) q) = _
  rw [E]
  change _ = fatRealizationMap (SSet.boundary.{u} (m+1)).ι
    ((SSet.boundary.{u} (m+1)).toSSet.fatCharacteristic (standardBoundaryFacet i) p)
  rw [fatRealizationMap_chart]
  change (StdBlockSimplex.{u} (m+1)).fatCharacteristic (stdBlockLabel (𝟙 _)) (toTopMap (δ i) p) =
    (StdBlockSimplex.{u} (m+1)).fatCharacteristic (stdBlockLabel (δ i)) p
  rw [←(StdBlockSimplex.{u} (m+1)).fatCharacteristic_mono_naturality (δ i)]
  have h : (StdBlockSimplex.{u} (m+1)).map (δ i).op (stdBlockLabel (𝟙 _))=stdBlockLabel (δ i) := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id (δ i)
  rw [h]

private theorem singularFace_eval {X : SSet.{u}} {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (x : X.obj (op (mk m))) (i : Fin (m+2))
    (h : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ x) (p : (mk m).toTopObj) :
    (SSet.nnToTop.obj X).nnToSSetObjEquiv _ T (toTopMap (δ i) p) =
      X.characteristicMapAt (mk m) x p := by
  let Y := TopCat.nnToSSet.obj (SSet.nnToTop.obj X)
  change (SSet.nnToTop.obj X).nnToSSetObjEquiv _ (Y.map (δ i).op T) p = _
  rw [h,X.realizationUnit_characteristic]

/-- Every actual unit-boundary singular simplex lifts to a continuous
fat-realization filling with all the prescribed original face
characteristics *exact*. No claim that the resulting map is one
genuine original simplicial label or that its projection is the
original filling at interior points. -/
theorem singularUnit_has_exact_fat_filling (X : SSet.{u}) {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ G : C((mk (m+1)).toTopObj,X.fatRealization),
      ∀ (i : Fin (m+2)) (p : (mk m).toTopObj),
        G (toTopMap (δ i) p)=X.fatCharacteristic (label i) p := by
  let L := X.singularUnitBoundaryLift T label faces
  let a := (fatRealizationMap L).comp (standardFatBoundarySection (m+1))
  let f := (SSet.nnToTop.obj X).nnToSSetObjEquiv _ T
  have boundary_eval (i : Fin (m+2)) (p : (mk m).toTopObj) :
      a ⟨toTopMap (δ i) p,⟨i,topFace_omitted i p⟩⟩=X.fatCharacteristic (label i) p := by
    change fatRealizationMap L (standardFatBoundarySection (m+1) ⟨toTopMap (δ i) p,_⟩)=_
    rw [standardFatBoundarySection_facet,fatRealizationMap_chart]
    rw [X.singularUnitBoundaryLift_facet T label faces i]
  have agree (q : simplexCoordinateBoundary (m+1)) : X.fatToOrdinary (a q)=f q.val := by
    rcases q with ⟨q,⟨i,hi⟩⟩
    obtain ⟨p,hp⟩ := topFace_image i q hi
    subst q
    rw [boundary_eval]
    exact (singularFace_eval T (label i) i (faces i) p).symm
  obtain ⟨G,hG⟩ := X.standard_relative_fat_filling (m+1) f a agree
  exact ⟨G,fun i p => (hG ⟨toTopMap (δ i) p,⟨i,topFace_omitted i p⟩⟩).trans (boundary_eval i p)⟩

end SSet
