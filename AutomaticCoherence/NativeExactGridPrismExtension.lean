module

public import Mathlib
public import AutomaticCoherence.NativeExactGridPrism
public import AutomaticCoherence.SingularUnitExactNativeGrid

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open NativeOrdinaryPrism

def boundaryPrismReindex {m k : Nat} :
    orderedNerve.{u} (↥(markedDescendantFace m k)×Fin 2) ⟶
      orderedNerve.{u} (BoundaryDescendantFace m k×Fin 2) :=
  orderedNerveMap (⟨fun p => (markedBoundaryFace p.1,p.2),fun _ _ h =>
    ⟨markedBoundaryFace.monotone h.1,h.2⟩⟩ :
    (↥(markedDescendantFace m k)×Fin 2) →o (BoundaryDescendantFace m k×Fin 2))

def boundaryIntoMarked {m k : Nat} :
    BoundaryDescendantFace m k →o ↥(markedDescendantFace m k) :=
  ⟨fun p => ⟨boundaryFaceInto p,p.property.2⟩,fun _ _ h => h⟩

def boundaryPrismMark {m k : Nat} :
    orderedNerve.{u} (BoundaryDescendantFace m k×Fin 2) ⟶
      orderedNerve.{u} (↥(markedDescendantFace m k)×Fin 2) :=
  orderedNerveMap (⟨fun p => (boundaryIntoMarked p.1,p.2),fun _ _ h =>
    ⟨boundaryIntoMarked.monotone h.1,h.2⟩⟩ :
    (BoundaryDescendantFace m k×Fin 2) →o (↥(markedDescendantFace m k)×Fin 2))

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} [SSet.KanComplex X] {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

/-- The literal original marked boundary homotopy now extends across the
whole finite chosen source grid, not just its boundary. The updated top
map has exactly the canonical geometric carrier-max original boundary. -/
theorem extendCarrierPrism
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (shellFacets : ∀ i, standardCofaceToBoundary i ≫ shell = F i) :
    ∃ H : orderedNerve.{u} (DescendantFace m k×Fin 2) ⟶ X,
      OrdinalCarrierData.endpoint 0 ≫ H = D.fullFacePosetLastVertex ≫ D.nativeLabels ∧
      boundaryFacePrismInto ≫ H = D.carrierPrism geom ≫ shell := by
  classical
  let B := markedDescendantFace m k
  let start := D.fullFacePosetLastVertex ≫ D.nativeLabels
  let marked := boundaryPrismReindex ≫ D.carrierPrism geom ≫ shell
  have both : OrdinalCarrierData.endpoint 0 ≫ marked = includeMarked B ≫ start := by
    have e : OrdinalCarrierData.endpoint 0 ≫ boundaryPrismReindex =
      orderedNerveMap (markedBoundaryFace (m := m) (k := k)) ≫ OrdinalCarrierData.endpoint 0 := rfl
    dsimp [marked,start]
    rw [←Category.assoc (OrdinalCarrierData.endpoint 0),e,Category.assoc,
      ←Category.assoc (OrdinalCarrierData.endpoint 0),D.carrierPrism_start geom,
      Category.assoc,←D.nativeLabels_factor_shell geom shell shellFacets,
      ←Category.assoc D.facePosetLastVertex,←D.fullFacePosetLastVertex_boundary,
      ←Category.assoc]
    rfl
  letI : Fintype (DescendantFace m k) := Fintype.ofFinite _
  obtain ⟨H,hstart,hmark⟩ := extendGridPrism (Fintype.card (DescendantFace m k))
    (fun _ p => (sourceSupport p).card_le_univ) start marked both
  refine ⟨H,hstart,?_⟩
  have eb : boundaryFacePrismInto (m := m) (k := k) =
      boundaryPrismMark ≫ markedInclusion B := rfl
  have ei : boundaryPrismMark ≫ boundaryPrismReindex = 𝟙
      (orderedNerve.{u} (BoundaryDescendantFace m k×Fin 2)) := rfl
  rw [eb,Category.assoc,hmark]
  dsimp [marked]
  rw [←Category.assoc,ei,Category.id_comp]

theorem carrierCorrectedGrid
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (shellFacets : ∀ i, standardCofaceToBoundary i ≫ shell = F i) :
    ∃ top : orderedNerve.{u} (DescendantFace m k) ⟶ X,
      orderedNerveMap boundaryFaceInto ≫ top =
        (OrdinalCarrierData.endpoint 1 ≫ D.carrierPrism geom) ≫ shell := by
  obtain ⟨H,_,h⟩ := D.extendCarrierPrism geom shell shellFacets
  refine ⟨OrdinalCarrierData.endpoint 1 ≫ H,?_⟩
  have e : orderedNerveMap boundaryFaceInto ≫ OrdinalCarrierData.endpoint 1 =
      OrdinalCarrierData.endpoint 1 ≫ boundaryFacePrismInto
        (m := m) (k := k) := rfl
  rw [←Category.assoc,e,Category.assoc,h,Category.assoc]

end ExactFacetSubdivisionTags
end SSet
