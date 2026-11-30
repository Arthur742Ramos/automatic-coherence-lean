module

public import Mathlib
public import AutomaticCoherence.NativeTetraClassCarrierBoundaryTrack
public import AutomaticCoherence.NativeTetraClassTowerGeometricTrack

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet.NativeDescendantPairs
universe u
open SimplexCategory unitInterval NativeSubdivisionCylinder OrderedPrismMass FacetTracked

noncomputable section
local instance instNativeTetraClassCarrierCorrectionTrackLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k
variable {X : SSet.{u}} [SSet.KanComplex X] {k : Nat}
  {G : C((SimplexCategory.mk 3).toTopObj,X.fatRealization)}
  {F : Fin 4 → (StdBlockSimplex.{u} 2 ⟶ X)} (D : ExactFacetSubdivisionTags X 2 k G F)
variable (geom : ∀ (i : Fin 4) (p : (SimplexCategory.mk 2).toTopObj),
  G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} 2 p))
variable (shell : (SSet.boundary.{u} 3).toSSet ⟶ X)

private theorem mapPoint {W Y Z : SSet.{u}} (a : W ⟶ Y) (b : Y ⟶ Z) (w : SSet.nnToTop.obj W) :
    SSet.nnToTop.map (a≫b) w=SSet.nnToTop.map b (SSet.nnToTop.map a w) := by
  rw [Functor.map_comp]
  rfl

def physicalStageInput (k : Nat) :
    C(P,SSet.nnToTop.obj (Top.{u} (k+2)).toSSet) :=
  ⟨(stageHomeomorph.{u} (k+1)).symm,(stageHomeomorph.{u} (k+1)).symm.continuous⟩

def physicalStageMap (f : (Top.{u} (k+2)).toSSet ⟶ X) :
    C(P,SSet.nnToTop.obj X) := (SSet.nnToTop.map f).hom.comp (physicalStageInput k)

/-- Native carrier-prism extension, seen as an actual continuous
marked comparison on the original coordinate tetrahedron. Its two
boundary lift endpoints are exactly the pre-correction and canonical
physical shell labels. -/
theorem correctedCarrierTrack
    (faced : ∀ i, standardCofaceToBoundary.{u} i≫shell=F i)
    (inMap : FacetTracked.Map (realizedShellMap shell))
    (whole_in : ∀ x, inMap.whole x=SSet.nnToTop.map D.nativeLabels (D.coordinateHomeomorph.symm x))
    (side_in : ∀ x, inMap.boundary x=(standardThinBoundaryHomeomorph.{u} 3)
        (SSet.nnToTop.map (D.shellLabels geom) (D.boundaryCoordinateHomeomorph.symm x))) :
    ∃ (map : (Top.{u} (k+2)).toSSet ⟶ X)
      (outMap : FacetTracked.Map (realizedShellMap shell)),
      Nonempty (FacetTracked.Track (Reparam.reparametrize inMap (startParameter D)) outMap) ∧
      (Marked.{u} (k+2)).ι≫map=originalShell (k+2)≫shell ∧
      outMap.whole=physicalStageMap map ∧ outMap.boundary=(endParameter.{u} (k+1)).boundary := by
  obtain ⟨h,h₀,hm⟩ := D.extendCarrierPrism geom shell faced
  let map := actualGrid.{u} k ≫ OrdinalCarrierData.endpoint 1 ≫ h
  let coord := carrierBoundaryMotion D geom
  let all : C(I×P,SSet.nnToTop.obj X) :=
    (SSet.nnToTop.map h).hom.comp
      ((orderedNerveGeometricPrism (DescendantFace 2 k)).comp
        ⟨fun p => (p.1,SSet.nnToTop.map (actualGrid.{u} k) (physicalStageInput k p.2)),
          continuous_fst.prodMk (((SSet.nnToTop.map (actualGrid.{u} k)).hom.continuous.comp
            (physicalStageInput k).continuous).comp continuous_snd)⟩)
  have prescribes : (Marked.{u} (k+2)).ι≫map=originalShell (k+2)≫shell := by
    dsimp [map]
    rw [←Category.assoc (Marked.{u} (k+2)).ι,actualGrid_boundary,Category.assoc]
    have e : orderedNerveMap (boundaryFaceInto (m:=2) (k:=k)) ≫ OrdinalCarrierData.endpoint 1 =
      OrdinalCarrierData.endpoint 1 ≫ boundaryFacePrismInto (m:=2) (k:=k) := rfl
    rw [←Category.assoc (orderedNerveMap (boundaryFaceInto (m:=2) (k:=k))),e,Category.assoc,hm]
    simp only [←Category.assoc]
    rw [show (actualBoundaryGrid k ≫ OrdinalCarrierData.endpoint 1) ≫ D.carrierPrism geom =
      originalShell (k+2) from by rw [Category.assoc,actualBoundaryGrid_canonical D geom]]
  have mark (t : I) (x : A) : all (t,x.val)=realizedShellMap shell (coord (t,x)) := by
    let p := (stageBoundaryHomeomorph.{u} (k+1)).symm x
    have scale : SSet.nnToTop.map (actualGrid.{u} k) (physicalStageInput k x.val) =
        SSet.nnToTop.map (orderedNerveMap (boundaryFaceInto (m:=2) (k:=k)))
          (SSet.nnToTop.map (actualBoundaryGrid.{u} k) p) := by
      change SSet.nnToTop.map (actualGrid.{u} k) ((stageHomeomorph.{u} (k+1)).symm x.val)=_
      rw [←stageBoundaryHomeomorph_comm]
      change SSet.nnToTop.map (actualGrid.{u} k) (SSet.nnToTop.map (Marked.{u} (k+2)).ι p)=_
      rw [←mapPoint,actualGrid_boundary,mapPoint]
    change SSet.nnToTop.map h (orderedNerveGeometricPrism (_ : Type) (t,
      SSet.nnToTop.map (actualGrid.{u} k) (physicalStageInput k x.val))) =
      SSet.nnToTop.map shell ((standardThinBoundaryHomeomorph.{u} 3).symm
        ((standardThinBoundaryHomeomorph.{u} 3)
          (SSet.nnToTop.map (D.carrierPrism geom) (orderedNerveGeometricPrism _ (t,
            SSet.nnToTop.map (actualBoundaryGrid.{u} k) p)))))
    rw [Homeomorph.symm_apply_apply,scale,←orderedNerveGeometricPrism_natural,
      ←mapPoint,←mapPoint]
    exact congrArg (fun v =>
      SSet.nnToTop.map v (orderedNerveGeometricPrism (BoundaryDescendantFace 2 k)
        (t,SSet.nnToTop.map (actualBoundaryGrid.{u} k) p))) hm
  have fin (x : P) : all (1,x)=physicalStageMap map x := by
    change SSet.nnToTop.map h (orderedNerveGeometricPrism _ (1,
      SSet.nnToTop.map (actualGrid.{u} k) (physicalStageInput k x)))=
      SSet.nnToTop.map map (physicalStageInput k x)
    rw [show (1:I)=(if (1:Fin 2)=0 then 0 else 1) by rfl,orderedNerveGeometricPrism_end,
      ←mapPoint,←mapPoint]
  have initial (x : P) : all (0,x)=(Reparam.reparametrize inMap (startParameter D)).whole x := by
    change SSet.nnToTop.map h (orderedNerveGeometricPrism _ (0,
      SSet.nnToTop.map (actualGrid.{u} k) (physicalStageInput k x)))=inMap.whole ((startParameter D).whole x)
    rw [show (0:I)=(if (0:Fin 2)=0 then 0 else 1) by rfl,orderedNerveGeometricPrism_end,
      ←mapPoint,h₀,whole_in]
    change SSet.nnToTop.map (D.fullFacePosetLastVertex ≫ D.nativeLabels)
      (SSet.nnToTop.map (actualGrid.{u} k) (physicalStageInput k x)) =
      SSet.nnToTop.map D.nativeLabels (D.coordinateHomeomorph.symm
        (D.coordinateMap (SSet.nnToTop.map (startGridMap D) (physicalStageInput k x))))
    rw [←D.coordinateHomeomorph_apply,D.coordinateHomeomorph.symm_apply_apply,mapPoint,startGridMap,mapPoint]
  let out : FacetTracked.Map (realizedShellMap shell) :=
    ⟨physicalStageMap map,(endParameter.{u} (k+1)).boundary,fun x => by
      rw [←fin x.val,mark 1 x,carrierBoundaryMotion_one D geom],
      fun x i => (endParameter.{u} (k+1)).facetwise x.val i⟩
  refine ⟨map,out,⟨⟨⟨all,initial,fin⟩,⟨coord,?_,carrierBoundaryMotion_one D geom⟩,
    mark,carrierBoundaryMotion_facet D geom⟩⟩,prescribes,rfl,rfl⟩
  intro x
  change coord (0,x)=inMap.boundary ((startParameter D).boundary x)
  rw [carrierBoundaryMotion_zero D geom,side_in,startParameter_boundary,
    D.boundaryCoordinateHomeomorph.symm_apply_apply]

end
end SSet.NativeDescendantPairs
