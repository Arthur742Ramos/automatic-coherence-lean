module

public import Mathlib
public import AutomaticCoherence.NativeIntervalBoundaryParameters
public import AutomaticCoherence.FullOrderedNerveGeometricPrism

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet.NativeIntervalDescendants
universe u
open SimplexCategory unitInterval NativeSubdivisionCylinder OrderedPrismMass FacetTracked
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instNativeIntervalCarrierBoundaryTrackLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k
variable {X : SSet.{u}} {k : Nat}
  {G : C((SimplexCategory.mk 1).toTopObj,X.fatRealization)}
  {F : Fin 2 → (StdBlockSimplex.{u} 0 ⟶ X)} (D : ExactFacetSubdivisionTags X 0 k G F)
variable (geom : ∀ (i : Fin 2) (p : (SimplexCategory.mk 0).toTopObj),
  G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} 0 p))

def markedTagMap : (Marked.{u} (k+2)).toSSet ⟶ D.sourceBoundary.toSSet :=
  actualBoundaryGrid.{u} k ≫ D.facePosetLastVertex

theorem markedTagMap_comm :
    markedTagMap D ≫ D.sourceBoundary.ι = (Marked.{u} (k+2)).ι ≫ startGridMap D := by
  unfold markedTagMap startGridMap
  rw [Category.assoc,←Category.assoc (Marked.{u} (k+2)).ι,actualGrid_boundary,Category.assoc,
    D.fullFacePosetLastVertex_boundary]

theorem startParameter_boundary (x : A) :
    (startParameter D).boundary x =
      D.boundaryCoordinateHomeomorph
        (SSet.nnToTop.map (markedTagMap D) ((stageBoundaryHomeomorph.{u} (k+1)).symm x)) := by
  apply Subtype.ext
  change (startParameter D).whole x.val =
    D.coordinateMap (D.boundaryInclusion (SSet.nnToTop.map (markedTagMap D)
      ((stageBoundaryHomeomorph.{u} (k+1)).symm x)))
  let p := (stageBoundaryHomeomorph.{u} (k+1)).symm x
  have e := congrArg (fun f => SSet.nnToTop.map f p) (markedTagMap_comm D)
  simp only [Functor.map_comp,ConcreteCategory.comp_apply] at e
  change D.boundaryInclusion (SSet.nnToTop.map (markedTagMap D) p)=
    SSet.nnToTop.map (startGridMap D) (stageBoundaryInc (k+1) p) at e
  rw [e,stageBoundaryHomeomorph_comm]
  rfl

def boundaryInput (k : Nat) : C(A,SSet.nnToTop.obj (orderedNerve.{u} (BoundaryDescendantFace 0 k))) :=
  (SSet.nnToTop.map (actualBoundaryGrid.{u} k)).hom.comp
    ⟨(stageBoundaryHomeomorph.{u} (k+1)).symm,(stageBoundaryHomeomorph.{u} (k+1)).symm.continuous⟩

/-- Continuous lift of the actual native carrier-correction prism
to the original standard boundary at every time. -/
def carrierBoundaryMotion : C(I×A,A) :=
  (⟨standardThinBoundaryHomeomorph.{u} 1,(standardThinBoundaryHomeomorph.{u} 1).continuous⟩ :
    C(SSet.nnToTop.obj (SSet.boundary.{u} 1).toSSet,A)).comp
    ((SSet.nnToTop.map (D.carrierPrism geom)).hom.comp
      ((orderedNerveGeometricPrism (BoundaryDescendantFace 0 k)).comp
        ⟨fun p => (p.1,boundaryInput k p.2),
          continuous_fst.prodMk ((boundaryInput k).continuous.comp continuous_snd)⟩))

theorem carrierBoundaryMotion_zero (x : A) :
    carrierBoundaryMotion D geom (0,x)=
      (standardThinBoundaryHomeomorph.{u} 1)
        (SSet.nnToTop.map (D.shellLabels geom)
          (SSet.nnToTop.map (markedTagMap D) ((stageBoundaryHomeomorph.{u} (k+1)).symm x))) := by
  unfold carrierBoundaryMotion
  change (standardThinBoundaryHomeomorph.{u} 1)
      (SSet.nnToTop.map (D.carrierPrism geom)
        (orderedNerveGeometricPrism _ (0,boundaryInput k x)))=_
  rw [show (0:I)=(if (0:Fin 2)=0 then 0 else 1) by rfl,orderedNerveGeometricPrism_end]
  apply congrArg (standardThinBoundaryHomeomorph.{u} 1)
  have e := congrArg (fun f => SSet.nnToTop.map f (boundaryInput k x)) (D.carrierPrism_start geom)
  simp only [Functor.map_comp,ConcreteCategory.comp_apply] at e
  simp only [markedTagMap,boundaryInput,Functor.map_comp,ConcreteCategory.comp_apply,ContinuousMap.comp_apply] at e ⊢
  exact e

theorem carrierBoundaryMotion_one (x : A) :
    carrierBoundaryMotion D geom (1,x)=(endParameter.{u} (k+1)).boundary x := by
  rw [endParameter_boundary]
  unfold carrierBoundaryMotion
  change (standardThinBoundaryHomeomorph.{u} 1)
      (SSet.nnToTop.map (D.carrierPrism geom)
        (orderedNerveGeometricPrism _ (1,boundaryInput k x)))=_
  rw [show (1:I)=(if (1:Fin 2)=0 then 0 else 1) by rfl,orderedNerveGeometricPrism_end]
  apply congrArg (standardThinBoundaryHomeomorph.{u} 1)
  have e := congrArg (fun f => SSet.nnToTop.map f ((stageBoundaryHomeomorph.{u} (k+1)).symm x))
    (actualBoundaryGrid_canonical D geom)
  simp only [Functor.map_comp,ConcreteCategory.comp_apply] at e
  exact e

theorem carrierChart_zero (i : Fin 2) {d : Nat}
    (p : (orderedNerve.{u} (BoundaryDescendantFace 0 k)).obj (op (SimplexCategory.mk d)))
    (no : ∀ j : Fin (d+1), i∉(D.carrierPrismData geom).carrier (p.down j))
    (w : (SimplexCategory.mk d).toTopObj) (t : I) :
    ((standardThinBoundaryHomeomorph.{u} 1)
      (SSet.nnToTop.map (D.carrierPrism geom)
        (orderedNerveGeometricPrism _ (t,(orderedNerve.{u} _).characteristicMapAt _ p w)))).val.val i=0 := by
  rw [orderedNerveGeometricPrism_chart]
  obtain ⟨r,J,z,eq⟩ := (orderedNerve.{u} (Fin (d+1)×Fin 2)).exists_characteristic_preimage
    (standardPrism.{u} d (t,w))
  let M := orderedNerveMap.{u} (pairOrd p.down)
  let q := M.app (op (SimplexCategory.mk r)) J
  let v := (D.carrierPrism geom).app (op (SimplexCategory.mk r)) q
  have eq1 : SSet.nnToTop.map M (standardPrism.{u} d (t,w)) =
      (orderedNerve.{u} (BoundaryDescendantFace 0 k×Fin 2)).characteristicMapAt (SimplexCategory.mk r) q z :=
    (congrArg (fun s => SSet.nnToTop.map M s) eq.symm).trans (characteristicMapAt_map M _ _ _)
  change ((standardThinBoundaryHomeomorph.{u} 1)
    (SSet.nnToTop.map (D.carrierPrism geom) (SSet.nnToTop.map M (standardPrism.{u} d (t,w))))).val.val i=0
  rw [eq1,characteristicMapAt_map]
  change (standardThinProjection.{u} 1
    (SSet.nnToTop.map (SSet.boundary.{u} 1).ι ((SSet.boundary.{u} 1).toSSet.characteristicMapAt _ v z))).val i=0
  rw [characteristicMapAt_map]
  let f := stdSimplex.objEquiv v.val
  change ((standardThinProjection.{u} 1) ((StdBlockSimplex.{u} 1).characteristicMapAt _
      (stdSimplex.objEquiv.symm f) z)).val i=0
  rw [standardThinProjection_chart]
  change (∑ j ∈ Finset.univ.filter (fun j => f.toOrderHom j=i), z.val j)=0
  apply Finset.sum_eq_zero
  intro j hj
  have bad : f.toOrderHom j=i := (Finset.mem_filter.mp hj).2
  have mem := (D.carrierPrismData geom).standardBoundaryPrism_app_mem q j
  change f.toOrderHom j ∈ (D.carrierPrismData geom).carrier (p.down (J.down j).1) at mem
  rw [bad] at mem
  exact False.elim (no _ mem)

/-- At all intermediate times the lifted boundary track respects
every original facet on which the point lies. -/
theorem carrierBoundaryMotion_facet (t : I) (x : A) (i : Fin 2) (hx : x.val.val i=0) :
    (carrierBoundaryMotion D geom (t,x)).val.val i=0 := by
  let y := (stageBoundaryHomeomorph.{u} (k+1)).symm x
  have zface : (stageHomeomorph.{u} (k+1) (stageBoundaryInc (k+1) y)).val i=0 := by
    rw [stageBoundaryHomeomorph_comm,Homeomorph.apply_symm_apply]
    exact hx
  obtain ⟨q,hq⟩ := (stage_facet_iff (k+1) (stageBoundaryInc (k+1) y) i).mp zface
  have marked : SSet.nnToTop.map (stageFacetIntoMarked.{u} (k+2) i) q=y := by
    apply (Marked.{u} (k+2)).realization_injective
    change SSet.nnToTop.map (Marked.{u} (k+2)).ι
      (SSet.nnToTop.map (stageFacetIntoMarked.{u} (k+2) i) q)=_
    rw [←show SSet.nnToTop.map (stageFacetIntoMarked.{u} (k+2) i ≫ (Marked.{u} (k+2)).ι) q =
        SSet.nnToTop.map (Marked.{u} (k+2)).ι (SSet.nnToTop.map (stageFacetIntoMarked.{u} (k+2) i) q) from by
        rw [Functor.map_comp]; rfl]
    exact hq
  change ((standardThinBoundaryHomeomorph.{u} 1)
      (SSet.nnToTop.map (D.carrierPrism geom)
        (orderedNerveGeometricPrism _ (t,SSet.nnToTop.map (actualBoundaryGrid.{u} k) y)))).val.val i=0
  rw [←marked]
  obtain ⟨d,J,w,rfl⟩ := (stageFacet.{u} (k+2) i).toSSet.exists_characteristic_preimage q
  rw [characteristicMapAt_map,characteristicMapAt_map]
  let p := (actualBoundaryGrid.{u} k).app _ ((stageFacetIntoMarked.{u} (k+2) i).app _ J)
  apply carrierChart_zero D geom i p
  intro j bad
  obtain ⟨v,hv,hp⟩ := (ExactFacetSubdivisionTags.geometryCarrier_mem (p.down j) i).mp bad
  let h : IntervalFace k := ((toPreviousBottom.{u} (k+1)).app _ J.val).down j
  have hv' : v.val∈h.val.val := (mem_activeFaceSet h v).mp hv
  obtain ⟨T,⟨U,hU,chain⟩,sub⟩ := J.property
  have mm : h.val.val∈T := sub ((SourcePair.pointSupport_mem J.val.val _).mpr ⟨j,rfl⟩)
  have vm := (chain.2.1 _ mm).2 hv'
  exact (ne_of_gt hp) (standardCell_on_deleted_vertex i hU (v.coord_mem vm))

end
end SSet.NativeIntervalDescendants
