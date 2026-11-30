module

public import Mathlib
public import AutomaticCoherence.NativeTetraClassGeometricGrid
public import AutomaticCoherence.DescendantFacetTrackedApproximation

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeDescendantPairs
universe u
open NativeSubdivisionCylinder SimplexCategory
open FacetTracked
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open private lastInteriorFace lastInteriorFace_mem from NativeExactGridPrism

noncomputable section
local instance (k : Nat) : LinearOrder (L k) := stageOrder k
variable {X : SSet.{u}} {k : Nat}
  {G : C((SimplexCategory.mk 3).toTopObj,X.fatRealization)}
  {F : Fin 4 → (StdBlockSimplex.{u} 2 ⟶ X)} (D : ExactFacetSubdivisionTags X 2 k G F)

def startGridMap : (Top.{u} (k+2)).toSSet ⟶ D.source :=
  actualGrid k ≫ D.fullFacePosetLastVertex

def startGridFacet (i : Fin 4) : (stageFacet.{u} (k+2) i).toSSet ⟶ (D.sourceFacet i).toSSet where
  app a := ↾fun p => ⟨(startGridMap D).app a p.val,by
    obtain ⟨T,⟨U,dU,chain⟩,sub⟩ := p.property
    refine ⟨U,dU,?_⟩
    intro j
    let A : TetraFace k := ((toPreviousBottom (k+1)).app a p.val).down j
    let W := physicalFace A
    let v := lastInteriorFace D W
    have vmem := (mem_activeFaceSet A v).mp (lastInteriorFace_mem D W)
    have mark : A.val.val ∈ T :=
      sub ((SourcePair.pointSupport_mem p.val.val _).mpr ⟨j,rfl⟩)
    change v.val∈U
    exact (chain.2.1 _ mark).2 vmem⟩
  naturality _ _ _ := rfl

theorem startGridFacet_comm (i : Fin 4) :
    (stageFacet.{u} (k+2) i).ι ≫ startGridMap D =
      startGridFacet D i ≫ (D.sourceFacet i).ι := rfl

/-- From the geometric final face-poset grid to the source tagged grid.
The actual physical coordinate reparametrization preserves each
original marked facet, not merely the entire boundary. -/
def startParameter : Reparam 3 where
  whole := D.coordinateMap.comp ((SSet.nnToTop.map (startGridMap D)).hom.comp
    ⟨(stageHomeomorph.{u} (k+1)).symm,(stageHomeomorph.{u} (k+1)).symm.continuous⟩)
  facetwise x i hx := by
    let p := (stageHomeomorph.{u} (k+1)).symm x
    obtain ⟨q,prop⟩ := (stage_facet_iff (k+1) p i).mp (by
      change ((stageHomeomorph.{u} (k+1)) ((stageHomeomorph.{u} (k+1)).symm x)).val i=0
      rw [Homeomorph.apply_symm_apply]
      exact hx)
    change (D.coordinateMap (SSet.nnToTop.map (startGridMap D) p)).val i=0
    have E := congrArg (fun f => SSet.nnToTop.map f q) (startGridFacet_comm D i)
    simp only [Functor.map_comp] at E
    change SSet.nnToTop.map (startGridMap D) (SSet.nnToTop.map (stageFacet.{u} (k+2) i).ι q)=
      D.facetInclusion i (SSet.nnToTop.map (startGridFacet D i) q) at E
    rw [prop] at E
    rw [E]
    exact D.facet_coordinate_zero i _

def originalTetrahedronInverse : (Top.{u} 0).toSSet ⟶ Δ[3] where
  app _ := ↾fun p => stdSimplex.objMk p.val.down
  naturality _ _ _ := rfl

theorem originalTetrahedron_inverse :
    originalTetrahedron.{u} ≫ originalTetrahedronInverse = 𝟙 _ ∧ originalTetrahedronInverse.{u} ≫ originalTetrahedron = 𝟙 _ := by
  constructor
  · apply NatTrans.ext
    funext a p
    exact stdSimplex.objEquiv.symm_apply_apply p
  · rfl

/-- Canonical map to the unrefined tetrahedron sends every subdivision
slot to the maximum original vertex in its geometric support. -/
theorem toBase_original_slots (k : Nat) {a : SimplexCategoryᵒᵖ}
    (p : (Top.{u} k).toSSet.obj a) (j : Fin (a.unop.len+1)) :
    (stdSimplex.objEquiv ((toBase.{u} k ≫ originalTetrahedronInverse).app a p)).toOrderHom j=
      originalMax k (p.val.down j) := by
  induction k with
  | zero => exact (originalMax_zero (p.val.down j)).symm
  | succ k ih =>
    let q := (stageLast.{u} k).app a p
    change (stdSimplex.objEquiv ((toBase.{u} k ≫ originalTetrahedronInverse).app a q)).toOrderHom j=_
    rw [ih q]
    let B := ((toPreviousBottom.{u} k).app a p).down j
    change originalMax k (B.val.val.max' B.val.property) = originalMax (k+1) B.val.val
    exact (originalMax_last B.val.property B.property).symm

def endParameter (h : Nat) : Reparam 3 where
  whole := (standardThinProjection.{u} 3).comp ((SSet.nnToTop.map (toBase.{u} (h+1) ≫ originalTetrahedronInverse)).hom.comp
    ⟨(stageHomeomorph.{u} h).symm,(stageHomeomorph.{u} h).symm.continuous⟩)
  facetwise x i hx := by
    let p := (stageHomeomorph.{u} h).symm x
    obtain ⟨q,prop⟩ := (stage_facet_iff h p i).mp (by
      change ((stageHomeomorph.{u} h) ((stageHomeomorph.{u} h).symm x)).val i=0
      rw [Homeomorph.apply_symm_apply]
      exact hx)
    change (standardThinProjection.{u} 3
      (SSet.nnToTop.map (toBase.{u} (h+1) ≫ originalTetrahedronInverse) p)).val i=0
    rw [←prop]
    obtain ⟨d,J,w,rfl⟩ := (stageFacet.{u} (h+1) i).toSSet.exists_characteristic_preimage q
    rw [characteristicMapAt_map,characteristicMapAt_map]
    let f := stdSimplex.objEquiv ((toBase.{u} (h+1) ≫ originalTetrahedronInverse).app _ J.val)
    change ((standardThinProjection.{u} 3)
      ((StdBlockSimplex.{u} 3).characteristicMapAt _ (stdSimplex.objEquiv.symm f) w)).val i=0
    rw [standardThinProjection_chart]
    change (∑ j ∈ Finset.univ.filter (fun j => f.toOrderHom j=i), w.val j)=0
    apply Finset.sum_eq_zero
    intro j hj
    have e := (Finset.mem_filter.mp hj).2
    change (stdSimplex.objEquiv ((toBase.{u} (h+1) ≫ originalTetrahedronInverse).app _ J.val)).toOrderHom j=i at e
    rw [toBase_original_slots] at e
    have SC := originalSupport_in J.property
      ((SourcePair.pointSupport_mem J.val.val _).mpr ⟨j,rfl⟩)
    have vm : originalMax (h+1) (J.val.val.down j)∈originalSupport (h+1) (J.val.val.down j) := by
      rw [originalMax_eq_max SC.1]
      exact Finset.max'_mem _ _
    have foreign := SC.2 vm
    rw [e] at foreign
    simp at foreign

end
end SSet.NativeDescendantPairs
