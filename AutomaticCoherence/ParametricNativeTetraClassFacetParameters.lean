module

public import Mathlib
public import AutomaticCoherence.ParametricNativeTetraClassGeometricGrid
public import AutomaticCoherence.DescendantFacetTrackedApproximation

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {m : Nat}
open NativeSubdivisionCylinder SimplexCategory
open FacetTracked
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open private lastInteriorFace lastInteriorFace_mem from NativeExactGridPrism

noncomputable section
local instance (k : Nat) : LinearOrder (L (m+1) k) := stageOrder (m+1) k
variable {X : SSet.{u}} {k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

def startGridMap : (Top.{u} (m+1) (k+2)).toSSet ⟶ D.source :=
  actualGrid (m:=m) k ≫ D.fullFacePosetLastVertex

def startGridFacet (i : Fin (m+2)) : (stageFacet.{u} (m:=m) (k+2) i).toSSet ⟶ (D.sourceFacet i).toSSet where
  app a := ↾fun p => ⟨(startGridMap D).app a p.val,by
    obtain ⟨T,⟨U,dU,chain⟩,sub⟩ := p.property
    refine ⟨U,dU,?_⟩
    intro j
    let A : PhysicalFace (m:=m) k := ((toPreviousBottom (k+1)).app a p.val).down j
    let W := physicalFace A
    let v := lastInteriorFace D W
    have vmem := (mem_activeFaceSet A v).mp (lastInteriorFace_mem D W)
    have mark : A.val.val ∈ T :=
      sub ((BoundedSourcePair.pointSupport_mem p.val.val _).mpr ⟨j,rfl⟩)
    change v.val∈U
    exact (chain.2.1 _ mark).2 vmem⟩
  naturality _ _ _ := rfl

theorem startGridFacet_comm (i : Fin (m+2)) :
    (stageFacet.{u} (m:=m) (k+2) i).ι ≫ startGridMap D =
      startGridFacet D i ≫ (D.sourceFacet i).ι := rfl

/-- From the geometric final face-poset grid to the source tagged grid.
The actual physical coordinate reparametrization preserves each
original marked facet, not merely the entire boundary. -/
def startParameter : Reparam (m+1) where
  whole := D.coordinateMap.comp ((SSet.nnToTop.map (startGridMap D)).hom.comp
    ⟨(stageHomeomorph.{u} (m:=m) (k+1)).symm,(stageHomeomorph.{u} (m:=m) (k+1)).symm.continuous⟩)
  facetwise x i hx := by
    let p := (stageHomeomorph.{u} (m:=m) (k+1)).symm x
    obtain ⟨q,prop⟩ := (stage_facet_iff (k+1) p i).mp (by
      change ((stageHomeomorph.{u} (m:=m) (k+1)) ((stageHomeomorph.{u} (m:=m) (k+1)).symm x)).val i=0
      rw [Homeomorph.apply_symm_apply]
      exact hx)
    change (D.coordinateMap (SSet.nnToTop.map (startGridMap D) p)).val i=0
    have E := congrArg (fun f => SSet.nnToTop.map f q) (startGridFacet_comm D i)
    simp only [Functor.map_comp] at E
    change SSet.nnToTop.map (startGridMap D) (SSet.nnToTop.map (stageFacet.{u} (m:=m) (k+2) i).ι q)=
      D.facetInclusion i (SSet.nnToTop.map (startGridFacet D i) q) at E
    rw [prop] at E
    rw [E]
    exact D.facet_coordinate_zero i _

def originalSimplexInverse : (Top.{u} (m+1) 0).toSSet ⟶ Δ[m+1] where
  app _ := ↾fun p => stdSimplex.objMk p.val.down
  naturality _ _ _ := rfl

theorem originalSimplex_inverse :
    originalSimplex.{u} (m:=m) ≫ originalSimplexInverse = 𝟙 _ ∧ originalSimplexInverse.{u} (m:=m) ≫ originalSimplex = 𝟙 _ := by
  constructor
  · apply NatTrans.ext
    funext a p
    exact stdSimplex.objEquiv.symm_apply_apply p
  · rfl

/-- Canonical map to the unrefined simplex sends every subdivision
slot to the maximum original vertex in its geometric support. -/
theorem toBase_original_slots (k : Nat) {a : SimplexCategoryᵒᵖ}
    (p : (Top.{u} (m+1) k).toSSet.obj a) (j : Fin (a.unop.len+1)) :
    (stdSimplex.objEquiv ((toBase.{u} (m:=m) k ≫ originalSimplexInverse).app a p)).toOrderHom j=
      originalMax k (p.val.down j) := by
  induction k with
  | zero => exact (originalMax_zero (p.val.down j)).symm
  | succ k ih =>
    let q := (stageLast.{u} (m:=m) k).app a p
    change (stdSimplex.objEquiv ((toBase.{u} (m:=m) k ≫ originalSimplexInverse).app a q)).toOrderHom j=_
    rw [ih q]
    let B := ((toPreviousBottom.{u} (n:=m+1) k).app a p).down j
    change originalMax k (B.val.val.max' B.val.property) = originalMax (k+1) B.val.val
    exact (originalMax_last B.val.property B.property).symm

def endParameter (h : Nat) : Reparam (m+1) where
  whole := (standardThinProjection.{u} (m+1)).comp ((SSet.nnToTop.map (toBase.{u} (m:=m) (h+1) ≫ originalSimplexInverse)).hom.comp
    ⟨(stageHomeomorph.{u} (m:=m) h).symm,(stageHomeomorph.{u} (m:=m) h).symm.continuous⟩)
  facetwise x i hx := by
    let p := (stageHomeomorph.{u} (m:=m) h).symm x
    obtain ⟨q,prop⟩ := (stage_facet_iff h p i).mp (by
      change ((stageHomeomorph.{u} (m:=m) h) ((stageHomeomorph.{u} (m:=m) h).symm x)).val i=0
      rw [Homeomorph.apply_symm_apply]
      exact hx)
    change (standardThinProjection.{u} (m+1)
      (SSet.nnToTop.map (toBase.{u} (m:=m) (h+1) ≫ originalSimplexInverse) p)).val i=0
    rw [←prop]
    obtain ⟨d,J,w,rfl⟩ := (stageFacet.{u} (m:=m) (h+1) i).toSSet.exists_characteristic_preimage q
    rw [characteristicMapAt_map,characteristicMapAt_map]
    let f := stdSimplex.objEquiv ((toBase.{u} (m:=m) (h+1) ≫ originalSimplexInverse).app _ J.val)
    change ((standardThinProjection.{u} (m+1))
      ((StdBlockSimplex.{u} (m+1)).characteristicMapAt _ (stdSimplex.objEquiv.symm f) w)).val i=0
    rw [standardThinProjection_chart]
    change (∑ j ∈ Finset.univ.filter (fun j => f.toOrderHom j=i), w.val j)=0
    apply Finset.sum_eq_zero
    intro j hj
    have e := (Finset.mem_filter.mp hj).2
    change (stdSimplex.objEquiv ((toBase.{u} (m:=m) (h+1) ≫ originalSimplexInverse).app _ J.val)).toOrderHom j=i at e
    rw [toBase_original_slots] at e
    have SC := originalSupport_in J.property
      ((BoundedSourcePair.pointSupport_mem J.val.val _).mpr ⟨j,rfl⟩)
    have vm : originalMax (h+1) (J.val.val.down j)∈originalSupport (h+1) (J.val.val.down j) := by
      rw [originalMax_eq_max SC.1]
      exact Finset.max'_mem _ _
    have foreign := SC.2 vm
    rw [e] at foreign
    simp at foreign

end
end SSet.NativeParametricDescendantPairs
