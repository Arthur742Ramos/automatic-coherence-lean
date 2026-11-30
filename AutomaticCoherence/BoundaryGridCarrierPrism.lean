module

public import Mathlib
public import AutomaticCoherence.OrderedBoundaryVertexEvaluation

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

/-- Nonempty boundary grid face poset, ordered by literal source
vertex-set inclusion rather than the arbitrary ordering used to
present each original native simplicial label. -/
def BoundaryDescendantFace (m k : Nat) : Type :=
  {v : Finset (ActiveVertex (m+1) (k+1)) //
    v.Nonempty ∧ ∃ (i : Fin (m+2)) (t : Finset (Label (Fin (m+2)) (k+1))),
      Descendant ({i}ᶜ : Finset (Fin (m+2))) (k+1) t ∧ ∀ a∈v, a.val∈t}

instance {m k : Nat} : PartialOrder (BoundaryDescendantFace m k) := by
  unfold BoundaryDescendantFace
  infer_instance

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

private noncomputable def lastOfFace (a : BoundaryDescendantFace m k) :
    ActiveVertex (m+1) (k+1) := by
  letI := D.vertexOrder
  exact a.val.max' a.property.1

private theorem lastOfFace_mem (a : BoundaryDescendantFace m k) : D.lastOfFace a ∈ a.val := by
  letI := D.vertexOrder
  exact Finset.max'_mem _ _

private theorem lastOfFace_mono :
    @Monotone (BoundaryDescendantFace m k) (ActiveVertex (m+1) (k+1)) _
      D.vertexOrder.toPreorder D.lastOfFace := by
  letI := D.vertexOrder
  intro a b h
  change a.val⊆b.val at h
  change a.val.max' a.property.1≤b.val.max' b.property.1
  exact Finset.le_max' _ _ (h (D.lastOfFace_mem a))

/-- The original globally chosen source ordering is used ONLY in
this exact last-vertex map from the inclusion face poset. -/
noncomputable def facePosetLastVertex :
    orderedNerve.{u} (BoundaryDescendantFace m k) ⟶ D.sourceBoundary.toSSet where
  app a := ↾fun p => by
    letI := D.vertexOrder
    let V := D.lastOfFace
    let top := p.down (Fin.last a.unop.len)
    have all (i : Fin (a.unop.len+1)) : V (p.down i)∈top.val := by
      have le : p.down i≤top := p.down.monotone (Fin.le_last i)
      change (p.down i).val⊆top.val at le
      exact le (D.lastOfFace_mem _)
    let L : D.source.obj a := ULift.up
      ⟨⟨V ∘ p.down,D.lastOfFace_mono.comp p.down.monotone⟩,by
        obtain ⟨_,t,ht,sub⟩ := top.property.2
        exact ⟨t,ht.mono (Finset.subset_univ _),fun j => sub _ (all j)⟩⟩
    refine ⟨L,?_⟩
    obtain ⟨i,t,ht,sub⟩ := top.property.2
    exact ⟨i,t,ht,fun j => sub _ (all j)⟩
  naturality _ _ _ := rfl

private noncomputable def geometryCarrier (a : BoundaryDescendantFace m k) : Finset (Fin (m+2)) := by
  classical
  exact Finset.univ.filter (fun j => ∃ v∈a.val, 0<v.coord.val j)

private theorem geometryCarrier_mem (a : BoundaryDescendantFace m k) (j : Fin (m+2)) :
    j∈geometryCarrier a ↔ ∃ v∈a.val, 0<v.coord.val j := by
  classical
  simp [geometryCarrier]

private theorem geometryCarrier_nonempty (a : BoundaryDescendantFace m k) :
    (geometryCarrier a).Nonempty := by
  obtain ⟨v,hv⟩ := a.property.1
  obtain ⟨j,hj⟩ := barycentricSupport_nonempty v.coord
  exact ⟨j,(geometryCarrier_mem a j).mpr ⟨v,hv,(mem_barycentricSupport v.coord j).mp hj⟩⟩

private theorem geometryCarrier_mono : Monotone (geometryCarrier (m := m) (k := k)) := by
  intro a b h j hj
  obtain ⟨v,hv,positive⟩ := (geometryCarrier_mem a j).mp hj
  exact (geometryCarrier_mem b j).mpr ⟨v,h hv,positive⟩

private theorem geometryCarrier_proper (a : BoundaryDescendantFace m k) :
    ∃ j, j∉geometryCarrier a := by
  obtain ⟨i,t,ht,sub⟩ := a.property.2
  refine ⟨i,fun hi => ?_⟩
  obtain ⟨v,hv,pos⟩ := (geometryCarrier_mem a i).mp hi
  rw [standardCell_on_deleted_vertex i ht (v.coord_mem (sub v hv))] at pos
  exact lt_irrefl _ pos

private noncomputable def carrierPrismData
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    OrdinalCarrierData (BoundaryDescendantFace m k) m where
  carrier := geometryCarrier
  nonempty := geometryCarrier_nonempty
  mono := geometryCarrier_mono
  proper := geometryCarrier_proper
  initialLabel := boundaryVertexOrderHom (D.facePosetLastVertex ≫ D.shellLabels geom)
  initial_mem a := by
    apply (geometryCarrier_mem a _).mpr
    let p := D.facePosetLastVertex.app (op (SimplexCategory.mk 0)) (orderedNerveVertex a)
    refine ⟨D.lastOfFace a,D.lastOfFace_mem a,?_⟩
    exact D.shellLabels_vertex_positive geom p

/-- A genuine simplicial boundary prism from the actual native-grid
shell factor on the ordered inclusion-face poset to the canonical
geometric carrier-max labelling. Every prism slot remains in its
own original proper face, so all original old boundaries are kept. -/
noncomputable def carrierPrism
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    orderedNerve.{u} (BoundaryDescendantFace m k × Fin 2) ⟶ (SSet.boundary.{u} (m+1)).toSSet :=
  (D.carrierPrismData geom).standardBoundaryPrism

theorem carrierPrism_start
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    OrdinalCarrierData.endpoint 0 ≫ D.carrierPrism geom =
      D.facePosetLastVertex ≫ D.shellLabels geom := by
  apply NatTrans.ext
  funext a p
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact ((D.carrierPrismData geom).standardBoundaryPrism_app_initial p i).trans
    ((orderedBoundary_app_vertex (D.facePosetLastVertex ≫ D.shellLabels geom) p i).symm)

theorem carrierPrism_end_vertex
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (BoundaryDescendantFace m k)).obj a)
    (i : Fin (a.unop.len+1)) :
    (stdSimplex.objEquiv ((OrdinalCarrierData.endpoint 1 ≫ D.carrierPrism geom).app a p).val).toOrderHom i =
      (geometryCarrier (p.down i)).max' (geometryCarrier_nonempty (p.down i)) :=
  (D.carrierPrismData geom).standardBoundaryPrism_app_canonical p i

end ExactFacetSubdivisionTags
end SSet
