module

public import Mathlib
public import AutomaticCoherence.NativeIntervalStagePrisms
public import AutomaticCoherence.OrderedDescendantFacetHomeomorphism

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeIntervalDescendants
universe u
open NativeSubdivisionCylinder SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open private Stock stockDimension stockChart stockChar stockCard sortedStock sortedStock_mem stock_geometric_preimage from OrderedDescendantGridHomeomorphism

noncomputable section
local instance (k : Nat) : LinearOrder (L k) := stageOrder k

def stageActiveOrder (k : Nat) : LinearOrder (ActiveVertex 1 (k+1)) := by
  letI : LinearOrder (Label (Fin (1+1)) (k+1)) := stageOrder (k+1)
  exact LinearOrder.lift' (fun x => x.val : ActiveVertex 1 (k+1) → L (k+1)) Subtype.val_injective

def activeGrid (k : Nat) : SSet.{u} := orderedDescendantSSet 1 k (stageActiveOrder k)

def toActiveGrid (k : Nat) : (Top.{u} (k+1)).toSSet ⟶ activeGrid k where
  app a := ↾fun p => by
    classical
    letI := stageActiveOrder k
    let T := p.property.choose
    have dT : Descendant Finset.univ (k+1) T := p.property.choose_spec.1
    have sub : SourcePair.pointSupport p.val ⊆ T := p.property.choose_spec.2
    have h (i : Fin (a.unop.len+1)) : p.val.down i∈T :=
      sub ((SourcePair.pointSupport_mem p.val _).mpr ⟨i,rfl⟩)
    exact ULift.up ⟨⟨fun i => ⟨p.val.down i,⟨T,dT,h i⟩⟩,p.val.down.monotone⟩,⟨T,dT,h⟩⟩
  naturality _ _ _ := rfl

def fromActiveGrid (k : Nat) : activeGrid.{u} k ⟶ (Top.{u} (k+1)).toSSet where
  app a := ↾fun p => by
    letI := stageActiveOrder k
    let q : (orderedNerve.{u} (L (k+1))).obj a :=
      ULift.up ⟨fun j => (p.down.val j).val,p.down.val.monotone⟩
    refine ⟨q,?_⟩
    obtain ⟨T,dT,ht⟩ := p.down.property
    refine ⟨T,dT,?_⟩
    intro x hx
    obtain ⟨j,e⟩ := (SourcePair.pointSupport_mem q x).mp hx
    exact e ▸ ht j
  naturality _ _ _ := rfl

def activeGridIso (k : Nat) : (Top.{u} (k+1)).toSSet ≅ activeGrid k where
  hom := toActiveGrid k
  inv := fromActiveGrid k
  hom_inv_id := rfl
  inv_hom_id := by
    letI := stageActiveOrder k
    apply NatTrans.ext
    funext a p
    apply ULift.ext
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    exact Subtype.ext rfl

def stageHomeomorph (k : Nat) : SSet.nnToTop.obj ((Top.{u} (k+1)).toSSet) ≃ₜ (mk 1).toTopObj :=
  (TopCat.homeoOfIso (SSet.nnToTop.mapIso (activeGridIso k))).trans
    (orderedGridHomeomorph (stageActiveOrder k))

def stageFacet (k : Nat) (i : Fin 2) : (Top.{u} k).toSSet.Subcomplex where
  obj a := {p | supported ({i}ᶜ : Finset (Fin 2)) k (SourcePair.pointSupport p.val)}
  map f := by
    intro p h
    apply supported_down h
    intro j hj
    obtain ⟨s,hs⟩ := (SourcePair.pointSupport_mem _ j).mp hj
    exact (SourcePair.pointSupport_mem _ j).mpr ⟨f.unop.toOrderHom s,hs⟩

def stageFacetIntoMarked (k : Nat) (i : Fin 2) :
    (stageFacet.{u} k i).toSSet ⟶ (Marked.{u} k).toSSet where
  app _ := ↾fun p => ⟨p.val,⟨i,p.property⟩⟩
  naturality _ _ _ := rfl

theorem stageHomeomorph_chart (k d : Nat) (p : (Top.{u} (k+1)).toSSet.obj (op (mk d)))
    (w : (mk d).toTopObj) :
    stageHomeomorph.{u} k ((Top.{u} (k+1)).toSSet.characteristicMapAt _ p w) =
      affineBlend w (fun j => (((toActiveGrid.{u} k).app _ p).down.val j).coord) := by
  unfold stageHomeomorph
  change orderedGridHomeomorph (stageActiveOrder k)
    (SSet.nnToTop.map (toActiveGrid k) ((Top.{u} (k+1)).toSSet.characteristicMapAt _ p w))=_
  rw [orderedGridHomeomorph_toFun]
  rw [characteristicMapAt_map]
  exact orderedGridCoordinates_chart _ _ _

theorem stageHomeomorph_on_facet (k : Nat) (i : Fin 2)
    (p : SSet.nnToTop.obj (stageFacet.{u} (k+1) i).toSSet) :
    (stageHomeomorph.{u} k (SSet.nnToTop.map (stageFacet.{u} (k+1) i).ι p)).val i=0 := by
  obtain ⟨d,C,w,rfl⟩ := (stageFacet.{u} (k+1) i).toSSet.exists_characteristic_preimage p
  rw [characteristicMapAt_map]
  change (stageHomeomorph.{u} k ((Top.{u} (k+1)).toSSet.characteristicMapAt (mk d) C.val w)).val i=0
  rw [stageHomeomorph_chart]
  obtain ⟨T,dT,sub⟩ := C.property
  change (∑ j : Fin (d+1), w.val j*(((toActiveGrid.{u} k).app _ C.val).down.val j).coord.val i)=0
  apply Finset.sum_eq_zero
  intro j _
  let v := ((toActiveGrid.{u} k).app _ C.val).down.val j
  have mem : v.val∈T := sub ((SourcePair.pointSupport_mem C.val.val _).mpr ⟨j,rfl⟩)
  have zero : v.coord.val i=0 := standardCell_on_deleted_vertex i dT (v.coord_mem mem)
  rw [zero,mul_zero]

/-- The top-stage geometry recognizes a true named facet exactly. -/
theorem stage_facet_iff (k : Nat) (z : SSet.nnToTop.obj (Top.{u} (k+1)).toSSet) (i : Fin 2) :
    (stageHomeomorph.{u} k z).val i=0 ↔ z∈Set.range (SSet.nnToTop.map (stageFacet.{u} (k+1) i).ι) := by
  constructor
  · intro h
    let q := stageHomeomorph.{u} k z
    obtain ⟨T,dT,hT⟩ := standardFace_cover_at_depth 1 (k+1) q ({i}ᶜ : Finset (Fin 2)) (fun j hj => by
      have e : j=i := by simpa using hj
      simpa only [e] using h)
    let U : Stock 1 k := ⟨T,dT.mono (Finset.subset_univ _)⟩
    let P := stockChart.{u} (stageActiveOrder k) U
    obtain ⟨w,eq⟩ := stock_geometric_preimage.{u} (stageActiveOrder k) U q hT
    let C := (fromActiveGrid.{u} k).app (op (mk (stockDimension U))) P
    have mem : C∈(stageFacet.{u} (k+1) i).obj _ := by
      refine ⟨T,dT,?_⟩
      intro x hx
      obtain ⟨j,e⟩ := (SourcePair.pointSupport_mem C.val x).mp hx
      letI := stageActiveOrder k
      have V := (sortedStock_mem U _).mp (((sortedStock U).orderIsoOfFin (stockCard U) j).property)
      exact e ▸ V
    refine ⟨(stageFacet.{u} (k+1) i).toSSet.characteristicMapAt _ ⟨C,mem⟩ w,?_⟩
    apply (stageHomeomorph.{u} k).injective
    rw [characteristicMapAt_map]
    change orderedGridCoordinates (stageActiveOrder k)
      (SSet.nnToTop.map (toActiveGrid k) ((Top.{u} (k+1)).toSSet.characteristicMapAt _ C w))=q
    rw [characteristicMapAt_map]
    exact eq
  · rintro ⟨y,rfl⟩
    exact stageHomeomorph_on_facet k i y

end
end SSet.NativeIntervalDescendants
