module

public import Mathlib
public import AutomaticCoherence.ParametricNativeTetraClassStagePrisms
public import AutomaticCoherence.OrderedDescendantFacetHomeomorphism

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {m : Nat}
open NativeSubdivisionCylinder SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open private Stock stockDimension stockChart stockChar stockCard sortedStock sortedStock_mem stock_geometric_preimage from OrderedDescendantGridHomeomorphism

noncomputable section
local instance (k : Nat) : LinearOrder (L (m+1) k) := stageOrder (m+1) k

def stageActiveOrder (k : Nat) : LinearOrder (ActiveVertex (m+1) (k+1)) := by
  letI : LinearOrder (Label (Fin (m+2)) (k+1)) := stageOrder (m+1) (k+1)
  exact LinearOrder.lift' (fun x => x.val : ActiveVertex (m+1) (k+1) → L (m+1) (k+1)) Subtype.val_injective

def activeGrid (k : Nat) : SSet.{u} := orderedDescendantSSet (m+1) k (stageActiveOrder (m:=m) k)

def toActiveGrid (k : Nat) : (Top.{u} (m+1) (k+1)).toSSet ⟶ activeGrid (m:=m) k where
  app a := ↾fun p => by
    classical
    letI := stageActiveOrder (m:=m) k
    let T := p.property.choose
    have dT : Descendant Finset.univ (k+1) T := p.property.choose_spec.1
    have sub : BoundedSourcePair.pointSupport p.val ⊆ T := p.property.choose_spec.2
    have h (i : Fin (a.unop.len+1)) : p.val.down i∈T :=
      sub ((BoundedSourcePair.pointSupport_mem p.val _).mpr ⟨i,rfl⟩)
    exact ULift.up ⟨⟨fun i => ⟨p.val.down i,⟨T,dT,h i⟩⟩,p.val.down.monotone⟩,⟨T,dT,h⟩⟩
  naturality _ _ _ := rfl

def fromActiveGrid (k : Nat) : activeGrid.{u} (m:=m) k ⟶ (Top.{u} (m+1) (k+1)).toSSet where
  app a := ↾fun p => by
    letI := stageActiveOrder (m:=m) k
    let q : (orderedNerve.{u} (L (m+1) (k+1))).obj a :=
      ULift.up ⟨fun j => (p.down.val j).val,p.down.val.monotone⟩
    refine ⟨q,?_⟩
    obtain ⟨T,dT,ht⟩ := p.down.property
    refine ⟨T,dT,?_⟩
    intro x hx
    obtain ⟨j,e⟩ := (BoundedSourcePair.pointSupport_mem q x).mp hx
    exact e ▸ ht j
  naturality _ _ _ := rfl

def activeGridIso (k : Nat) : (Top.{u} (m+1) (k+1)).toSSet ≅ activeGrid (m:=m) k where
  hom := toActiveGrid (m:=m) k
  inv := fromActiveGrid (m:=m) k
  hom_inv_id := rfl
  inv_hom_id := by
    letI := stageActiveOrder (m:=m) k
    apply NatTrans.ext
    funext a p
    apply ULift.ext
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    exact Subtype.ext rfl

def stageHomeomorph (k : Nat) : SSet.nnToTop.obj ((Top.{u} (m+1) (k+1)).toSSet) ≃ₜ (mk (m+1)).toTopObj :=
  (TopCat.homeoOfIso (SSet.nnToTop.mapIso (activeGridIso (m:=m) k))).trans
    (orderedGridHomeomorph (stageActiveOrder (m:=m) k))

def stageFacet (k : Nat) (i : Fin (m+2)) : (Top.{u} (m+1) k).toSSet.Subcomplex where
  obj a := {p | supported ({i}ᶜ : Finset (Fin (m+2))) k (BoundedSourcePair.pointSupport p.val)}
  map f := by
    intro p h
    apply supported_down h
    intro j hj
    obtain ⟨s,hs⟩ := (BoundedSourcePair.pointSupport_mem _ j).mp hj
    exact (BoundedSourcePair.pointSupport_mem _ j).mpr ⟨f.unop.toOrderHom s,hs⟩

def stageFacetIntoMarked (k : Nat) (i : Fin (m+2)) :
    (stageFacet.{u} (m:=m) k i).toSSet ⟶ (Marked.{u} (m+1) k).toSSet where
  app _ := ↾fun p => ⟨p.val,⟨i,p.property⟩⟩
  naturality _ _ _ := rfl

theorem stageHomeomorph_chart (k d : Nat) (p : (Top.{u} (m+1) (k+1)).toSSet.obj (op (mk d)))
    (w : (mk d).toTopObj) :
    stageHomeomorph.{u} (m:=m) k ((Top.{u} (m+1) (k+1)).toSSet.characteristicMapAt _ p w) =
      affineBlend w (fun j => (((toActiveGrid.{u} (m:=m) k).app _ p).down.val j).coord) := by
  unfold stageHomeomorph
  change orderedGridHomeomorph (stageActiveOrder (m:=m) k)
    (SSet.nnToTop.map (toActiveGrid (m:=m) k) ((Top.{u} (m+1) (k+1)).toSSet.characteristicMapAt _ p w))=_
  rw [orderedGridHomeomorph_toFun]
  rw [characteristicMapAt_map]
  exact orderedGridCoordinates_chart _ _ _

theorem stageHomeomorph_on_facet (k : Nat) (i : Fin (m+2))
    (p : SSet.nnToTop.obj (stageFacet.{u} (m:=m) (k+1) i).toSSet) :
    (stageHomeomorph.{u} (m:=m) k (SSet.nnToTop.map (stageFacet.{u} (m:=m) (k+1) i).ι p)).val i=0 := by
  obtain ⟨d,C,w,rfl⟩ := (stageFacet.{u} (m:=m) (k+1) i).toSSet.exists_characteristic_preimage p
  rw [characteristicMapAt_map]
  change (stageHomeomorph.{u} (m:=m) k ((Top.{u} (m+1) (k+1)).toSSet.characteristicMapAt (mk d) C.val w)).val i=0
  rw [stageHomeomorph_chart]
  obtain ⟨T,dT,sub⟩ := C.property
  change (∑ j : Fin (d+1), w.val j*(((toActiveGrid.{u} (m:=m) k).app _ C.val).down.val j).coord.val i)=0
  apply Finset.sum_eq_zero
  intro j _
  let v := ((toActiveGrid.{u} (m:=m) k).app _ C.val).down.val j
  have mem : v.val∈T := sub ((BoundedSourcePair.pointSupport_mem C.val.val _).mpr ⟨j,rfl⟩)
  have zero : v.coord.val i=0 := standardCell_on_deleted_vertex i dT (v.coord_mem mem)
  rw [zero,mul_zero]

/-- The top-stage geometry recognizes a true named facet exactly. -/
theorem stage_facet_iff (k : Nat) (z : SSet.nnToTop.obj (Top.{u} (m+1) (k+1)).toSSet) (i : Fin (m+2)) :
    (stageHomeomorph.{u} (m:=m) k z).val i=0 ↔ z∈Set.range (SSet.nnToTop.map (stageFacet.{u} (m:=m) (k+1) i).ι) := by
  constructor
  · intro h
    let q := stageHomeomorph.{u} (m:=m) k z
    obtain ⟨T,dT,hT⟩ := standardFace_cover_at_depth (m+1) (k+1) q ({i}ᶜ : Finset (Fin (m+2))) (fun j hj => by
      have e : j=i := by simpa using hj
      simpa only [e] using h)
    let U : Stock (m+1) k := ⟨T,dT.mono (Finset.subset_univ _)⟩
    let P := stockChart.{u} (stageActiveOrder (m:=m) k) U
    obtain ⟨w,eq⟩ := stock_geometric_preimage.{u} (stageActiveOrder (m:=m) k) U q hT
    let C := (fromActiveGrid.{u} (m:=m) k).app (op (mk (stockDimension U))) P
    have mem : C∈(stageFacet.{u} (m:=m) (k+1) i).obj _ := by
      refine ⟨T,dT,?_⟩
      intro x hx
      obtain ⟨j,e⟩ := (BoundedSourcePair.pointSupport_mem C.val x).mp hx
      letI := stageActiveOrder (m:=m) k
      have V := (sortedStock_mem U _).mp (((sortedStock U).orderIsoOfFin (stockCard U) j).property)
      exact e ▸ V
    refine ⟨(stageFacet.{u} (m:=m) (k+1) i).toSSet.characteristicMapAt _ ⟨C,mem⟩ w,?_⟩
    apply (stageHomeomorph.{u} (m:=m) k).injective
    rw [characteristicMapAt_map]
    change orderedGridCoordinates (stageActiveOrder (m:=m) k)
      (SSet.nnToTop.map (toActiveGrid (m:=m) k) ((Top.{u} (m+1) (k+1)).toSSet.characteristicMapAt _ C w))=q
    rw [characteristicMapAt_map]
    exact eq
  · rintro ⟨y,rfl⟩
    exact stageHomeomorph_on_facet k i y

end
end SSet.NativeParametricDescendantPairs
