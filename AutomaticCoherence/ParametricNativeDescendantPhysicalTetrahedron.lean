module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantTowerErasure

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {m : Nat}
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instParametricNativeDescendantPhysicalTetrahedronLocalB1 (k : Nat) : LinearOrder (L (m+1) k) := stageOrder (m+1) k

abbrev PhysicalFace (k : Nat) := (PairAt (m+1) (k+1)).BottomVertex

def activeFaceEmbedding {k : Nat} (F : PhysicalFace (m:=m) k) :
    ↥F.val.val ↪ ActiveVertex (m+1) (k+1) where
  toFun j := ⟨j.val,by
    obtain ⟨S,hS,hF⟩ := F.property
    exact ⟨S,hS,hF j.property⟩⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun v : ActiveVertex (m+1) (k+1) => v.val) e)

def activeFaceSet {k : Nat} (F : PhysicalFace (m:=m) k) : Finset (ActiveVertex (m+1) (k+1)) := by
  classical
  exact (Finset.univ : Finset ↥F.val.val).map (activeFaceEmbedding F)

theorem mem_activeFaceSet {k : Nat} (F : PhysicalFace (m:=m) k) (v : ActiveVertex (m+1) (k+1)) :
    v∈activeFaceSet F ↔ v.val∈F.val.val := by
  classical
  constructor
  · intro h
    obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
    exact (congrArg (fun v : ActiveVertex (m+1) (k+1) => v.val) e) ▸ j.property
  · intro h
    exact Finset.mem_map.mpr ⟨⟨v.val,h⟩,Finset.mem_univ _,Subtype.ext rfl⟩

theorem activeFaceSet_nonempty {k : Nat} (F : PhysicalFace (m:=m) k) : (activeFaceSet F).Nonempty := by
  obtain ⟨j,hj⟩ := F.val.property
  let v := activeFaceEmbedding F ⟨j,hj⟩
  exact ⟨v,(mem_activeFaceSet F v).mpr hj⟩

def physicalFace {k : Nat} : PhysicalFace (m:=m) k →o DescendantFace m k where
  toFun F := ⟨activeFaceSet F,activeFaceSet_nonempty F,by
    obtain ⟨S,hS,hF⟩ := F.property
    exact ⟨S,hS,fun a ha => hF ((mem_activeFaceSet F a).mp ha)⟩⟩
  monotone' := by
    intro a b h
    change a.val.val⊆b.val.val at h
    change activeFaceSet a⊆activeFaceSet b
    exact fun v hv => (mem_activeFaceSet b v).mpr (h ((mem_activeFaceSet a v).mp hv))

def physicalBoundaryFace {k : Nat} (F : PhysicalFace (m:=m) k) (mark : (PairAt (m+1) (k+1)).marked F.val.val) :
    BoundaryDescendantFace m k :=
  ⟨activeFaceSet F,activeFaceSet_nonempty F,by
    obtain ⟨i,S,hS,hF⟩ := mark
    exact ⟨i,S,hS,fun a ha => hF ((mem_activeFaceSet F a).mp ha)⟩⟩

def actualGrid (k : Nat) : (Top.{u} (m+1) (k+1+1)).toSSet ⟶ orderedNerve.{u} (DescendantFace m k) :=
  toPreviousBottom (k+1) ≫ orderedNerveMap physicalFace

def actualBoundaryGrid (k : Nat) :
    (Marked.{u} (m+1) (k+1+1)).toSSet ⟶ orderedNerve.{u} (BoundaryDescendantFace m k) where
  app a := ↾fun p => by
    let q := (toPreviousBottomMarked (k+1)).app a p
    have mark (i : Fin (a.unop.len+1)) : (PairAt (m+1) (k+1)).marked (q.val.down i).val.val :=
      (PairAt (m+1) (k+1)).marked_down q.property (q.val.down.monotone (Fin.le_last i))
    refine ULift.up ⟨fun i => physicalBoundaryFace (q.val.down i) (mark i),?_⟩
    intro i j h
    exact physicalFace.monotone (q.val.down.monotone h)
  naturality _ _ _ := rfl

theorem actualGrid_boundary (k : Nat) :
    (Marked.{u} (m+1) (k+1+1)).ι ≫ actualGrid (m:=m) k =
      actualBoundaryGrid (m:=m) k ≫ orderedNerveMap boundaryFaceInto := rfl

end
end SSet.NativeParametricDescendantPairs
