module

public import Mathlib
public import AutomaticCoherence.NativePrismGridExtension

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

/-- All physical faces in the chosen native grid, ordered solely by
literal source vertex-set inclusion. -/
def DescendantFace (m k : Nat) : Type :=
  {v : Finset (ActiveVertex (m+1) (k+1)) //
    v.Nonempty ∧ ∃ (t : Finset (Label (Fin (m+2)) (k+1))),
      Descendant Finset.univ (k+1) t ∧ ∀ a∈v, a.val∈t}

instance {m k : Nat} : PartialOrder (DescendantFace m k) := by
  unfold DescendantFace
  infer_instance

instance {m k : Nat} : Finite (DescendantFace m k) := by
  unfold DescendantFace
  classical
  letI : Fintype (ActiveVertex (m+1) (k+1)) := Fintype.ofFinite _
  infer_instance

def markedDescendantFace (m k : Nat) : Set (DescendantFace m k) :=
  {a | ∃ (i : Fin (m+2)) (t : Finset (Label (Fin (m+2)) (k+1))),
      Descendant ({i}ᶜ : Finset (Fin (m+2))) (k+1) t ∧ ∀ v∈a.val, v.val∈t}

def boundaryFaceInto {m k : Nat} :
    BoundaryDescendantFace m k →o DescendantFace m k where
  toFun p := ⟨p.val,p.property.1,by
    obtain ⟨i,t,ht,sub⟩ := p.property.2
    exact ⟨t,ht.mono (Finset.subset_univ _),sub⟩⟩
  monotone' := fun _ _ h => h

def markedBoundaryFace {m k : Nat} : ↥(markedDescendantFace m k) →o BoundaryDescendantFace m k :=
  ⟨fun p => ⟨p.val.val,p.val.property.1,p.property⟩,fun _ _ h => h⟩

def boundaryFacePrismInto {m k : Nat} :
    orderedNerve.{u} (BoundaryDescendantFace m k×Fin 2) ⟶
      orderedNerve.{u} (DescendantFace m k×Fin 2) :=
  orderedNerveMap (⟨fun p => (boundaryFaceInto p.1,p.2),fun _ _ h =>
    ⟨boundaryFaceInto.monotone h.1,h.2⟩⟩ :
    (BoundaryDescendantFace m k×Fin 2) →o (DescendantFace m k×Fin 2))

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

private noncomputable def lastInteriorFace (a : DescendantFace m k) :
    ActiveVertex (m+1) (k+1) := by
  letI := D.vertexOrder
  exact a.val.max' a.property.1

private theorem lastInteriorFace_mem (a : DescendantFace m k) : D.lastInteriorFace a ∈ a.val := by
  letI := D.vertexOrder
  exact Finset.max'_mem _ _

private theorem lastInteriorFace_mono :
    @Monotone (DescendantFace m k) (ActiveVertex (m+1) (k+1)) _
      D.vertexOrder.toPreorder D.lastInteriorFace := by
  letI := D.vertexOrder
  intro a b h
  change a.val⊆b.val at h
  change a.val.max' a.property.1≤b.val.max' b.property.1
  exact Finset.le_max' _ _ (h (D.lastInteriorFace_mem a))

noncomputable def fullFacePosetLastVertex : orderedNerve.{u} (DescendantFace m k) ⟶ D.source where
  app a := ↾fun p => by
    letI := D.vertexOrder
    let top := p.down (Fin.last a.unop.len)
    have all (i : Fin (a.unop.len+1)) : D.lastInteriorFace (p.down i)∈top.val := by
      have l : p.down i ≤ top := p.down.monotone (Fin.le_last i)
      change (p.down i).val⊆top.val at l
      exact l (D.lastInteriorFace_mem _)
    refine ULift.up ⟨⟨D.lastInteriorFace ∘ p.down,D.lastInteriorFace_mono.comp p.down.monotone⟩,?_⟩
    obtain ⟨t,ht,sub⟩ := top.property.2
    exact ⟨t,ht,fun j => sub _ (all j)⟩
  naturality _ _ _ := rfl

theorem fullFacePosetLastVertex_boundary :
    orderedNerveMap (boundaryFaceInto (m := m) (k := k)) ≫ D.fullFacePosetLastVertex =
      D.facePosetLastVertex ≫ D.sourceBoundary.ι := rfl

end ExactFacetSubdivisionTags
end SSet
