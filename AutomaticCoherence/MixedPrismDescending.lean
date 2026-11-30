module

public import Mathlib
public import AutomaticCoherence.MixedPrismFacetData

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

def sideFits {n : Nat} (i k : Fin (n+1)) (p : P n) : Prop :=
  p.1 ≠ i ∧ fits k p

def old {n : Nat} (i : Fin (n+1)) (A B : Fin (n+1) → Prop) (S : Finset (P n)) : Prop :=
  initial i S ∨ (∃ l, A l ∧ ∀ p ∈ S, sideFits i l p) ∨ (∃ l, B l ∧ ∀ p ∈ S, fits l p)

theorem old_down {n : Nat} (i : Fin (n+1)) (A B : Fin (n+1) → Prop) :
    ∀ ⦃S T⦄, S ⊆ T → old i A B T → old i A B S := by
  intro S T h e
  rcases e with init | ⟨l,hl,fit⟩ | ⟨l,hl,fit⟩
  · exact Or.inl (initial_down i h init)
  · exact Or.inr (Or.inl ⟨l,hl,fun p hp => fit p (h hp)⟩)
  · exact Or.inr (Or.inr ⟨l,hl,fun p hp => fit p (h hp)⟩)

theorem coordinate_lower_facet {n : Nat} (k x : Fin (n+1)) :
    ∃ p ∈ fullFacet k (lowerPivot k), p.1=x := by
  by_cases hx : x < k
  · refine ⟨(x,0),(fullFacet_mem _ _ _).mpr ⟨Or.inl ⟨rfl,hx.le⟩,?_⟩,rfl⟩
    rw [pivotSlot_lower]
    exact fun e => (ne_of_lt hx) (congrArg Prod.fst e)
  · refine ⟨(x,1),(fullFacet_mem _ _ _).mpr ⟨Or.inr ⟨rfl,le_of_not_gt hx⟩,?_⟩,rfl⟩
    rw [pivotSlot_lower]
    exact fun e => (show (1 : Fin 2) ≠ 0 by decide) (congrArg Prod.snd e)

theorem coordinate_upper_facet {n : Nat} (k x : Fin (n+1)) :
    ∃ p ∈ fullFacet k (upperPivot k), p.1=x := by
  by_cases hx : k < x
  · refine ⟨(x,1),(fullFacet_mem _ _ _).mpr ⟨Or.inr ⟨rfl,hx.le⟩,?_⟩,rfl⟩
    rw [pivotSlot_upper]
    exact fun e => (ne_of_gt hx) (congrArg Prod.fst e)
  · refine ⟨(x,0),(fullFacet_mem _ _ _).mpr ⟨Or.inl ⟨rfl,le_of_not_gt hx⟩,?_⟩,rfl⟩
    rw [pivotSlot_upper]
    exact fun e => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.snd e)

theorem fullFacet_lower_not_old {n : Nat} (i k j : Fin (n+1)) (jk : j < k)
    (A : Fin (n+1) → Prop) :
    ¬old i A (fun l => k < l) (fullFacet k (lowerPivot k)) := by
  have hlow : (j,0) ∈ fullFacet k (lowerPivot k) := by
    apply (fullFacet_mem _ _ _).mpr
    rw [pivotSlot_lower]
    exact ⟨Or.inl ⟨rfl,jk.le⟩,fun e => (ne_of_lt jk) (congrArg Prod.fst e)⟩
  have upp : (k,1) ∈ fullFacet k (lowerPivot k) := by
    apply upper_mem
    intro e
    have ee : k.val = k.val+1 := congrArg Fin.val e
    omega
  rintro ((⟨x,_,miss⟩ | ⟨t,const⟩) | ⟨l,_,fit⟩ | ⟨l,kl,fit⟩)
  · obtain ⟨p,pm,eq⟩ := coordinate_lower_facet k x
    exact miss p pm eq
  · exact (show (0 : Fin 2) ≠ 1 by decide) ((const _ hlow).trans (const _ upp).symm)
  · obtain ⟨p,pm,eq⟩ := coordinate_lower_facet k i
    exact (fit p pm).1 eq
  · rcases fit _ upp with ⟨e,_⟩ | ⟨_,le⟩
    · exact (show (1 : Fin 2) ≠ 0 by decide) e
    · exact (not_le_of_gt kl) le

theorem fullFacet_upper_not_old {n : Nat} (i k j : Fin (n+1)) (kj : k < j)
    (A : Fin (n+1) → Prop) :
    ¬old i A (fun l => l < k ∨ j < l) (fullFacet k (upperPivot k)) := by
  have hupp : (j,1) ∈ fullFacet k (upperPivot k) := by
    apply (fullFacet_mem _ _ _).mpr
    rw [pivotSlot_upper]
    exact ⟨Or.inr ⟨rfl,kj.le⟩,fun e => (ne_of_gt kj) (congrArg Prod.fst e)⟩
  have low : (k,0) ∈ fullFacet k (upperPivot k) := by
    apply lower_mem
    intro e
    have ee : k.val+1 = k.val := congrArg Fin.val e
    omega
  rintro ((⟨x,_,miss⟩ | ⟨t,const⟩) | ⟨l,_,fit⟩ | ⟨l,lk|jl,fit⟩)
  · obtain ⟨p,pm,eq⟩ := coordinate_upper_facet k x
    exact miss p pm eq
  · exact (show (0 : Fin 2) ≠ 1 by decide) ((const _ low).trans (const _ hupp).symm)
  · obtain ⟨p,pm,eq⟩ := coordinate_upper_facet k i
    exact (fit p pm).1 eq
  · rcases fit _ low with ⟨_,le⟩ | ⟨e,_⟩
    · exact (not_le_of_gt lk) le
    · exact (show (0 : Fin 2) ≠ 1 by decide) e
  · rcases fit _ hupp with ⟨e,_⟩ | ⟨_,le⟩
    · exact (show (1 : Fin 2) ≠ 0 by decide) e
    · exact (not_le_of_gt jl) le

end SSet.MixedPrism
