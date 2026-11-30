module

public import Mathlib
public import AutomaticCoherence.MixedPrismSupport

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

def fits {n : Nat} (k : Fin (n+1)) (p : P n) : Prop :=
  (p.2=0 ∧ p.1 ≤ k) ∨ (p.2=1 ∧ k ≤ p.1)

private theorem slot_fit {n : Nat} (k : Fin (n+1)) (l : Fin (n+2)) :
    fits k (pivotSlot k l) := pivotSlot_proj_order k l

theorem pivot_image_iff {n : Nat} (k : Fin (n+1)) (p : P n) :
    p ∈ Finset.univ.image (pivotSlot k) ↔ fits k p := by
  constructor
  · rintro h
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
    exact slot_fit k l
  · rintro (⟨zero,le⟩ | ⟨one,le⟩)
    · exact Finset.mem_image.mpr ⟨⟨p.1.val,by omega⟩,Finset.mem_univ _,by
        have le' : p.1.val ≤ k.val := le
        simp only [pivotSlot,dif_pos le']
        exact Prod.ext (Fin.ext rfl) zero.symm⟩
    · have lk : ¬p.1.val+1 ≤ k.val := by have : k.val ≤ p.1.val := le; omega
      exact Finset.mem_image.mpr ⟨⟨p.1.val+1,by omega⟩,Finset.mem_univ _,by
        simp only [pivotSlot,dif_neg lk,Nat.add_sub_cancel]
        exact Prod.ext (Fin.ext rfl) one.symm⟩

def fullFacet {n : Nat} (k : Fin (n+1)) (z : Fin (n+2)) : Finset (P n) :=
  (Finset.univ.erase z).image (pivotSlot k)

theorem fullFacet_mem {n : Nat} (k : Fin (n+1)) (z : Fin (n+2)) (p : P n) :
    p ∈ fullFacet k z ↔ fits k p ∧ p ≠ pivotSlot k z := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact ⟨slot_fit k x,fun e => (Finset.mem_erase.mp hx).1 (pivotSlot_inj k e)⟩
  · rintro ⟨hf,hn⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ((pivot_image_iff k p).mpr hf)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr
      ⟨fun e => hn (congrArg (pivotSlot k) e),Finset.mem_univ _⟩,rfl⟩

theorem lower_mem {n : Nat} {k : Fin (n+1)} {z : Fin (n+2)}
    (h : z ≠ lowerPivot k) : (k,0) ∈ fullFacet k z := by
  rw [← pivotSlot_lower k]
  exact Finset.mem_image.mpr ⟨lowerPivot k,Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩,rfl⟩

theorem upper_mem {n : Nat} {k : Fin (n+1)} {z : Fin (n+2)}
    (h : z ≠ upperPivot k) : (k,1) ∈ fullFacet k z := by
  rw [← pivotSlot_upper k]
  exact Finset.mem_image.mpr ⟨upperPivot k,Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩,rfl⟩

def initial {n : Nat} (hole : Fin (n+1)) (S : Finset (P n)) : Prop :=
  (∃ x, x ≠ hole ∧ ∀ p ∈ S, p.1 ≠ x) ∨ ∃ t, ∀ p ∈ S, p.2=t

theorem initial_down {n : Nat} (hole : Fin (n+1)) :
    ∀ ⦃S T⦄, S ⊆ T → initial hole T → initial hole S := by
  intro S T sub h
  rcases h with ⟨x,ne,miss⟩ | ⟨t,con⟩
  · exact Or.inl ⟨x,ne,fun p hp => miss p (sub hp)⟩
  · exact Or.inr ⟨t,fun p hp => con p (sub hp)⟩

theorem fullFacet_other_initial {n : Nat} {k hole : Fin (n+1)} {z : Fin (n+2)}
    (hl : z ≠ lowerPivot k) (hu : z ≠ upperPivot k)
    (ih : (pivotSlot k z).1 ≠ hole) : initial hole (fullFacet k z) := by
  exact Or.inl ⟨(pivotSlot k z).1,ih,fun p hp eq => by
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hp
    exact ((fullFacet_mem k z _).mp hp).2 (congrArg (pivotSlot k) (pivotProjUnique k hl hu eq))⟩

theorem lower_facet_previous {n : Nat} (k : Fin (n+1)) (h : 0 < k.val)
    {p : P n} (hp : p ∈ fullFacet k (lowerPivot k)) :
    fits (⟨k.val-1,by omega⟩ : Fin (n+1)) p := by
  obtain ⟨hf,ne⟩ := (fullFacet_mem k (lowerPivot k) p).mp hp
  rw [pivotSlot_lower] at ne
  rcases hf with ⟨zero,le⟩ | ⟨one,le⟩
  · left; refine ⟨zero,?_⟩
    have neq : p.1 ≠ k := fun e => ne (Prod.ext e zero)
    have lt := lt_of_le_of_ne le neq
    change p.1.val ≤ k.val-1
    exact Nat.le_sub_one_of_lt lt
  · right; exact ⟨one,by change k.val-1 ≤ p.1.val; have : k.val ≤ p.1.val := le; omega⟩

theorem upper_facet_next {n : Nat} (k : Fin (n+1)) (h : k.val < n)
    {p : P n} (hp : p ∈ fullFacet k (upperPivot k)) :
    fits (⟨k.val+1,by omega⟩ : Fin (n+1)) p := by
  obtain ⟨hf,ne⟩ := (fullFacet_mem k (upperPivot k) p).mp hp
  rw [pivotSlot_upper] at ne
  rcases hf with ⟨zero,le⟩ | ⟨one,le⟩
  · left; exact ⟨zero,by change p.1.val ≤ k.val+1; have : p.1.val ≤ k.val := le; omega⟩
  · right; refine ⟨one,?_⟩
    have neq : k ≠ p.1 := fun e => ne (Prod.ext e.symm one)
    have lt := lt_of_le_of_ne le neq
    exact lt

end SSet.MixedPrism
