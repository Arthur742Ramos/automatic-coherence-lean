module

public import Mathlib
public import AutomaticCoherence.NativePrismGridLayer

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeOrdinaryPrism
universe u
variable {P : Type} [PartialOrder P]

structure GridFrame (B : Set P) (n : Nat) where
  support : Finset P
  chain : IsChain support
  card_eq : support.card=n+1
  unmarked : ∃ x∈support, x∉B

noncomputable def GridFrame.ordinal {B : Set P} {n : Nat} (D : GridFrame B n) :
    Fin (n+1) ≃o ↥D.support :=
  D.card_eq ▸ chainIso D.support D.chain

theorem GridFrame.unmarked_restrict {B : Set P} {n : Nat} (D : GridFrame B n)
    {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (P×Fin 2)).obj a)
    (sub : sourceSupport p⊆D.support) (old : p∈(gridLayer B n).obj a) :
    (ungridChart D.ordinal).app a (restrictChain p sub) ∈ (layer n (n+1)).obj a := by
  apply (layer_first _).mpr
  change (∃ j : Fin (n+1), ∀ i, D.ordinal.symm (⟨(p.down i).1,_⟩ : ↥D.support) ≠ j) ∨
    ∀ i, (p.down i).2=0
  have notAll (x : P) (hx : x∈D.support) (missing : x∉sourceSupport p) :
      ∃ j : Fin (n+1), ∀ i, D.ordinal.symm (⟨(p.down i).1,sub ((sourceSupport_mem p _).mpr ⟨i,rfl⟩)⟩ : ↥D.support) ≠ j := by
    refine ⟨D.ordinal.symm ⟨x,hx⟩,fun i e => missing ?_⟩
    exact (sourceSupport_mem p x).mpr ⟨i,congrArg Subtype.val (D.ordinal.symm.injective e)⟩
  rcases old with bottom | boundary | small
  · exact Or.inr bottom
  · obtain ⟨x,hx,hn⟩ := D.unmarked
    exact Or.inl (notAll x hx (fun hm => by
      obtain ⟨i,e⟩ := (sourceSupport_mem p x).mp hm
      exact hn (e ▸ boundary i)))
  · have proper : sourceSupport p ⊂ D.support :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => by rw [h,D.card_eq] at small; omega⟩
    obtain ⟨x,hx,hmiss⟩ := Finset.exists_of_ssubset proper
    exact Or.inl (notAll x hx hmiss)

theorem gridFrame_new {B : Set P} {n : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a)
    (newer : p∈(gridLayer B (n+1)).obj a) (old : p∉(gridLayer B n).obj a) :
    ∃ D : GridFrame B n, D.support = sourceSupport p := by
  have upper : (sourceSupport p).card ≤ n+1 := by
    rcases newer with h|h|h
    · exact False.elim (old (Or.inl h))
    · exact False.elim (old (Or.inr (Or.inl h)))
    · exact h
  have lower : ¬ (sourceSupport p).card ≤ n := fun h => old (Or.inr (Or.inr h))
  have notMarked : ¬ ∀ i, (p.down i).1∈B := fun h => old (Or.inr (Or.inl h))
  push_neg at notMarked
  obtain ⟨i,hi⟩ := notMarked
  exact ⟨⟨sourceSupport p,sourceSupport_chain p,by omega,
    ⟨(p.down i).1,(sourceSupport_mem p _).mpr ⟨i,rfl⟩,hi⟩⟩,rfl⟩

theorem GridFrame.support_ext {B : Set P} {n : Nat} {D E : GridFrame B n}
    (h : D.support=E.support) : D=E := by
  cases D
  cases E
  cases h
  rfl

end SSet.NativeOrdinaryPrism
