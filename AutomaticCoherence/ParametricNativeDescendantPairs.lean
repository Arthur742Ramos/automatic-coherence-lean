module

public import Mathlib
public import AutomaticCoherence.BoundedNativeSubdivisionRelativeErasure

@[expose] public section

open CategoryTheory Opposite
namespace SSet.NativeParametricDescendantPairs
universe u
variable {n : Nat}
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open NativeSubdivisionCylinder

theorem faceChain_card {α : Type} (T : Finset α) (W : Finset (Finset α))
    (h : FaceChain T W) : W.card ≤ T.card := by
  classical
  rw [←Finset.card_range T.card]
  apply Finset.card_le_card_of_injOn (fun F : Finset α => F.card-1)
  · intro F hF
    exact Finset.mem_range.mpr (by
      change F.card-1 < T.card
      have ne := (h.2.1 F hF).1.card_pos
      have le := Finset.card_le_card (h.2.1 F hF).2
      omega)
  · intro F hF G hG eq
    change F.card-1=G.card-1 at eq
    have neF := (h.2.1 F hF).1.card_pos
    have neG := (h.2.1 G hG).1.card_pos
    have same : F.card=G.card := by omega
    rcases h.2.2 F hF G hG with sub | sub
    · exact Finset.eq_of_subset_of_card_le sub same.ge
    · exact (Finset.eq_of_subset_of_card_le sub same.le).symm

theorem descendant_card {α : Type} (S : Finset α) (k : Nat)
    (T : Finset (Label α k)) (h : Descendant S k T) : T.card ≤ S.card := by
  induction k with
  | zero =>
    change T=S at h
    exact le_of_eq (congrArg Finset.card h)
  | succ k ih =>
    obtain ⟨W,prior,chain⟩ := h
    exact (faceChain_card W T chain).trans (ih W prior)

abbrev L (n k : Nat) := Label (Fin (n+1)) k

def supported (S : Finset (Fin (n+1))) (k : Nat) (T : Finset (L n k)) : Prop :=
  ∃ W, Descendant S k W ∧ T⊆W

theorem supported_down {S : Finset (Fin (n+1))} {k : Nat} {A B : Finset (L n k)}
    (h : supported S k B) (sub : A⊆B) : supported S k A := by
  obtain ⟨W,hw,hB⟩ := h
  exact ⟨W,hw,sub.trans hB⟩

theorem supported_base_mono {S T : Finset (Fin (n+1))} {k : Nat} {A : Finset (L n k)}
    (h : supported S k A) (sub : S⊆T) : supported T k A := by
  obtain ⟨W,hw,hB⟩ := h
  cases k with
  | zero =>
    change W=S at hw
    exact ⟨T,rfl,hB.trans (hw ▸ sub)⟩
  | succ k => exact ⟨W,hw.mono sub,hB⟩

def PairAt (n k : Nat) : BoundedSourcePair (L n k) where
  allowed := supported Finset.univ k
  marked := fun T => ∃ i : Fin (n+1), supported ({i}ᶜ : Finset (Fin (n+1))) k T
  allowed_down := supported_down
  marked_down := fun ⟨i,h⟩ sub => ⟨i,supported_down h sub⟩
  bound := n+1
  dimension := by
    intro A h
    obtain ⟨W,hw,sub⟩ := h
    exact (Finset.card_le_card sub).trans ((descendant_card Finset.univ k W hw).trans (by simp))

theorem next_supported_iff {S : Finset (Fin (n+1))} {k : Nat} [DecidableEq (L n k)]
    {T : Finset (Finset (L n k))}
    (ne : T.Nonempty) :
    supported S (k+1) T ↔
      (∀ A∈T, A.Nonempty) ∧
      (∀ A∈T, ∀ B∈T, A⊆B ∨ B⊆A) ∧
      supported S k (T.biUnion id) := by
  constructor
  · rintro ⟨W,⟨V,prev,chain⟩,sub⟩
    refine ⟨fun A hA => (chain.2.1 A (sub hA)).1,
      fun A hA B hB => chain.2.2 A (sub hA) B (sub hB),⟨V,prev,?_⟩⟩
    intro i hi
    obtain ⟨A,hT,hA⟩ := Finset.mem_biUnion.mp hi
    exact (chain.2.1 A (sub hT)).2 hA
  · rintro ⟨nonempty,comp,⟨V,prev,sub⟩⟩
    have chain : FaceChain V T := ⟨ne,fun A hA => ⟨nonempty A hA,fun i hi =>
      sub (Finset.mem_biUnion.mpr ⟨A,hA,hi⟩)⟩,comp⟩
    exact ⟨T,⟨V,prev,chain⟩,Finset.Subset.rfl⟩

end SSet.NativeParametricDescendantPairs
