module

public import Mathlib
public import AutomaticCoherence.NativeDescendantPairs

@[expose] public section

open SSet.NativeDescendantPairs (descendant_card)

open CategoryTheory Opposite
namespace SSet.NativeTriangleDescendants
universe u
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open NativeSubdivisionCylinder

abbrev L (k : Nat) := Label (Fin 3) k

def supported (S : Finset (Fin 3)) (k : Nat) (T : Finset (L k)) : Prop :=
  ∃ W, Descendant S k W ∧ T⊆W

theorem supported_down {S : Finset (Fin 3)} {k : Nat} {A B : Finset (L k)}
    (h : supported S k B) (sub : A⊆B) : supported S k A := by
  obtain ⟨W,hw,hB⟩ := h
  exact ⟨W,hw,sub.trans hB⟩

theorem supported_base_mono {S T : Finset (Fin 3)} {k : Nat} {A : Finset (L k)}
    (h : supported S k A) (sub : S⊆T) : supported T k A := by
  obtain ⟨W,hw,hB⟩ := h
  cases k with
  | zero =>
    change W=S at hw
    exact ⟨T,rfl,hB.trans (hw ▸ sub)⟩
  | succ k => exact ⟨W,hw.mono sub,hB⟩

def PairAt (k : Nat) : SourcePair (L k) where
  allowed := supported Finset.univ k
  marked := fun T => ∃ i : Fin 3, supported ({i}ᶜ : Finset (Fin 3)) k T
  allowed_down := supported_down
  marked_down := fun ⟨i,h⟩ sub => ⟨i,supported_down h sub⟩
  dimension := by
    intro A h
    obtain ⟨W,hw,sub⟩ := h
    exact (Finset.card_le_card sub).trans ((descendant_card Finset.univ k W hw).trans (by simp))

theorem next_supported_iff {S : Finset (Fin 3)} {k : Nat} [DecidableEq (L k)]
    {T : Finset (Finset (L k))}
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

end SSet.NativeTriangleDescendants
