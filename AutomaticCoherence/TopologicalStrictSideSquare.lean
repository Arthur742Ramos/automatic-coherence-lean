module

public import Mathlib
public import AutomaticCoherence.BoundaryNDRHomotopyExtension
public import AutomaticCoherence.BoundaryNDRProductUnion

@[expose] public section

open scoped unitInterval
namespace SSet.BoundaryNDR
open unitInterval
variable {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y] {A : Set T}
variable (E : SSet.BoundaryNDR T A)

private def ends : Set I := {s | s=0 ∨ s=1}

private def marked : Set (I×T) := {p | p.1 ∈ ends ∨ p.2 ∈ A}

private noncomputable def markedNDR : SSet.BoundaryNDR (I×T) (marked (A:=A)) := by
  exact intervalEnds.productUnion E

/-- Correct one entire cap of a continuous prism while preserving the
opposite cap and the original side pointwise, without retiming the side. -/
theorem correct_start_preserving_side
    (E : SSet.BoundaryNDR T A)
    (W : C(I×T,Y)) (L : C(I×T,Y))
    (initial : ∀ x, L (0,x)=W (0,x))
    (fixed : ∀ r x, x∈A → L (r,x)=W (0,x)) :
    ∃ V : C(I×T,Y),
      (∀ x, V (0,x)=L (1,x)) ∧ (∀ x, V (1,x)=W (1,x)) ∧
      (∀ s x, x∈A → V (s,x)=W (s,x)) := by
  classical
  let M := marked (A:=A)
  let l := fun p : I×M => L (p.1,p.2.val.2)
  let w := fun p : I×M => W p.2.val
  let F := fun p : I×M => if p.2.val.1=0 then l p else w p
  let C₀ : Set (I×M) := {p | p.2.val.1=0}
  let C₁ : Set (I×M) := {p | p.2.val.1=1}
  let Cₐ : Set (I×M) := {p | p.2.val.2∈A}
  have ct : Continuous (fun p : I×M => p.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cx : Continuous (fun p : I×M => p.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have cl : Continuous l := L.continuous.comp (continuous_fst.prodMk cx)
  have cw : Continuous w := W.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have c₀ : IsClosed C₀ := isClosed_singleton.preimage ct
  have c₁ : IsClosed C₁ := isClosed_singleton.preimage ct
  have cₐ : IsClosed Cₐ := E.isClosed.preimage cx
  have h₀ : ∀ p ∈ C₀, F p=l p := fun p hp => if_pos hp
  have h₁ : ∀ p ∈ C₁, F p=w p := by
    intro p hp
    apply if_neg
    intro h
    exact zero_ne_one (h.symm.trans hp)
  have hₐ : ∀ p ∈ Cₐ, F p=w p := by
    intro p hp
    by_cases h : p.2.val.1=0
    · rw [h₀ _ h]
      exact (fixed _ _ hp).trans (congrArg (fun t => W (t,p.2.val.2)) h.symm)
    · exact if_neg h
  have cover : (C₀ ∪ C₁) ∪ Cₐ=Set.univ := by
    ext p
    change ((p.2.val.1=0 ∨ p.2.val.1=1) ∨ p.2.val.2∈A) ↔ True
    exact iff_true_intro p.2.property
  have cF := ((cl.continuousOn.congr h₀).union_of_isClosed
    (cw.continuousOn.congr h₁) c₀ c₁).union_of_isClosed (cw.continuousOn.congr hₐ)
      (c₀.union c₁) cₐ
  rw [cover,continuousOn_univ] at cF
  let F' : C(I×M,Y) := ⟨F,cF⟩
  have init (p : M) : F' (0,p)=W p.val := by
    change F (0,p)=W p.val
    by_cases h : p.val.1=0
    · rw [h₀ _ h]
      exact (initial _).trans (congrArg (fun t => W (t,p.val.2)) h.symm)
    · exact if_neg h
  let G := (markedNDR E).extendHomotopy W F' init
  let V : C(I×T,Y) := G.comp ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩
  refine ⟨V, ?_, ?_, ?_⟩
  · intro x
    exact ((markedNDR E).extendHomotopy_side W F' init 1 ⟨(0,x),Or.inl (Or.inl rfl)⟩).trans
      (h₀ (1,⟨(0,x),Or.inl (Or.inl rfl)⟩) rfl)
  · intro x
    exact ((markedNDR E).extendHomotopy_side W F' init 1 ⟨(1,x),Or.inl (Or.inr rfl)⟩).trans
      (h₁ (1,⟨(1,x),Or.inl (Or.inr rfl)⟩) rfl)
  · intro s x hx
    exact ((markedNDR E).extendHomotopy_side W F' init 1 ⟨(s,x),Or.inr hx⟩).trans
      (hₐ (1,⟨(s,x),Or.inr hx⟩) hx)

end SSet.BoundaryNDR
