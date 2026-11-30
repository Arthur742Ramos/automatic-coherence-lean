module

public import Mathlib
public import AutomaticCoherence.NativeTrianglePairs

@[expose] public section

open CategoryTheory Opposite
namespace SSet.NativeTriangleDescendants
universe u
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open NativeSubdivisionCylinder

theorem labelFinite (k : Nat) : Finite (L k) := by
  induction k with
  | zero => change Finite (Fin 3); infer_instance
  | succ k ih =>
    change Finite (Finset (L k))
    classical
    letI := Fintype.ofFinite (L k)
    infer_instance

private noncomputable def childRank (k : Nat) :
    Finset (L k) → Lex (Nat × Nat) := by
  classical
  letI : Finite (Finset (L k)) := labelFinite (k+1)
  letI : Fintype (Finset (L k)) := Fintype.ofFinite _
  let e := Fintype.equivFin (Finset (L k))
  exact fun F => toLex (F.card,(e F).val)

private theorem childRank_injective (k : Nat) : Function.Injective (childRank k) := by
  classical
  intro F G e
  unfold childRank at e
  have second := congrArg (fun z => (ofLex z : Nat × Nat).2) e
  letI : Finite (Finset (L k)) := labelFinite (k+1)
  letI : Fintype (Finset (L k)) := Fintype.ofFinite _
  exact (Fintype.equivFin (Finset (L k))).injective (Fin.ext second)

noncomputable def stageOrder (k : Nat) : LinearOrder (L k) :=
  match k with
  | 0 => inferInstanceAs (LinearOrder (Fin 3))
  | k+1 => LinearOrder.lift' (childRank k) (childRank_injective k)

theorem subset_order {k : Nat} {F G : Finset (L k)} (sub : F⊆G) :
    @LE.le (L (k+1)) (stageOrder (k+1)).toLE F G := by
  classical
  by_cases h : F=G
  · subst G
    exact @le_rfl _ (stageOrder (k+1)).toPreorder _
  · change childRank k F ≤ childRank k G
    apply le_of_lt
    apply Prod.Lex.left
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩)

theorem order_subset_of_comp {k : Nat} {F G : Finset (L k)}
    (cmp : F⊆G ∨ G⊆F) (le : @LE.le (L (k+1)) (stageOrder (k+1)).toLE F G) : F⊆G := by
  rcases cmp with h|h
  · exact h
  · letI := stageOrder (k+1)
    have eql : F=G := @le_antisymm _ (stageOrder (k+1)).toPartialOrder _ _ le (subset_order h)
    exact eql ▸ Finset.Subset.rfl

end SSet.NativeTriangleDescendants
