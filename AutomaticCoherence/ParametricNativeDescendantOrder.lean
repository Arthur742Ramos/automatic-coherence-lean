module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantPairs

@[expose] public section

open CategoryTheory Opposite
namespace SSet.NativeParametricDescendantPairs
universe u
variable {n : Nat}
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open NativeSubdivisionCylinder

theorem labelFinite (n k : Nat) : Finite (L n k) := by
  induction k with
  | zero => change Finite (Fin (n+1)); infer_instance
  | succ k ih =>
    change Finite (Finset (L n k))
    classical
    letI := Fintype.ofFinite (L n k)
    infer_instance

private noncomputable def childRank (n k : Nat) :
    Finset (L n k) → Lex (Nat × Nat) := by
  classical
  letI : Finite (Finset (L n k)) := labelFinite n (k+1)
  letI : Fintype (Finset (L n k)) := Fintype.ofFinite _
  let e := Fintype.equivFin (Finset (L n k))
  exact fun F => toLex (F.card,(e F).val)

private theorem childRank_injective (n k : Nat) : Function.Injective (childRank n k) := by
  classical
  intro F G e
  unfold childRank at e
  have second := congrArg (fun z => (ofLex z : Nat × Nat).2) e
  letI : Finite (Finset (L n k)) := labelFinite n (k+1)
  letI : Fintype (Finset (L n k)) := Fintype.ofFinite _
  exact (Fintype.equivFin (Finset (L n k))).injective (Fin.ext second)

noncomputable def stageOrder (n k : Nat) : LinearOrder (L n k) :=
  match k with
  | 0 => inferInstanceAs (LinearOrder (Fin (n+1)))
  | k+1 => LinearOrder.lift' (childRank n k) (childRank_injective n k)

theorem subset_order {k : Nat} {F G : Finset (L n k)} (sub : F⊆G) :
    @LE.le (L n (k+1)) (stageOrder n (k+1)).toLE F G := by
  classical
  by_cases h : F=G
  · subst G
    exact @le_rfl _ (stageOrder n (k+1)).toPreorder _
  · change childRank n k F ≤ childRank n k G
    apply le_of_lt
    apply Prod.Lex.left
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩)

theorem order_subset_of_comp {k : Nat} {F G : Finset (L n k)}
    (cmp : F⊆G ∨ G⊆F) (le : @LE.le (L n (k+1)) (stageOrder n (k+1)).toLE F G) : F⊆G := by
  rcases cmp with h|h
  · exact h
  · letI := stageOrder n (k+1)
    have eql : F=G := @le_antisymm _ (stageOrder n (k+1)).toPartialOrder _ _ le (subset_order h)
    exact eql ▸ Finset.Subset.rfl

end SSet.NativeParametricDescendantPairs
