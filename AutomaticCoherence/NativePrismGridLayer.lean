module

public import Mathlib
public import AutomaticCoherence.NativePrismChainSupport

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeOrdinaryPrism
universe u
variable {P : Type} [PartialOrder P]

/-- The literal prescribed bottom and marked boundary, plus all
prisms whose projected support has already been extended. -/
def gridLayer (B : Set P) (n : Nat) : (orderedNerve.{u} (P×Fin 2)).Subcomplex where
  obj a := {p | (∀ i, (p.down i).2=0) ∨
    (∀ i, (p.down i).1∈B) ∨ (sourceSupport p).card ≤ n}
  map f p hp := by
    rcases hp with h | h | h
    · exact Or.inl (fun i => h (f.unop.toOrderHom i))
    · exact Or.inr (Or.inl (fun i => h (f.unop.toOrderHom i)))
    · exact Or.inr (Or.inr (le_trans (Finset.card_le_card (sourceSupport_comp f p)) h))

theorem gridLayer_mono (B : Set P) {a b : Nat} (h : a ≤ b) :
    gridLayer.{u} B a ≤ gridLayer B b := by
  intro x p hp
  rcases hp with h₁ | h₂ | h₃
  · exact Or.inl h₁
  · exact Or.inr (Or.inl h₂)
  · exact Or.inr (Or.inr (h₃.trans h))

def gridChart {n : Nat} {T : Finset P} (e : Fin (n+1) ≃o ↥T) :
    orderedNerve.{u} (Fin (n+1)×Fin 2) ⟶ orderedNerve.{u} (↥T×Fin 2) :=
  orderedNerveMap ⟨fun p => (e p.1,p.2),fun _ _ h => ⟨e.monotone h.1,h.2⟩⟩

def ungridChart {n : Nat} {T : Finset P} (e : Fin (n+1) ≃o ↥T) :
    orderedNerve.{u} (↥T×Fin 2) ⟶ orderedNerve.{u} (Fin (n+1)×Fin 2) :=
  orderedNerveMap ⟨fun p => (e.symm p.1,p.2),fun _ _ h => ⟨e.symm.monotone h.1,h.2⟩⟩

theorem gridChart_ungrid {n : Nat} {T : Finset P} (e : Fin (n+1) ≃o ↥T) :
    ungridChart.{u} e ≫ gridChart e = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  ext p
  apply ULift.ext
  apply OrderHom.ext
  funext i
  exact Prod.ext (e.apply_symm_apply _) rfl

theorem localProper {B : Set P} {n : Nat} {T : Finset P}
    (e : Fin (n+1) ≃o ↥T) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Fin (n+1)×Fin 2)).obj a) :
    p∈(layer n (n+1)).obj a →
    (includeChain T).app a ((gridChart e).app a p)∈(gridLayer B n).obj a := by
  intro hp
  rcases (layer_first p).mp hp with ⟨j,hj⟩ | bottom
  · right; right
    apply Nat.lt_succ_iff.mp
    have below : sourceSupport ((includeChain T).app a ((gridChart e).app a p)) ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨includeChain_support T _,fun eq => ?_⟩
      have hm : (e j).val∈sourceSupport ((includeChain T).app a ((gridChart e).app a p)) :=
        by rw [eq]; exact (e j).property
      obtain ⟨i,hi⟩ := (sourceSupport_mem _ _).mp hm
      apply hj i
      apply e.injective
      exact Subtype.ext hi
    exact lt_of_lt_of_eq (Finset.card_lt_card below) (by
      have h := Fintype.card_congr e.toEquiv
      simpa using h.symm)
  · exact Or.inl bottom

def localOldMap (B : Set P) {n : Nat} {T : Finset P} (e : Fin (n+1) ≃o ↥T) :
    (layer.{u} n (n+1)).toSSet ⟶ (gridLayer B n).toSSet where
  app a := ↾fun p => ⟨(includeChain T).app a ((gridChart e).app a p.val),localProper e _ p.property⟩
  naturality _ _ _ := rfl

end SSet.NativeOrdinaryPrism
