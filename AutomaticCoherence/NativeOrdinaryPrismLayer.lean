module

public import Mathlib
public import AutomaticCoherence.NativeOrdinaryPrismChart

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeOrdinaryPrism
universe u

/-- Before attaching pivot k-1, the old subcomplex consists of charts
over proper original faces, the bottom, and simplices whose every
upper vertex has ordinal position at least k. -/
def layer (n k : Nat) : (orderedNerve.{u} (P n)).Subcomplex where
  obj a := {p | (∃ j : Fin (n+1), ∀ i, (p.down i).1 ≠ j) ∨
    ∀ i, (p.down i).2=1 → k≤(p.down i).1.val}
  map f p hp := by
    rcases hp with ⟨j,miss⟩ | threshold
    · exact Or.inl ⟨j,fun i => miss (f.unop.toOrderHom i)⟩
    · exact Or.inr (fun i => threshold (f.unop.toOrderHom i))

theorem layer_zero (n : Nat) : layer.{u} n 0=⊤ := by
  ext a p
  change (_ ∨ ∀ i, (p.down i).2=1 → 0≤(p.down i).1.val) ↔ True
  exact ⟨fun _ => trivial,fun _ => Or.inr (fun _ _ => Nat.zero_le _)⟩

theorem layer_first {n : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P n)).obj a) :
    p∈(layer n (n+1)).obj a ↔
      (∃ j : Fin (n+1), ∀ i, (p.down i).1 ≠ j) ∨ ∀ i, (p.down i).2=0 := by
  change (_ ∨ ∀ i, (p.down i).2=1 → n+1≤(p.down i).1.val) ↔ _
  apply or_congr_right
  constructor
  · intro h i
    have e := (p.down i).2.isLt
    rcases (show (p.down i).2.val=0 ∨ (p.down i).2.val=1 from by omega) with r | r
    · exact Fin.ext r
    · have contradiction := h i (Fin.ext r)
      exact False.elim ((Nat.not_le_of_lt (p.down i).1.isLt) contradiction)
  · intro h i e
    have contra := (h i).symm.trans e
    exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) contra)

theorem chartRange {n : Nat} (k : Fin (n+1)) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P n)).obj a) :
    p∈(SSet.Subcomplex.range (pivotChart k)).obj a ↔
      ∀ i, ((p.down i).2=0 → (p.down i).1 ≤ k) ∧
        ((p.down i).2=1 → k≤(p.down i).1) := by
  change p ∈ Set.range ((pivotChart k).app a) ↔ _
  constructor
  · rintro ⟨q,rfl⟩ i
    rcases pivotSlot_proj_order k ((stdSimplex.objEquiv q).toOrderHom i) with ⟨hz,le⟩ | ⟨ho,le⟩
    · refine ⟨fun _ => le,fun o => ?_⟩
      have contra := hz.symm.trans o
      exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) contra)
    · refine ⟨fun z => ?_,fun _ => le⟩
      have contra := z.symm.trans ho
      exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) contra)
  · intro h
    let f : Fin (a.unop.len+1) → Fin (n+2) := fun i => (pivotSlot_lookup k _ (h i)).choose
    have point i : pivotSlot k (f i)=p.down i := (pivotSlot_lookup k _ (h i)).choose_spec
    have mono : Monotone f := by
      intro i j le
      apply le_of_not_gt
      intro lt
      have reverse := pivotSlot_mono k lt.le
      rw [point,point] at reverse
      have eq := le_antisymm reverse (p.down.monotone le)
      have eq' : f j=f i := pivotSlot_inj k (by rw [point,point]; exact eq)
      exact (ne_of_lt lt) eq'
    let simp : a.unop ⟶ SimplexCategory.mk (n+1) := SimplexCategory.Hom.mk ⟨f,mono⟩
    refine ⟨stdSimplex.objEquiv.symm simp,?_⟩
    change ULift.up ((⟨pivotSlot k,pivotSlot_mono k⟩ : Fin (n+2) →o P n).comp
      (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm simp)).toOrderHom)=p
    rw [Equiv.apply_symm_apply]
    apply ULift.ext
    apply OrderHom.ext
    funext i
    exact point i

theorem layer_attach {n : Nat} (k : Fin (n+1)) :
    layer.{u} n k.val =
      layer n (k.val+1) ⊔ SSet.Subcomplex.range (pivotChart k) := by
  ext a p
  change (_ ∨ ∀ i, (p.down i).2=1 → k.val≤(p.down i).1.val) ↔
    (_ ∨ ∀ i, (p.down i).2=1 → k.val+1≤(p.down i).1.val) ∨ _
  rw [chartRange k]
  constructor
  · rintro (proper | threshold)
    · exact Or.inl (Or.inl proper)
    · by_cases above : ∀ i, (p.down i).2=1 → k.val+1≤(p.down i).1.val
      · exact Or.inl (Or.inr above)
      · push_neg at above
        obtain ⟨j,hj,hj'⟩ := above
        have pivot : (p.down j).1.val=k.val := by have := threshold j hj; omega
        refine Or.inr (fun i => ⟨fun hi => ?_,threshold i⟩)
        have ij : i ≤ j := by
          apply le_of_not_gt
          intro ji
          have t := (p.down.monotone ji.le).2
          rw [hj,hi] at t
          exact (show ¬(1 : Fin 2) ≤ 0 by decide) t
        have v := (p.down.monotone ij).1
        change (p.down i).1.val≤(p.down j).1.val at v
        change (p.down i).1.val ≤ k.val
        omega
  · rintro ((proper | higher) | chart)
    · exact Or.inl proper
    · exact Or.inr (fun i hi => Nat.le_trans (Nat.le_succ _) (higher i hi))
    · exact Or.inr (fun i => (chart i).2)

end SSet.NativeOrdinaryPrism
