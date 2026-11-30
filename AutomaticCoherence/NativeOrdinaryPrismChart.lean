module

public import Mathlib
public import AutomaticCoherence.OrderedCylinderWhole

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet
namespace NativeOrdinaryPrism
universe u

abbrev P (n : Nat) := Fin (n+1) × Fin 2

def pivotSlot {n : Nat} (k : Fin (n+1)) (j : Fin (n+2)) : P n :=
  if h : j.val ≤ k.val then (⟨j.val,by omega⟩,0) else (⟨j.val-1,by omega⟩,1)

theorem pivotSlot_mono {n : Nat} (k : Fin (n+1)) : Monotone (pivotSlot k) := by
  intro a b le
  have le' : a.val ≤ b.val := le
  unfold pivotSlot
  split <;> split
  · exact ⟨le',le_rfl⟩
  · exact ⟨by change a.val ≤ b.val-1; omega,by change (0 : Fin 2) ≤ 1; decide⟩
  · omega
  · exact ⟨Nat.sub_le_sub_right le' 1,le_rfl⟩

theorem pivotSlot_inj {n : Nat} (k : Fin (n+1)) : Function.Injective (pivotSlot k) := by
  intro a b e
  apply Fin.ext
  unfold pivotSlot at e
  split at e <;> split at e
  · exact congrArg (fun q : P n => q.1.val) e
  · have h := congrArg Prod.snd e
    simp at h
  · have h := congrArg Prod.snd e
    simp at h
  · have h := congrArg (fun q : P n => q.1.val) e
    change a.val-1=b.val-1 at h
    omega

def pivotChart {n : Nat} (k : Fin (n+1)) : Δ[n+1] ⟶ orderedNerve.{u} (P n) where
  app _ := ↾fun q => ULift.up ((⟨pivotSlot k,pivotSlot_mono k⟩ : Fin (n+2) →o P n).comp
    (stdSimplex.objEquiv q).toOrderHom)
  naturality _ _ _ := rfl

theorem pivotChart_inj {n : Nat} (k : Fin (n+1)) :
    ∀ a, Function.Injective ((pivotChart.{u} k).app a) := by
  intro a p q e
  apply stdSimplex.objEquiv.injective
  ext i
  apply congrArg (fun z : Fin (n+2) => z.val)
  apply pivotSlot_inj k
  exact congrFun (congrArg (fun (x : (orderedNerve.{u} (P n)).obj a) =>
    (x.down : Fin (a.unop.len+1) → P n)) e) i

def lowerPivot {n : Nat} (k : Fin (n+1)) : Fin (n+2) := ⟨k.val,by omega⟩
def upperPivot {n : Nat} (k : Fin (n+1)) : Fin (n+2) := ⟨k.val+1,by omega⟩

theorem pivotSlot_lower {n : Nat} (k : Fin (n+1)) :
    pivotSlot k (lowerPivot k)=(k,0) := by
  simp [pivotSlot,lowerPivot]

theorem pivotSlot_upper {n : Nat} (k : Fin (n+1)) :
    pivotSlot k (upperPivot k)=(k,1) := by
  simp [pivotSlot,upperPivot]

theorem pivotSlot_proj_order {n : Nat} (k : Fin (n+1)) (j : Fin (n+2)) :
    ((pivotSlot k j).2=0 ∧ ((pivotSlot k j).1 ≤ k)) ∨
      ((pivotSlot k j).2=1 ∧ k≤(pivotSlot k j).1) := by
  unfold pivotSlot
  split
  · exact Or.inl ⟨rfl,by assumption⟩
  · exact Or.inr ⟨rfl,by change k.val ≤ j.val-1; omega⟩

theorem pivotSlot_lookup {n : Nat} (k : Fin (n+1)) (p : P n)
    (h : (p.2=0 → p.1 ≤ k) ∧ (p.2=1 → k ≤ p.1)) :
    ∃ j, pivotSlot k j=p := by
  have ht : p.2=0 ∨ p.2=1 := by
    have e := p.2.isLt
    rcases (show p.2.val=0 ∨ p.2.val=1 by omega) with e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext e)
  rcases ht with z|o
  · refine ⟨⟨p.1.val,by have := p.1.isLt; omega⟩,?_⟩
    have le : p.1.val ≤ k.val := h.1 z
    simp only [pivotSlot,dif_pos le]
    exact Prod.ext (Fin.ext rfl) z.symm
  · refine ⟨⟨p.1.val+1,by have := p.1.isLt; omega⟩,?_⟩
    have le : k.val ≤ p.1.val := h.2 o
    have e : ¬p.1.val+1 ≤ k.val := by omega
    simp only [pivotSlot,dif_neg e,Nat.add_sub_cancel]
    exact Prod.ext (Fin.ext rfl) o.symm

end NativeOrdinaryPrism
end SSet
