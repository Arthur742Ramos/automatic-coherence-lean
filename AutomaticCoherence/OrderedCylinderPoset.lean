module

public import Mathlib
public import AutomaticCoherence.NativeHornAttachmentInterpreter

@[expose] public section

namespace SSet.OrderedCylinderCertificate

/-- Actual vertices of the encoded ordinal last-vertex cylinder,
with all ordinals and all nonempty literal subsets retained. -/
def Vertex (n : Nat) :=
  {v : Nat // 0 < v ∧ v < base n+n+1}

private def BoundLE (n x y : Nat) : Prop :=
  if y < base n then x < base n ∧ x &&& y=x
  else if x < base n then ∀ i, i < n+1 → x.testBit i=true → i ≤ y-base n
  else x ≤ y

private theorem BoundLE_num {n x y : Nat} (h : BoundLE n x y) : x ≤ y := by
  unfold BoundLE at h
  split at h
  · exact h.2 ▸ Nat.and_le_right
  · split at h
    · omega
    · exact h

private theorem BoundLE_refl (n x : Nat) : BoundLE n x x := by
  unfold BoundLE
  split
  · rename_i h
    exact ⟨h,Nat.and_self _⟩
  · rename_i h
    exact le_rfl

private theorem BoundLE_trans {n x y z : Nat} (a : BoundLE n x y) (b : BoundLE n y z) :
    BoundLE n x z := by
  unfold BoundLE at *
  by_cases hz : z < base n
  · rw [if_pos hz] at b ⊢
    rw [if_pos b.1] at a
    refine ⟨a.1,?_⟩
    calc
      x &&& z = (x &&& y) &&& z := congrArg (· &&& z) a.2.symm
      _ = x &&& (y &&& z) := Nat.and_assoc _ _ _
      _ = x := by rw [b.2,a.2]
  · rw [if_neg hz] at b ⊢
    by_cases hy : y < base n
    · rw [if_pos hy] at a b
      rw [if_pos a.1]
      intro i hi hx
      apply b i hi
      have eq := congrArg (fun v : Nat => v.testBit i) a.2
      change (x &&& y).testBit i = x.testBit i at eq
      rw [Nat.testBit_and,hx] at eq
      exact eq
    · rw [if_neg hy] at a b
      by_cases hx : x < base n
      · rw [if_pos hx] at a ⊢
        exact fun i h bit => (a i h bit).trans (Nat.sub_le_sub_right b _)
      · rw [if_neg hx] at a ⊢
        exact a.trans b

instance (n : Nat) : PartialOrder (Vertex n) where
  le a b := BoundLE n a.val b.val
  le_refl a := BoundLE_refl _ _
  le_trans _ _ _ := BoundLE_trans
  le_antisymm _ _ ab ba := Subtype.ext (Nat.le_antisymm (BoundLE_num ab) (BoundLE_num ba))

/-- Strict inequalities in the executable certificate exactly encode
literal chain order in the actual cylinder poset. -/
theorem ltCode_iff {n : Nat} (x y : Vertex n) :
    ltCode n x.val y.val=true ↔ x < y := by
  have ltShow : x < y ↔ x ≤ y ∧ x.val≠y.val := by
    rw [lt_iff_le_and_ne]
    refine and_congr_right (fun _ => ?_)
    exact ⟨fun h e => h (Subtype.ext e),fun h e => h (congrArg Subtype.val e)⟩
  rw [ltShow]
  change ltCode n x.val y.val=true ↔ BoundLE n x.val y.val ∧ x.val≠y.val
  unfold ltCode BoundLE lower
  by_cases hy : y.val < base n
  · simp [hy,and_comm,and_left_comm]
  · simp only [hy,decide_false,Bool.false_eq_true,if_false]
    by_cases hx : x.val < base n
    · simp only [hx,decide_true,if_true,List.all_eq_true,List.mem_range,
        Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨fun i hi e => (h i hi).resolve_left (by rw [e]; decide),by omega⟩
      · rintro ⟨h,ne⟩ i hi
        by_cases bit : x.val.testBit i=true
        · exact Or.inr (h i hi bit)
        · exact Or.inl (Bool.eq_false_of_not_eq_true bit)
    · simp only [hx,decide_false,Bool.false_eq_true,if_false,decide_eq_true_eq]
      exact Nat.lt_iff_le_and_ne

end SSet.OrderedCylinderCertificate
