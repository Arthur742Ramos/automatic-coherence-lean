module

public import Mathlib
public import AutomaticCoherence.NativeSubdivisionCylinderMask

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder
universe u

abbrev Code (n : Nat) := OrderedCylinderCertificate.Vertex n

def ordinalEncode {n : Nat} : Vertex (Fin (n+1)) → Code n
| .bottom F => ⟨encodeMask F.val,encodeMask_pos F.property,
      (encodeMask_bound F.val).trans (by omega)⟩
| .top j => ⟨OrderedCylinderCertificate.base n+j.val,by
      have pos : 0 < OrderedCylinderCertificate.base n := Nat.two_pow_pos _
      omega,by have := j.isLt; omega⟩

def ordinalDecode {n : Nat} (v : Code n) : Vertex (Fin (n+1)) :=
  if h : v.val < OrderedCylinderCertificate.base n then
    .bottom ⟨decodeMask n v.val,decodeMask_nonempty v.property.1 h⟩
  else .top ⟨v.val-OrderedCylinderCertificate.base n,by have := v.property.2; omega⟩

theorem ordinal_left_inverse {n : Nat} (v : Vertex (Fin (n+1))) :
    ordinalDecode (ordinalEncode v)=v := by
  cases v with
  | bottom F =>
    simp only [ordinalDecode,ordinalEncode]
    erw [dif_pos (encodeMask_bound F.val)]
    exact congrArg Vertex.bottom (Subtype.ext (decode_encode F.val))
  | top j =>
    simp only [ordinalDecode,ordinalEncode]
    erw [dif_neg (show ¬OrderedCylinderCertificate.base n+j.val < OrderedCylinderCertificate.base n by omega)]
    exact congrArg Vertex.top (Fin.ext (by simp))

theorem ordinal_right_inverse {n : Nat} (v : Code n) :
    ordinalEncode (ordinalDecode v)=v := by
  unfold ordinalDecode
  split
  · rename_i lt
    exact Subtype.ext (encode_decode lt)
  · rename_i notlt
    apply Subtype.ext
    change OrderedCylinderCertificate.base n+(v.val-OrderedCylinderCertificate.base n)=v.val
    omega

theorem code_le_iff {n : Nat} (x y : Code n) :
    x ≤ y ↔ if y.val < OrderedCylinderCertificate.base n then x.val < OrderedCylinderCertificate.base n ∧ x.val &&& y.val=x.val
      else if x.val < OrderedCylinderCertificate.base n then
        ∀ i, i < n+1 → x.val.testBit i=true → i ≤ y.val-OrderedCylinderCertificate.base n
      else x.val ≤ y.val := Iff.rfl

theorem encodeMask_subset_iff {n : Nat} (F G : Finset (Fin (n+1))) :
    encodeMask F &&& encodeMask G=encodeMask F ↔ F⊆G := by
  constructor
  · intro h i hi
    have equal := congrArg (fun x : Nat => x.testBit i.val) h
    change (encodeMask F &&& encodeMask G).testBit i.val =
      (encodeMask F).testBit i.val at equal
    rw [Nat.testBit_and,(encodeMask_testBit F i).mpr hi,Bool.true_and] at equal
    exact (encodeMask_testBit G i).mp equal
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases h : (encodeMask F).testBit k=true
    · have kb : k < n+1 := by
        apply Nat.lt_of_not_ge
        intro he
        have big : OrderedCylinderCertificate.base n≤2^k := Nat.pow_le_pow_right (by decide) he
        rw [Nat.testBit_lt_two_pow ((encodeMask_bound F).trans_le big)] at h
        cases h
      have hg := (encodeMask_testBit G ⟨k,kb⟩).mpr
        (sub ((encodeMask_testBit F ⟨k,kb⟩).mp h))
      change (encodeMask G).testBit k=true at hg
      rw [h,hg]
      rfl
    · rw [Bool.eq_false_of_not_eq_true h]
      rfl

theorem ordinal_le {n : Nat} (x y : Vertex (Fin (n+1))) :
    ordinalEncode x ≤ ordinalEncode y ↔ x ≤ y := by
  rw [code_le_iff]
  cases x <;> cases y
  · rename_i F G
    simp only [ordinalEncode,if_pos (encodeMask_bound G.val),encodeMask_bound F.val,
      true_and]
    exact encodeMask_subset_iff F.val G.val
  · rename_i F j
    have notlt : ¬OrderedCylinderCertificate.base n+j.val < OrderedCylinderCertificate.base n := by omega
    simp only [ordinalEncode]
    erw [if_neg notlt,if_pos (encodeMask_bound F.val)]
    change (∀ i, i < n+1 → (encodeMask F.val).testBit i=true →
      i ≤ OrderedCylinderCertificate.base n+j.val-OrderedCylinderCertificate.base n) ↔ ∀ v∈F.val, v ≤ j
    rw [Nat.add_sub_cancel_left]
    constructor
    · intro h i hi
      exact h i.val i.isLt ((encodeMask_testBit F.val i).mpr hi)
    · intro h i hi hbit
      exact h ⟨i,hi⟩ ((encodeMask_testBit F.val ⟨i,hi⟩).mp hbit)
  · rename_i j F
    have notlt : ¬OrderedCylinderCertificate.base n+j.val < OrderedCylinderCertificate.base n := by omega
    simp only [ordinalEncode,if_pos (encodeMask_bound F.val),notlt,false_and]
    rfl
  · rename_i i j
    have left : ¬OrderedCylinderCertificate.base n+i.val < OrderedCylinderCertificate.base n := by omega
    have right : ¬OrderedCylinderCertificate.base n+j.val < OrderedCylinderCertificate.base n := by omega
    simp only [ordinalEncode]
    erw [if_neg right,if_neg left]
    change OrderedCylinderCertificate.base n+i.val ≤ OrderedCylinderCertificate.base n+j.val ↔ i.val ≤ j.val
    omega

def cylinderOrdinalIso (n : Nat) : Vertex (Fin (n+1)) ≃o Code n where
  toFun := ordinalEncode
  invFun := ordinalDecode
  left_inv := ordinal_left_inverse
  right_inv := ordinal_right_inverse
  map_rel_iff' := ordinal_le _ _

end SSet.NativeSubdivisionCylinder
