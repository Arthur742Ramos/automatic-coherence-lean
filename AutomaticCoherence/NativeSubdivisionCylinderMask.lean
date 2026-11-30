module

public import AutomaticCoherence.NativeSubdivisionCylinderGeometry
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder
universe u

private local instance orComm : Std.Commutative (fun x y : Nat => x ||| y) := ⟨Nat.or_comm⟩
private local instance orAssoc : Std.Associative (fun x y : Nat => x ||| y) := ⟨Nat.or_assoc⟩

def encodeMask {n : Nat} (F : Finset (Fin (n+1))) : Nat :=
  F.fold (fun x y => x ||| y) 0 (fun j => 2^j.val)

theorem encodeMask_bound {n : Nat} (F : Finset (Fin (n+1))) :
    encodeMask F < OrderedCylinderCertificate.base n := by
  induction F using Finset.induction_on with
  | empty =>
    exact Nat.two_pow_pos _
  | insert j T h ih =>
    unfold encodeMask
    rw [Finset.fold_insert h]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) j.isLt) ih

theorem encodeMask_testBit {n : Nat} (F : Finset (Fin (n+1))) (i : Fin (n+1)) :
    (encodeMask F).testBit i.val=true ↔ i∈F := by
  induction F using Finset.induction_on with
  | empty => simp [encodeMask]
  | insert j T hn ih =>
    unfold encodeMask
    rw [Finset.fold_insert hn,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow]
    rw [Finset.mem_insert]
    exact or_congr (by simp [Fin.ext_iff,eq_comm]) ih

def decodeMask (n v : Nat) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => v.testBit i.val)

theorem decodeMask_mem {n v : Nat} (i : Fin (n+1)) :
    i∈decodeMask n v ↔ v.testBit i.val=true := by
  simp [decodeMask]

theorem decode_encode {n : Nat} (F : Finset (Fin (n+1))) : decodeMask n (encodeMask F)=F := by
  ext i
  exact (decodeMask_mem i).trans (encodeMask_testBit F i)

theorem encode_decode {n v : Nat} (hv : v < OrderedCylinderCertificate.base n) :
    encodeMask (decodeMask n v)=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n+1
  · apply Bool.eq_iff_iff.mpr
    exact (encodeMask_testBit _ ⟨i,hi⟩).trans (decodeMask_mem _)
  · have le : n+1 ≤ i := Nat.le_of_not_gt hi
    have powLe : OrderedCylinderCertificate.base n≤2^i := Nat.pow_le_pow_right (by decide) le
    rw [Nat.testBit_lt_two_pow ((encodeMask_bound _).trans_le powLe),
      Nat.testBit_lt_two_pow (hv.trans_le powLe)]

theorem encodeMask_pos {n : Nat} {F : Finset (Fin (n+1))} (ne : F.Nonempty) :
    0 < encodeMask F := by
  obtain ⟨i,hi⟩ := ne
  have bit := (encodeMask_testBit F i).mpr hi
  exact Nat.pos_of_ne_zero (fun zero => by rw [zero,Nat.zero_testBit] at bit; cases bit)

theorem decodeMask_nonempty {n v : Nat} (pos : 0 < v)
    (lt : v < OrderedCylinderCertificate.base n) : (decodeMask n v).Nonempty := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt pos)
  have bound : i < n+1 := by
    apply Nat.lt_of_not_ge
    intro he
    have p : OrderedCylinderCertificate.base n≤2^i := Nat.pow_le_pow_right (by decide) he
    rw [Nat.testBit_lt_two_pow (lt.trans_le p)] at hi
    cases hi
  exact ⟨⟨i,bound⟩,(decodeMask_mem _).mpr hi⟩

end SSet.NativeSubdivisionCylinder
