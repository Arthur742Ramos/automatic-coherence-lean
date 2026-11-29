import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Data.NNReal.Basic

open scoped BigOperators NNReal
namespace FiniteBarycentricRankRecovery

noncomputable def tail {n : Nat} (weights : Fin n → NNReal) (i : Fin n) : NNReal :=
  ∑ j ∈ Finset.univ.filter (i ≤ ·), weights j

theorem tail_strictAnti {n : Nat} (weights : Fin n → NNReal)
    (pos : ∀ i, 0 < weights i) : StrictAnti (tail weights) := by
  intro i j ij
  classical
  apply Finset.sum_lt_sum_of_subset (i := i)
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact ij.le.trans hk
  · simp
  · simpa using ij.not_ge
  · exact pos i
  · exact fun _ _ _ => zero_le _

theorem tail_injective {n : Nat} : Function.Injective (@tail n) := by
  classical
  intro a b h
  funext i
  let U : Finset (Fin n) := Finset.univ.filter (i ≤ ·)
  have mem : i ∈ U := by simp [U]
  have A := Finset.sum_erase_add U a mem
  have B := Finset.sum_erase_add U b mem
  have eqU : U.filter (i < ·) = U.erase i := by
    ext j
    simp [U,lt_iff_le_and_ne,ne_comm,and_comm,and_left_comm]
  have eqSum : (∑ j ∈ U.erase i, a j) = ∑ j ∈ U.erase i, b j := by
    by_cases hn : i.val+1<n
    · let k : Fin n := ⟨i.val+1,hn⟩
      have eqk : U.erase i = Finset.univ.filter (k ≤ ·) := by
        rw [←eqU]
        ext j
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        change (i.val ≤ j.val ∧ i.val < j.val) ↔ i.val+1≤j.val
        omega
      rw [eqk]
      exact congrFun h k
    · have eq0 : U.erase i = ∅ := by
        rw [←eqU]
        ext j
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
        exact iff_false_intro (fun he => by have hi := i.isLt; have hj := j.isLt; have hij : i.val < j.val := he.2; omega)
      simp [eq0]
  have e := congrFun h i
  change ∑ j ∈ U, a j = ∑ j ∈ U, b j at e
  rw [←A,←B,eqSum] at e
  exact add_left_cancel e

theorem liftStrictAnti_same_rank {V : Type*} {n m : Nat}
    (r : V → Fin n) (s : V → Fin m) (rSurj : Function.Surjective r)
    (sSurj : Function.Surjective s) (a : Fin n → NNReal) (b : Fin m → NNReal)
    (ha : StrictAnti a) (hb : StrictAnti b) (h : a ∘ r = b ∘ s) :
    (∀ x, (r x).val = (s x).val) ∧ n = m := by
  classical
  have cmp (x y : V) : r x < r y ↔ s x < s y := by
    have H (x : V) : a (r x) = b (s x) := congrFun h x
    rw [←ha.lt_iff_gt,←hb.lt_iff_gt,H,H]
  let e : Fin n → Fin m := fun i => s (rSurj i).choose
  have right (x : V) : e (r x) = s x := by
    let z := (rSurj (r x)).choose
    have hz : r z = r x := (rSurj (r x)).choose_spec
    change s z = s x
    have hc := cmp z x
    have hd := cmp x z
    rw [hz] at hc hd
    exact le_antisymm (le_of_not_gt (fun h => lt_irrefl _ (hd.mpr h)))
      (le_of_not_gt (fun h => lt_irrefl _ (hc.mpr h)))
  have strict : StrictMono e := by
    intro i j ij
    let x := (rSurj i).choose
    let y := (rSurj j).choose
    have hx : r x = i := (rSurj i).choose_spec
    have hy : r y = j := (rSurj j).choose_spec
    have hc := cmp x y
    rw [hx,hy] at hc
    exact hc.mp ij
  have surj : Function.Surjective e := by
    intro j
    obtain ⟨x,hx⟩ := sSurj j
    exact ⟨r x,(right x).trans hx⟩
  let E := StrictMono.orderIsoOfSurjective e strict surj
  have same : n = m := by simpa using Fintype.card_congr E.toEquiv
  subst m
  have eqE : E = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  constructor
  · intro x
    have hi : E (r x) = s x := right x
    rw [eqE] at hi
    exact congrArg Fin.val hi
  · rfl

end FiniteBarycentricRankRecovery
