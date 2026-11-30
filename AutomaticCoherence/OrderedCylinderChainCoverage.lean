module

public import AutomaticCoherence.OrderedCylinderNativeFiltration
public import Mathlib

@[expose] public section

open CategoryTheory Opposite
namespace SSet.OrderedCylinderCertificate
universe u

def chainWords (n : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | v::rest =>
    let L := chainWords n rest
    L ++ L.filterMap (fun C =>
      if C.all (ltCode n v) then some (v::C) else none)

theorem chainWords_complete {n : Nat} {C V : List Nat}
    (sub : C.Sublist V) (ord : C.Pairwise (fun a b => ltCode n a b=true)) :
    C∈chainWords n V := by
  induction sub with
  | slnil => simp [chainWords]
  | cons x sub ih => exact List.mem_append_left _ (ih ord)
  | cons_cons v sub ih =>
    have ord' := List.pairwise_cons.mp ord
    apply List.mem_append_right _
    exact List.mem_filterMap.mpr ⟨_,ih ord'.2,
      if_pos (List.all_eq_true.mpr ord'.1)⟩

def fullCodes (n : Nat) := (List.range (base n+n+1)).drop 1

theorem realChain_support {n : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex n)).obj a) :
    ∃ C ∈ chainWords n (fullCodes n), ∀ v∈vertexCodes p, v∈C := by
  let C := (fullCodes n).filter (fun v => (vertexCodes p).contains v)
  have good (v) (h : v∈vertexCodes p) : v∈fullCodes n := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    have hv := (p.down i).property
    obtain ⟨ha,hb⟩ := hv
    have hbai : 0 < base n+n+1 := by omega
    unfold fullCodes
    rw [List.range_eq_range',List.drop_range']
    simp only [List.mem_range', Nat.one_mul]
    exact ⟨(p.down i).val-1,by omega,by omega⟩
  have support (v) : v∈C ↔ v∈vertexCodes p := by
    simp only [C,List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨good v h,h⟩⟩
  have num : C.Pairwise (· < ·) := by
    apply List.Pairwise.sublist (List.filter_sublist)
    unfold fullCodes
    exact List.pairwise_lt_range.sublist (List.drop_sublist _ _)
  have actual : C.Pairwise (fun v w => ltCode n v w=true) := by
    refine (List.pairwise_iff_getElem).2 ?_
    intro i j hi hj hij
    have lt := (List.pairwise_iff_getElem.mp num) i j hi hj hij
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp ((support _).mp (List.getElem_mem hi))
    obtain ⟨b,hb⟩ := List.mem_ofFn.mp ((support _).mp (List.getElem_mem hj))
    change (p.down a).val=C[i] at ha
    change (p.down b).val=C[j] at hb
    rw [←ha,←hb] at lt ⊢
    have code_num (x y : Vertex n) (e : x < y) : x.val < y.val := by
      have h := (ltCode_iff x y).2 e
      unfold ltCode lower at h
      split at h
      · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
        have z : x.val ≤ y.val := h.2 ▸ Nat.and_le_right
        omega
      · split at h
        · rename_i hy hx
          simp only [decide_eq_true_eq] at hx hy
          omega
        · simpa using h
    have pos : a < b := by
      by_contra ne
      have hle := p.down.monotone (le_of_not_gt ne)
      rcases eq_or_lt_of_le hle with h | h
      · exact (ne_of_lt lt) (congrArg Subtype.val h).symm
      · have hk := code_num _ _ h
        omega
    exact (ltCode_iff _ _).mpr
      (lt_of_le_of_ne (p.down.monotone pos.le) (fun h => (ne_of_lt lt) (congrArg Subtype.val h)))
  exact ⟨C,chainWords_complete List.filter_sublist actual,fun v hv => (support v).mpr hv⟩

end SSet.OrderedCylinderCertificate
