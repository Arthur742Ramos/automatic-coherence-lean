module

public import AutomaticCoherence.NativeRealizationToSingular
public import Mathlib

@[expose] public section

open CategoryTheory Opposite
namespace SimplexCategory

/-- Any pair of vertices of a simplex of dimension at least two lies
on a common coface. -/
private theorem exists_coface_for_pair {n : ℕ} (hn : 1 ≤ n)
    (u v : Fin (n+2)) : ∃ i : Fin (n+2), u ≠ i ∧ v ≠ i := by
  classical
  let s : Finset (Fin (n+2)) := {u,v}
  have H : s.card ≤ 2 := by
    unfold s
    calc
      _ ≤ ({v} : Finset (Fin (n+2))).card + 1 := Finset.card_insert_le u {v}
      _ = 2 := by simp
  have L : s.card < (Finset.univ : Finset (Fin (n+2))).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card L
  refine ⟨i,?_,?_⟩
  · intro e; apply hi; simp [s,e]
  · intro e; apply hi; simp [s,e]

/-- Glue a full compatible simplex boundary in one ordered carrier.
The output is a genuine monotone simplex operator with every
prescribed face, not only a continuous map on the carrier. -/
theorem exists_unique_ordered_carrier_filler {n m : ℕ} (hn : 1 ≤ n)
    (F : Fin (n+2) → (mk n ⟶ mk m))
    (h : ∀ (i j : Fin (n+2)) (s t : Fin (n+1)),
      i.succAbove s = j.succAbove t → (F i).toOrderHom s = (F j).toOrderHom t) :
    ∃! G : mk (n+1) ⟶ mk m, ∀ i, δ i ≫ G = F i := by
  classical
  have cover (u : Fin (n+2)) : ∃ (i : Fin (n+2)) (s : Fin (n+1)), i.succAbove s = u := by
    obtain ⟨i,hi,_⟩ := exists_coface_for_pair hn u u
    obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq hi
    exact ⟨i,s,hs⟩
  choose i s hs using cover
  let val : Fin (n+2) → Fin (m+1) := fun u => (F (i u)).toOrderHom (s u)
  have face (j : Fin (n+2)) (t : Fin (n+1)) : val (j.succAbove t) = (F j).toOrderHom t :=
    h _ _ _ _ (hs _)
  have mon : Monotone val := by
    intro u v huv
    obtain ⟨j,hju,hjv⟩ := exists_coface_for_pair hn u v
    obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq hju
    obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq hjv
    rw [←hp,←hq,face,face]
    apply (F j).toOrderHom.monotone
    apply (Fin.succAboveOrderEmb j).le_iff_le.mp
    change j.succAbove p ≤ j.succAbove q
    simpa only [hp,hq] using huv
  let G := mkHom ⟨val,mon⟩
  refine ⟨G,?_,?_⟩
  · intro j
    ext t
    exact congrArg Fin.val (face j t)
  · intro G' hG'
    ext u
    rw [←hs u]
    change ((δ (i u) ≫ G').toOrderHom (s u)).val = _
    rw [hG']
    exact congrArg Fin.val (face _ _).symm

end SimplexCategory
