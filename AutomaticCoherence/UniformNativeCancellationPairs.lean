module

public import Mathlib
public import AutomaticCoherence.UniformNativeCancellationProfiles

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.Uniform
universe u
variable {n : Nat}
noncomputable local instance instUniformNativeCancellationPairsLocalC1 : DecidableEq (V n) := Classical.decEq _

noncomputable def pivotFace (S : Finset (V n)) (h : ¬Old S) : FaceVertex (I n) :=
  ⟨insert (firstTop S h) (badBase S (firstTop S h)),Finset.insert_nonempty _ _⟩

noncomputable def pivot (S : Finset (V n)) (h : ¬Old S) : V n := .bottom (pivotFace S h)

theorem pivot_not_bad (S : Finset (V n)) (h : ¬Old S) : ¬IsBad (firstTop S h) (pivot S h) := by
  intro e
  exact e.2 (Finset.mem_insert_self _ _)

theorem compare_pivot {S : Finset (V n)} (c : Chain S) (h : ¬Old S) {v : V n}
    (mem : v∈S) : v ≤ pivot S h ∨ pivot S h ≤ v := by
  let t := firstTop S h
  cases v with
  | top j =>
    right
    change ∀ i∈insert t (badBase S t), i ≤ j
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact firstTop_le h mem
    · obtain ⟨x,hx,bad,footx⟩ := mem_badBase.mp hi
      cases x with
      | top _ => exact False.elim bad.1
      | bottom B => exact (bottom_le_top_of_chain c hx (firstTop_mem h) i footx).trans (firstTop_le h mem)
  | bottom D =>
    by_cases Dt : t∈D.val
    · right
      change insert t (badBase S t)⊆D.val
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Dt
      · obtain ⟨x,hx,xb,xi⟩ := mem_badBase.mp hi
        cases x with
        | top _ => exact False.elim xb.1
        | bottom E =>
          rcases c hx mem with k|k
          · exact k xi
          · exact False.elim (xb.2 (k Dt))
    · left
      change D.val⊆insert t (badBase S t)
      intro i hi
      exact Finset.mem_insert_of_mem (mem_badBase.mpr ⟨.bottom D,mem,⟨trivial,Dt⟩,hi⟩)

theorem insert_pivot_chain {S : Finset (V n)} (c : Chain S) (h : ¬Old S) :
    Chain (insert (pivot S h) S) := by
  intro x y hx hy
  rcases Finset.mem_insert.mp hx with rfl|hx
  · rcases Finset.mem_insert.mp hy with rfl|hy
    · exact Or.inl le_rfl
    · exact (compare_pivot c h hy).elim Or.inr Or.inl
  · rcases Finset.mem_insert.mp hy with rfl|hy
    · exact compare_pivot c h hx
    · exact c hx hy

theorem insert_pivot_not_old {S : Finset (V n)} (h : ¬Old S) :
    ¬Old (insert (pivot S h) S) := fun old => h (old_down (Finset.subset_insert _ _) old)

theorem erase_pivot_chain {S : Finset (V n)} (c : Chain S) (h : ¬Old S) :
    Chain (S.erase (pivot S h)) := fun {_ _} hx hy => c (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)

theorem on_top_ne_pivot {S : Finset (V n)} (h : ¬Old S) (t : I n) :
    Vertex.top t≠pivot S h := fun e => by unfold pivot at e; cases e

theorem erase_pivot_not_old {S : Finset (V n)} (h : ¬Old S) :
    ¬Old (S.erase (pivot S h)) := by
  let t := firstTop S h
  have ht : Vertex.top t∈S.erase (pivot S h) :=
    Finset.mem_erase.mpr ⟨on_top_ne_pivot h t,firstTop_mem h⟩
  rintro (bot | ⟨i,miss⟩)
  · exact bot _ ht
  · obtain ⟨v,hv,hi⟩ := mem_foot.mp (full_foot h i)
    by_cases e : v=pivot S h
    · subst v
      change i∈insert t (badBase S t) at hi
      rcases Finset.mem_insert.mp hi with rfl|bad
      · exact miss (mem_foot.mpr ⟨.top t,ht,Finset.mem_singleton_self t⟩)
      · obtain ⟨w,hw,hbad,hmem⟩ := mem_badBase.mp bad
        have ne : w≠pivot S h := fun e => pivot_not_bad S h (e ▸ hbad)
        exact miss (mem_foot.mpr ⟨w,Finset.mem_erase.mpr ⟨ne,hw⟩,hmem⟩)
    · exact miss (mem_foot.mpr ⟨v,Finset.mem_erase.mpr ⟨e,hv⟩,hi⟩)

theorem insert_pivot_firstTop {S : Finset (V n)} (h : ¬Old S) :
    firstTop (insert (pivot S h) S) (insert_pivot_not_old h)=firstTop S h := by
  apply firstTop_eq_of_same_tops
  intro t
  simp only [Finset.mem_insert,on_top_ne_pivot h t,false_or]

theorem erase_pivot_firstTop {S : Finset (V n)} (h : ¬Old S) :
    firstTop (S.erase (pivot S h)) (erase_pivot_not_old h)=firstTop S h := by
  apply firstTop_eq_of_same_tops
  intro t
  exact ⟨fun m => (Finset.mem_erase.mp m).2,fun m => Finset.mem_erase.mpr ⟨on_top_ne_pivot h t,m⟩⟩

theorem insert_pivot_badBase {S : Finset (V n)} (h : ¬Old S) :
    badBase (insert (pivot S h) S) (firstTop S h)=badBase S (firstTop S h) := by
  apply Finset.Subset.antisymm _ (badBase_mono (Finset.subset_insert _ _) _)
  intro x hx
  obtain ⟨v,hv,bad,mem⟩ := mem_badBase.mp hx
  rcases Finset.mem_insert.mp hv with rfl|vs
  · exact False.elim (pivot_not_bad S h bad)
  · exact mem_badBase.mpr ⟨v,vs,bad,mem⟩

theorem erase_pivot_badBase {S : Finset (V n)} (h : ¬Old S) :
    badBase (S.erase (pivot S h)) (firstTop S h)=badBase S (firstTop S h) := by
  apply Finset.Subset.antisymm (badBase_mono (Finset.erase_subset _ _) _) _
  intro x hx
  obtain ⟨v,hv,bad,mem⟩ := mem_badBase.mp hx
  have ne : v≠pivot S h := fun e => pivot_not_bad S h (e ▸ bad)
  exact mem_badBase.mpr ⟨v,Finset.mem_erase.mpr ⟨ne,hv⟩,bad,mem⟩

theorem pivot_eq_of_profile {S T : Finset (V n)} (hs : ¬Old S) (ht : ¬Old T)
    (t : firstTop S hs=firstTop T ht)
    (b : badBase S (firstTop S hs)=badBase T (firstTop T ht)) :
    pivot S hs=pivot T ht := by
  apply congrArg Vertex.bottom
  apply Subtype.ext
  change insert (firstTop S hs) (badBase S (firstTop S hs))=
    insert (firstTop T ht) (badBase T (firstTop T ht))
  rw [t] at b
  rw [t,b]

theorem pivot_insert {S : Finset (V n)} (h : ¬Old S) :
    pivot (insert (pivot S h) S) (insert_pivot_not_old h)=pivot S h := by
  apply pivot_eq_of_profile _ _ (insert_pivot_firstTop h)
  rw [insert_pivot_firstTop,insert_pivot_badBase]

theorem pivot_erase {S : Finset (V n)} (h : ¬Old S) :
    pivot (S.erase (pivot S h)) (erase_pivot_not_old h)=pivot S h := by
  apply pivot_eq_of_profile _ _ (erase_pivot_firstTop h)
  rw [erase_pivot_firstTop,erase_pivot_badBase]

end SSet.NativeSubdivisionCylinder.Uniform
