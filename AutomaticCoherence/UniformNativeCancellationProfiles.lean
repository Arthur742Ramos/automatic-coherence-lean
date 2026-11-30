module

public import AutomaticCoherence.NativeSubdivisionCylinderLocal
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.Uniform
open SimplexCategory
universe u
variable {n : Nat}

abbrev I (n : Nat) := Fin (n+1)
abbrev V (n : Nat) := Vertex (I n)

def Chain (S : Finset (V n)) : Prop :=
  ∀ ⦃x y⦄, x∈S → y∈S → x ≤ y ∨ y ≤ x

noncomputable def foot (S : Finset (V n)) : Finset (I n) := by
  classical
  exact S.biUnion footprint

theorem mem_foot {S : Finset (V n)} {i : I n} :
    i∈foot S ↔ ∃ v∈S, i∈footprint v := by
  classical
  exact Finset.mem_biUnion

def Old (S : Finset (V n)) : Prop :=
    (∀ v∈S, IsBottom v) ∨ ∃ i : I n, i∉foot S

theorem old_down {S T : Finset (V n)} (h : S⊆T) (old : Old T) : Old S := by
  rcases old with all | ⟨i,miss⟩
  · exact Or.inl (fun v hv => all v (h hv))
  · refine Or.inr ⟨i,fun H => miss ?_⟩
    obtain ⟨v,hv,hi⟩ := mem_foot.mp H
    exact mem_foot.mpr ⟨v,h hv,hi⟩

theorem isTop_of_not_isBottom (v : V n) (h : ¬IsBottom v) : ∃ t, v=Vertex.top t := by
  cases v with
  | bottom _ => exact False.elim (h trivial)
  | top t => exact ⟨t,rfl⟩

noncomputable def topIndices (S : Finset (V n)) : Finset (I n) := by
  classical
  exact Finset.univ.filter fun t => Vertex.top t∈S

theorem mem_topIndices {S : Finset (V n)} {t : I n} :
    t∈topIndices S ↔ Vertex.top t∈S := by
  classical
  simp [topIndices]

theorem topIndices_ne {S : Finset (V n)} (h : ¬ Old S) : (topIndices S).Nonempty := by
  classical
  have hd : ¬∀ v∈S, IsBottom v := fun all => h (Or.inl all)
  push_neg at hd
  obtain ⟨v,hv,hn⟩ := hd
  obtain ⟨t,rfl⟩ := isTop_of_not_isBottom v hn
  exact ⟨t,mem_topIndices.mpr hv⟩

noncomputable def firstTop (S : Finset (V n)) (h : ¬ Old S) : I n :=
  (topIndices S).min' (topIndices_ne h)

theorem firstTop_mem {S : Finset (V n)} (h : ¬Old S) : Vertex.top (firstTop S h)∈S :=
  mem_topIndices.mp (Finset.min'_mem _ _)

theorem firstTop_le {S : Finset (V n)} (h : ¬Old S) {t : I n}
    (mem : Vertex.top t∈S) : firstTop S h ≤ t :=
  Finset.min'_le _ _ (mem_topIndices.mpr mem)

theorem firstTop_eq_of_same_tops {S T : Finset (V n)} (hS : ¬Old S) (hT : ¬Old T)
    (e : ∀ t, Vertex.top t∈S ↔ Vertex.top t∈T) : firstTop S hS=firstTop T hT := by
  apply le_antisymm
  · exact firstTop_le hS ((e _).mpr (firstTop_mem hT))
  · exact firstTop_le hT ((e _).mp (firstTop_mem hS))

theorem firstTop_antitone {S T : Finset (V n)} (hS : ¬Old S) (hT : ¬Old T) (h : S⊆T) :
    firstTop T hT ≤ firstTop S hS := firstTop_le hT (h (firstTop_mem hS))

theorem full_foot {S : Finset (V n)} (h : ¬Old S) (i : I n) : i∈foot S := by
  classical
  exact not_not.mp (fun hi => h (Or.inr ⟨i,hi⟩))

theorem bottom_le_top_of_chain {S : Finset (V n)} (c : Chain S) {t : I n} {B : FaceVertex (I n)}
    (b : Vertex.bottom B∈S) (h : Vertex.top t∈S) : ∀ i∈B.val, i ≤ t := by
  rcases c b h with h|h
  · exact h
  · exact False.elim h

/-- With the bottom and every proper footprint marked, every
unmarked chain's top vertices are exactly one entire suffix. -/
theorem top_suffix {S : Finset (V n)} (c : Chain S) (h : ¬Old S) (i : I n) :
    Vertex.top i∈S ↔ firstTop S h ≤ i := by
  refine ⟨firstTop_le h,fun le => ?_⟩
  rcases eq_or_lt_of_le le with e|lt
  · exact e ▸ firstTop_mem h
  · obtain ⟨v,hv,footv⟩ := mem_foot.mp (full_foot h i)
    cases v with
    | bottom B =>
      exact False.elim ((not_le_of_gt lt) (bottom_le_top_of_chain c hv (firstTop_mem h) i footv))
    | top j =>
      have e : i=j := Finset.mem_singleton.mp footv
      exact e.symm ▸ hv

def IsBad (t : I n) (v : V n) : Prop :=
  IsBottom v ∧ t∉footprint v

noncomputable def badBase (S : Finset (V n)) (t : I n) : Finset (I n) := by
  classical
  exact (S.filter (IsBad t)).biUnion footprint

theorem mem_badBase {S : Finset (V n)} {t i : I n} :
    i∈badBase S t ↔ ∃ v∈S, IsBad t v ∧ i∈footprint v := by
  classical
  simp [badBase,and_assoc]

theorem badBase_mono {S T : Finset (V n)} (h : S⊆T) (t : I n) :
    badBase S t⊆badBase T t := by
  intro i hi
  obtain ⟨v,hv,bad,mem⟩ := mem_badBase.mp hi
  exact mem_badBase.mpr ⟨v,h hv,bad,mem⟩

theorem badBase_avoids {S : Finset (V n)} {t : I n} : t∉badBase S t := by
  intro h
  obtain ⟨v,_,bad,footv⟩ := mem_badBase.mp h
  exact bad.2 footv

theorem badBase_exists {S : Finset (V n)} (c : Chain S) (t : I n) :
    badBase S t=∅ ∨ ∃ B : FaceVertex (I n),
      Vertex.bottom B∈S ∧ IsBad t (.bottom B) ∧ badBase S t=B.val := by
  classical
  by_cases e : (S.filter (IsBad t)).Nonempty
  · obtain ⟨v,vv,max⟩ := Finset.exists_max_image (S.filter (IsBad t)) (fun v => (footprint v).card) e
    obtain ⟨vs,bad⟩ := Finset.mem_filter.mp vv
    cases v with
    | top _ => exact False.elim bad.1
    | bottom B =>
      refine Or.inr ⟨B,vs,bad,?_⟩
      apply Finset.Subset.antisymm
      · intro i hi
        obtain ⟨w,ws,wb,wi⟩ := mem_badBase.mp hi
        cases w with
        | top _ => exact False.elim wb.1
        | bottom D =>
          have dcard : D.val.card ≤ B.val.card := max _ (Finset.mem_filter.mpr ⟨ws,wb⟩)
          rcases c ws vs with sub|sub
          · exact sub wi
          · exact (Finset.eq_of_subset_of_card_le sub dcard) ▸ wi
      · intro i hi
        exact mem_badBase.mpr ⟨.bottom B,vs,bad,hi⟩
  · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    obtain ⟨v,vs,bad,_⟩ := mem_badBase.mp hi
    exact e ⟨v,Finset.mem_filter.mpr ⟨vs,bad⟩⟩

end SSet.NativeSubdivisionCylinder.Uniform
