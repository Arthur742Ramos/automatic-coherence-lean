module

public import AutomaticCoherence.FiniteBarycentricRankRecovery
public import Mathlib

@[expose] public section

open scoped BigOperators NNReal
namespace FiniteBarycentricRankRecovery

section
variable {V : Type*} [DecidableEq V] [Fintype V] {n : Nat}
  (C : Fin (n+1) → Finset V) (last : C (Fin.last n) = Finset.univ)

include last

private theorem hit_nonempty (x : V) : (Finset.univ.filter (fun i => x ∈ C i)).Nonempty :=
  ⟨Fin.last n,by simp [last]⟩

/-- The unique entry index of a vertex of the terminal carrier in a
literal nested flag of its face occurrence subsets. -/
noncomputable def entryRank (x : V) : Fin (n+1) :=
  (Finset.univ.filter (fun i => x ∈ C i)).min' (hit_nonempty C last x)

theorem entryRank_mem (x : V) : x ∈ C (entryRank C last x) := by
  have h := Finset.min'_mem _ (hit_nonempty C last x)
  exact (Finset.mem_filter.mp h).2

theorem entryRank_le_iff (mono : Monotone C) (x : V) (i : Fin (n+1)) :
    entryRank C last x ≤ i ↔ x ∈ C i := by
  constructor
  · intro h
    exact mono h (entryRank_mem C last x)
  · intro h
    exact Finset.min'_le (Finset.univ.filter (fun j : Fin (n+1) => x ∈ C j)) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem entryRank_surj (strict : StrictMono C) (first : (C 0).Nonempty) :
    Function.Surjective (entryRank C last) := by
  intro i
  by_cases e : i=0
  · subst i
    obtain ⟨x,hx⟩ := first
    exact ⟨x,le_antisymm ((entryRank_le_iff C last strict.monotone x 0).mpr hx) (Fin.zero_le _)⟩
  · have iph : 0 < i.val := by
      have hn : i.val ≠ 0 := fun h => e (Fin.ext h)
      omega
    let prev : Fin (n+1) := ⟨i.val-1,by have z := i.isLt; omega⟩
    have prev_lt : prev < i := by change i.val-1<i.val; omega
    have proper := strict prev_lt
    have hx : ∃ x ∈ C i, x ∉ C prev := by
      by_contra! all
      exact proper.not_ge (show C i ⊆ C prev from all)
    obtain ⟨x,xi,xprev⟩ := hx
    have l := (entryRank_le_iff C last strict.monotone x i).mpr xi
    have h := lt_of_not_ge (fun h => xprev ((entryRank_le_iff C last strict.monotone x prev).mp h))
    refine ⟨x,Fin.ext ?_⟩
    change (entryRank C last x).val ≤ i.val at l
    change i.val-1 < (entryRank C last x).val at h
    omega

/-- Exact occurrence membership, not merely source label identity, is
recoverable as the initial segment determined by the weighted sum. -/
theorem nestedFaceWeighted_tail (mono : Monotone C) (weights : Fin (n+1) → NNReal) (x : V) :
    (∑ j ∈ Finset.univ.filter (fun j => x ∈ C j), weights j) =
    tail weights (entryRank C last x) := by
  unfold tail
  congr 1
  ext j
  simp [entryRank_le_iff C last mono x j]

end

/-- Equality of positive coordinate profiles recovers the number of
faces in the flag, and after that identification recovers the literal
occurrence subsets and all scaled coefficients. -/
theorem weighted_nested_faces_injective {V : Type*} [DecidableEq V] [Fintype V] {n m : Nat}
    (C : Fin (n+1) → Finset V) (D : Fin (m+1) → Finset V)
    (C_last : C (Fin.last n) = Finset.univ) (D_last : D (Fin.last m) = Finset.univ)
    (C_inc : StrictMono C) (D_inc : StrictMono D)
    (C_first : (C 0).Nonempty) (D_first : (D 0).Nonempty)
    (a : Fin (n+1) → NNReal) (b : Fin (m+1) → NNReal)
    (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i)
    (e : ∀ x : V, (∑ i ∈ Finset.univ.filter (fun i => x ∈ C i), a i) =
                   ∑ i ∈ Finset.univ.filter (fun i => x ∈ D i), b i) :
    n=m ∧ HEq C D ∧ HEq a b := by
  have E : tail a ∘ entryRank C C_last = tail b ∘ entryRank D D_last := by
    funext x
    exact (nestedFaceWeighted_tail C C_last C_inc.monotone a x).symm.trans
      ((e x).trans (nestedFaceWeighted_tail D D_last D_inc.monotone b x))
  obtain ⟨cp,nm⟩ := liftStrictAnti_same_rank _ _
    (entryRank_surj C C_last C_inc C_first) (entryRank_surj D D_last D_inc D_first)
    _ _ (tail_strictAnti a ap) (tail_strictAnti b bp) E
  have nh : n=m := Nat.succ.inj nm
  subst m
  have ranks : entryRank C C_last = entryRank D D_last := by
    funext x
    exact Fin.ext (cp x)
  have CD : C=D := by
    funext i
    ext x
    rw [←entryRank_le_iff C C_last C_inc.monotone,
      ←entryRank_le_iff D D_last D_inc.monotone,ranks]
  refine ⟨rfl,heq_of_eq CD,heq_of_eq (tail_injective ?_)⟩
  funext i
  obtain ⟨x,hx⟩ := entryRank_surj C C_last C_inc C_first i
  have h := congrFun E x
  change tail a (entryRank C C_last x)=tail b (entryRank D D_last x) at h
  rw [←ranks,hx] at h
  exact h

end FiniteBarycentricRankRecovery
