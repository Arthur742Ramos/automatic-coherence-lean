module

public import Mathlib
public import AutomaticCoherence.MixedPrismDescending

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

def allSides {n : Nat} (i j l : Fin (n+1)) : Prop := i≠l ∧ j < l

theorem fullFacet_cut {n : Nat} {k i : Fin (n+1)} {z : Fin (n+2)}
    (hl : z ≠ lowerPivot k) (hu : z ≠ upperPivot k) (h : (pivotSlot k z).1=i) :
    ∀ p ∈ fullFacet k z, sideFits i k p := by
  intro p hp
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hp
  refine ⟨fun e => ?_,?_⟩
  · have f := pivotProjUnique k hl hu (e.trans h.symm)
    exact ((fullFacet_mem k z _).mp hp).2 (congrArg (pivotSlot k) f)
  · exact pivotSlot_proj_order k l

theorem cut_other {n : Nat} (k i : Fin (n+1)) {z : Fin (n+2)}
    (hl : z ≠ lowerPivot k) (hu : z ≠ upperPivot k) (h : (pivotSlot k z).1=i) : i≠k := by
  intro e
  have h' := h.trans e
  rcases pivotSlot_proj_order k z with ⟨zero,_⟩|⟨one,_⟩
  · apply hl
    apply pivotSlot_inj k
    rw [pivotSlot_lower]
    exact Prod.ext h' zero
  · apply hu
    apply pivotSlot_inj k
    rw [pivotSlot_upper]
    exact Prod.ext h' one

theorem descending_facets_present {n : Nat} (i j k : Fin (n+1)) (jk : j < k) :
    ∀ z, z≠lowerPivot k → old i (allSides i j) (fun l => k < l) (fullFacet k z) := by
  intro z hl
  by_cases hu : z=upperPivot k
  · subst z
    by_cases top : k.val=n
    · apply Or.inl
      right
      refine ⟨0,fun p hp => ?_⟩
      obtain ⟨fit,ne⟩ := (fullFacet_mem k (upperPivot k) p).mp hp
      rw [pivotSlot_upper] at ne
      rcases fit with ⟨zero,_⟩|⟨one,le⟩
      · exact zero
      · have eq : p.1=k := by
          apply Fin.ext
          have h : k.val ≤ p.1.val := le
          have := p.1.isLt
          omega
        exact False.elim (ne (Prod.ext eq one))
    · have kn : k.val < n := by have := k.isLt; omega
      refine Or.inr (Or.inr ⟨⟨k.val+1,by omega⟩,?_,fun p hp => upper_facet_next k kn hp⟩)
      exact Nat.lt_succ_self _
  · by_cases h : (pivotSlot k z).1=i
    · exact Or.inr (Or.inl ⟨k,⟨cut_other k i hl hu h,jk⟩,fullFacet_cut hl hu h⟩)
    · exact Or.inl (fullFacet_other_initial hl hu h)

/-- The descending half really meets each full pivot chart in the
literal horn omitting the lower pivot, in every simplex degree. -/
theorem descending_exact_horn {n : Nat} (i j k : Fin (n+1)) (jk : j < k)
    (a : SimplexCategoryᵒᵖ) (q : (Δ[n+1] : SSet.{u}).obj a) :
    (pivotChart k).app a q ∈
      (supportComplex (old i (allSides i j) (fun l => k < l)) (old_down ..)).obj a ↔
    q ∈ (SSet.horn (n+1) (lowerPivot k)).obj a :=
  support_horn (old_down ..) (descending_facets_present i j k jk)
    (fullFacet_lower_not_old i k j jk _) a q

/-- In the ascending half, j is the very first retained abscissa,
so there is at most one k < j, namely the omitted abscissa i=0.
This is used exactly to avoid requiring an unattached side facet. -/
theorem ascending_facets_present {n : Nat} (i j k : Fin (n+1)) (kj : k < j)
    (first : ∀ l, l < j → l=i) :
    ∀ z, z≠upperPivot k → old i (allSides i j) (fun l => l < k ∨ j < l) (fullFacet k z) := by
  intro z hu
  by_cases hl : z=lowerPivot k
  · subst z
    by_cases bot : k.val=0
    · apply Or.inl
      right
      refine ⟨1,fun p hp => ?_⟩
      obtain ⟨fit,ne⟩ := (fullFacet_mem k (lowerPivot k) p).mp hp
      rw [pivotSlot_lower] at ne
      rcases fit with ⟨zero,le⟩|⟨one,_⟩
      · have eq : p.1=k := by
          apply Fin.ext
          have h : p.1.val ≤ k.val := le
          omega
        exact False.elim (ne (Prod.ext eq zero))
      · exact one
    · have kn : 0 < k.val := Nat.pos_of_ne_zero bot
      refine Or.inr (Or.inr ⟨⟨k.val-1,by omega⟩,Or.inl ?_,fun p hp => lower_facet_previous k kn hp⟩)
      change k.val-1 < k.val
      omega
  · apply Or.inl
    apply fullFacet_other_initial hl hu
    rw [← first k kj]
    intro e
    exact (cut_other k k hl hu e) rfl

theorem ascending_exact_horn {n : Nat} (i j k : Fin (n+1)) (kj : k < j)
    (first : ∀ l, l < j → l=i)
    (a : SimplexCategoryᵒᵖ) (q : (Δ[n+1] : SSet.{u}).obj a) :
    (pivotChart k).app a q ∈
      (supportComplex (old i (allSides i j) (fun l => l < k ∨ j < l)) (old_down ..)).obj a ↔
    q ∈ (SSet.horn (n+1) (upperPivot k)).obj a :=
  support_horn (old_down ..) (ascending_facets_present i j k kj first)
    (fullFacet_upper_not_old i k j kj _) a q

end SSet.MixedPrism
