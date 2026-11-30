module

public import Mathlib
public import AutomaticCoherence.SingularOrdinaryPrism
public import AutomaticCoherence.OrderedPrismNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory unitInterval OrdinaryKanMappingPath

private theorem time_zero_or_one (t : Fin 2) : t=0 ∨ t=1 := by
  fin_cases t <;> simp

theorem read_time_zero_mass {n : ℕ} (s : Fin (n+1) →o Fin 2) (x : (mk n).toTopObj) :
    1-(intervalRead (toTopMap (Hom.mk s : mk n ⟶ mk 1) x) : ℝ) =
      ∑ i : Fin (n+1), if s i=0 then (x.val i : ℝ) else 0 := by
  change 1-(1-(↑((toTopMap (Hom.mk s : mk n ⟶ mk 1) x).val 0) : ℝ))=_
  simp only [sub_sub_cancel]
  change (↑(∑ i ∈ Finset.univ.filter (fun i => s i=0), x.val i) : ℝ)=_
  erw [NNReal.coe_sum,Finset.sum_filter]

private theorem prefix_eq_filter {n : ℕ} (x : (mk n).toTopObj) (l : ℕ) (hl : l ≤ n+1) :
    prefixMass x l=∑ i : Fin (n+1), if i.val < l then (x.val i : ℝ) else 0 := by
  let f : ℕ → ℝ := fun i => if i < l then weight x i else 0
  have e : (∑ i ∈ Finset.range (n+1), f i) = ∑ i ∈ Finset.range l, f i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hl)
    intro i _ hi
    simp only [Finset.mem_range,not_lt] at hi
    simp [f,hi]
  unfold prefixMass
  calc
    _ = ∑ i ∈ Finset.range l, f i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [f,Finset.mem_range.mp hi]
    _ = ∑ i ∈ Finset.range (n+1), f i := e.symm
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (f:=f)]
      apply Finset.sum_congr rfl
      intro i hi
      simp [f,weight,i.isLt]

/-- On the graph of a monotone two-valued time map the ordinary clamp-split
has exactly the old barycentric mass, and no mass on the opposite choices. -/
theorem graphMass {n : ℕ} (s : Fin (n+1) →o Fin 2) (x : (mk n).toTopObj)
    (i : Fin (n+1)) (t : Fin 2) :
    mass (intervalRead (toTopMap (Hom.mk s : mk n ⟶ mk 1) x), x) (i,t) =
      if t=s i then x.val i else 0 := by
  let v := intervalRead (toTopMap (Hom.mk s : mk n ⟶ mk 1) x)
  have h₁ (e : s i=0) : upper v x i=0 := by
    apply high_eq_zero_of_le_cut _ _ _ (prefix_mono x (by omega))
    rw [prefix_eq_filter x (i.val+1) (by omega), read_time_zero_mass]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j.val < i.val+1
    · have ji : j ≤ i := by omega
      have H := s.monotone ji
      rw [e] at H
      have sj : s j=0 := le_antisymm H (Fin.zero_le _)
      simp [hj,sj]
    · simp [hj]; split <;> positivity
  have h₀ (e : s i=1) : lower v x i=0 := by
    apply low_eq_zero_of_cut_le _ _ _ (prefix_mono x (by omega))
    rw [prefix_eq_filter x i.val (by omega), read_time_zero_mass]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : s j=0
    · have hji : j.val < i.val := by
        by_contra! hji
        have st := s.monotone (show i ≤ j from hji)
        rw [e,hj] at st
        exact (by decide : ¬ (1 : Fin 2)≤0) st
      simp [hj,hji]
    · simp [hj]; split <;> positivity
  rcases time_zero_or_one t with rfl|rfl <;> rcases time_zero_or_one (s i) with si|si
  · rw [if_pos si.symm]
    apply NNReal.eq
    change lower v x i=(x.val i : ℝ)
    have e := split_coord v x i
    rwa [h₁ si,add_zero] at e
  · rw [if_neg (by rw [si]; decide)]
    exact NNReal.eq (h₀ si)
  · rw [if_neg (by rw [si]; decide)]
    exact NNReal.eq (h₁ si)
  · rw [if_pos si.symm]
    apply NNReal.eq
    change upper v x i=(x.val i : ℝ)
    have e := split_coord v x i
    rwa [h₀ si,zero_add] at e

end SSet.OrderedPrismMass
