module

public import AutomaticCoherence.TopologicalFaceCoordinates
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

namespace SimplexCategory
open CategoryTheory

/-- The actual barycentric horn: at least one nonmissing face coordinate is
zero. No hypothesis on the topological target is needed. -/
def geometricHorn {n : Nat} (k : Fin (n+2)) : Set (mk (n+1)).toTopObj :=
  {x | ∃ i : Fin (n+2), i≠k ∧ x.val i = 0}

private def remaining {n : Nat} (k : Fin (n+2)) : Finset (Fin (n+2)) := Finset.univ.erase k

private theorem remaining_nonempty {n : Nat} (k : Fin (n+2)) : (remaining k).Nonempty :=
  ⟨k.succAbove 0, by simp [remaining]⟩

private noncomputable def minRemaining {n : Nat} (k : Fin (n+2)) (x : (mk (n+1)).toTopObj) : NNReal :=
  (remaining k).inf' (remaining_nonempty k) x.val

private theorem minRemaining_le {n : Nat} (k i : Fin (n+2)) (hi : i≠k)
    (x : (mk (n+1)).toTopObj) :
    minRemaining k x ≤ x.val i :=
  Finset.inf'_le _ (by simp [remaining,hi])

private theorem minRemaining_continuous {n : Nat} (k : Fin (n+2)) :
    Continuous (minRemaining k) := by
  apply Continuous.finset_inf'_apply (remaining_nonempty k)
  intro i _
  exact (continuous_apply i).comp continuous_subtype_val

noncomputable def retractedCoordinate {n : Nat} (k : Fin (n+2))
    (x : (mk (n+1)).toTopObj) (j : Fin (n+2)) : NNReal :=
  if j=k then x.val k + ∑ _i ∈ remaining k, minRemaining k x
  else x.val j - minRemaining k x

theorem newCoordinates_sum {n : Nat} (k : Fin (n+2)) (x : (mk (n+1)).toTopObj) :
    ∑ j : Fin (n+2), retractedCoordinate k x j = 1 := by
  have hk : k ∈ (Finset.univ : Finset (Fin (n+2))) := Finset.mem_univ _
  have hsum : ∑ j : Fin (n+2), x.val j = 1 := x.property
  have hnew := Finset.sum_erase_add Finset.univ (retractedCoordinate k x) hk
  have hold := Finset.sum_erase_add Finset.univ (fun i => x.val i) hk
  change (∑ j ∈ remaining k, retractedCoordinate k x j) + _ = _ at hnew
  change (∑ j ∈ remaining k, x.val j) + x.val k = ∑ j, x.val j at hold
  have hrest :
    (∑ j ∈ remaining k, retractedCoordinate k x j) + (∑ _j ∈ remaining k, minRemaining k x) =
      ∑ j ∈ remaining k, x.val j := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j≠k := (Finset.mem_erase.mp hj).1
    simp only [retractedCoordinate, if_neg hne]
    exact tsub_add_cancel_of_le (minRemaining_le k j hne x)
  rw [←hnew, retractedCoordinate, if_pos rfl]
  rw [←hsum]
  refine Eq.trans ?_ hold
  rw [←hrest]
  ac_rfl

/-- Continuous barycentric retraction to a horn. Subtract the minimum
nonmissing coordinate from every nonmissing coordinate and add all removed
mass to the missing coordinate. -/
noncomputable def geometricHornRetract {n : Nat} (k : Fin (n+2)) :
    C((mk (n+1)).toTopObj,(mk (n+1)).toTopObj) where
  toFun x := ⟨retractedCoordinate k x, newCoordinates_sum k x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have hx (i : Fin (n+2)) : Continuous (fun x : (mk (n+1)).toTopObj => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    by_cases h : j=k
    · simp only [retractedCoordinate, if_pos h]
      exact (hx k).add (continuous_finset_sum _ (fun _ _ => minRemaining_continuous k))
    · simp only [retractedCoordinate, if_neg h, NNReal.sub_def]
      exact continuous_real_toNNReal.comp
        ((NNReal.continuous_coe.comp (hx j)).sub (NNReal.continuous_coe.comp (minRemaining_continuous k)))

theorem geometricHornRetract_mem {n : Nat} (k : Fin (n+2)) (x : (mk (n+1)).toTopObj) :
    geometricHornRetract k x ∈ geometricHorn k := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_mem_eq_inf' (remaining_nonempty k) x.val
  have hne : j≠k := (Finset.mem_erase.mp hj).1
  refine ⟨j, hne, ?_⟩
  change retractedCoordinate k x j = 0
  rw [retractedCoordinate, if_neg hne]
  change minRemaining k x = x.val j at hm
  rw [hm, tsub_self]

theorem geometricHornRetract_fixes {n : Nat} (k : Fin (n+2)) (x : (mk (n+1)).toTopObj)
    (hx : x ∈ geometricHorn k) : geometricHornRetract k x = x := by
  obtain ⟨j,hj,hz⟩ := hx
  have hm : minRemaining k x = 0 := by
    have h := minRemaining_le k j hj x
    rw [hz] at h
    exact le_antisymm h (zero_le)
  apply toTopObj.ext
  funext i
  change retractedCoordinate k x i = x.val i
  by_cases hi : i=k
  · subst i
    simp [retractedCoordinate, hm]
  · simp [retractedCoordinate, hm, hi]

/-- The actual continuous retraction with codomain the topological horn. -/
noncomputable def geometricHornProjection {n : Nat} (k : Fin (n+2)) :
    C((mk (n+1)).toTopObj, geometricHorn k) where
  toFun x := ⟨geometricHornRetract k x, geometricHornRetract_mem k x⟩
  continuous_toFun := (geometricHornRetract k).continuous.subtype_mk _

end SimplexCategory
