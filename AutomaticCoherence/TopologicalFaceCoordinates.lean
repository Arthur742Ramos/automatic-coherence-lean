module

public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
namespace SimplexCategory

/-- The omitted barycentric coordinate of a geometric coface is zero. -/
theorem topFace_omitted {n : Nat} (i : Fin (n+2)) (x : (mk n).toTopObj) :
    (toTopMap (δ i) x).val i = 0 := by
  change ∑ k ∈ Finset.univ.filter (fun k => i.succAbove k=i), x.val k = 0
  simp [Fin.succAbove_ne]

/-- Along the retained coordinates a geometric coface is literal insertion
of a zero, not a change of parameterization. -/
theorem topFace_atImage {n : Nat} (i : Fin (n+2)) (x : (mk n).toTopObj) (j : Fin (n+1)) :
    (toTopMap (δ i) x).val (i.succAbove j) = x.val j := by
  change ∑ k ∈ Finset.univ.filter (fun k => i.succAbove k=i.succAbove j), x.val k = x.val j
  have hf : Finset.univ.filter (fun k => i.succAbove k=i.succAbove j) = {j} := by
    ext k
    simp [Fin.succAbove_right_injective.eq_iff]
  rw [hf, Finset.sum_singleton]

/-- Every point on the zero coordinate face has an actual preimage under
the named geometric coface. -/
theorem topFace_image {n : Nat} (i : Fin (n+2)) (y : (mk (n+1)).toTopObj)
    (zero : y.val i = 0) : ∃ x : (mk n).toTopObj, toTopMap (δ i) x = y := by
  let x : (mk n).toTopObj := ⟨fun j => y.val (i.succAbove j), by
    have h : ∑ j : Fin (n+2), y.val j = 1 := y.property
    rw [Fin.sum_univ_succAbove _ i, zero, zero_add] at h
    exact h⟩
  refine ⟨x, ?_⟩
  apply toTopObj.ext
  funext j
  by_cases hij : j=i
  · subst j
    rw [topFace_omitted, zero]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
    exact topFace_atImage i x k

end SimplexCategory
