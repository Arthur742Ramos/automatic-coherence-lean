module

public import AutomaticCoherence.TopologicalSimplexMix
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped BigOperators NNReal
namespace SimplexCategory

/-- The actual equal-coordinate barycenter of each standard simplex. -/
noncomputable def standardBarycenter (a : SimplexCategory) : a.toTopObj :=
  ⟨fun _ => (a.len+1 : NNReal)⁻¹,by
    change (∑ _j : Fin (a.len+1), (a.len+1 : NNReal)⁻¹) = 1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)⟩

/-- Finite barycentric blending with an actual coordinate simplex of
weights and a literal family of points of one target simplex. -/
noncomputable def affineBlend {a b : SimplexCategory} (w : a.toTopObj)
    (pt : Fin (a.len+1) → b.toTopObj) : b.toTopObj :=
  ⟨fun j => ∑ i, w.val i*(pt i).val j,by
    change (∑ j : Fin (b.len+1), ∑ i : Fin (a.len+1), w.val i*(pt i).val j)=1
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,show ∀ i, (∑ j : Fin (b.len+1),(pt i).val j)=1
      from fun i => (pt i).property,mul_one]
    exact w.property⟩

theorem continuous_affineBlend {a b : SimplexCategory}
    (pt : Fin (a.len+1) → b.toTopObj) : Continuous (fun w : a.toTopObj => affineBlend w pt) := by
  unfold affineBlend
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)

/-- Affine blending is natural under arbitrary simplex operators on
the carrier, including sum-pushforward along degeneracies. -/
theorem toTopMap_affineBlend {a b c : SimplexCategory} (f : b ⟶ c)
    (w : a.toTopObj) (pt : Fin (a.len+1) → b.toTopObj) :
    toTopMap f (affineBlend w pt) = affineBlend w (fun i => toTopMap f (pt i)) := by
  apply toTopObj.ext
  funext j
  change (∑ k ∈ Finset.univ.filter (fun k => f.toOrderHom k=j),
      ∑ i : Fin (a.len+1), w.val i*(pt i).val k) =
    ∑ i : Fin (a.len+1), w.val i*(∑ k ∈ Finset.univ.filter
      (fun k => f.toOrderHom k=j), (pt i).val k)
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Pushing the barycentric weights forward equals reindexing their
points. This covers repeated carrier flags and zero weights together. -/
theorem affineBlend_pushWeights {a b c : SimplexCategory} (f : a ⟶ b)
    (w : a.toTopObj) (pt : Fin (b.len+1) → c.toTopObj) :
    affineBlend (toTopMap f w) pt = affineBlend w (fun i => pt (f.toOrderHom i)) := by
  classical
  apply toTopObj.ext
  funext j
  change (∑ k : Fin (b.len+1),
     (∑ i ∈ Finset.univ.filter (fun i => f.toOrderHom i=k), w.val i)*(pt k).val j) =
    ∑ i : Fin (a.len+1), w.val i*(pt (f.toOrderHom i)).val j
  simp only [Finset.sum_mul,Finset.sum_filter,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem (f.toOrderHom i) (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]

end SimplexCategory
