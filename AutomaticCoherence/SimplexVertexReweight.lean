module

public import Mathlib
public import AutomaticCoherence.TopologicalSimplexAffineBlend

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped BigOperators NNReal
namespace SimplexCategory

noncomputable def weightMass {a : SimplexCategory} (q : a.toTopObj)
    (c : Fin (a.len+1) → NNReal) : NNReal :=
  ∑ i, q.val i*c i

theorem weightMass_pushforward {a b : SimplexCategory} (f : a ⟶ b)
    (q : a.toTopObj) (c : Fin (b.len+1) → NNReal) :
    weightMass (toTopMap f q) c = weightMass q (c ∘ f.toOrderHom) := by
  classical
  change (∑ j : Fin (b.len+1),
    (∑ i ∈ Finset.univ.filter (fun i => f.toOrderHom i=j),q.val i)*c j) =
      ∑ i : Fin (a.len+1),q.val i*c (f.toOrderHom i)
  simp only [Finset.sum_mul,Finset.sum_filter,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem (f.toOrderHom i) (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem continuous_weightMass {T : Type*} [TopologicalSpace T] {a : SimplexCategory}
    (q : T → a.toTopObj) (c : T → Fin (a.len+1) → NNReal)
    (hq : Continuous q) (hc : ∀ i, Continuous (fun t => c t i)) :
    Continuous (fun t => weightMass (q t) (c t)) := by
  exact continuous_finset_sum _ (fun i _ => (((continuous_apply i).comp continuous_subtype_val).comp hq).mul (hc i))

noncomputable def reweightedSimplex {a : SimplexCategory} (q : a.toTopObj)
    (c : Fin (a.len+1) → NNReal) (pos : 0 < weightMass q c) : a.toTopObj :=
  ⟨fun i => (q.val i*c i)*(weightMass q c)⁻¹,by
    change (∑ i, (q.val i*c i)*(weightMass q c)⁻¹)=1
    rw [←Finset.sum_mul]
    exact mul_inv_cancel₀ pos.ne'⟩

theorem continuous_reweightedSimplex {T : Type*} [TopologicalSpace T] {a : SimplexCategory}
    (q : T → a.toTopObj) (c : T → Fin (a.len+1) → NNReal)
    (pos : ∀ t, 0 < weightMass (q t) (c t))
    (hq : Continuous q) (hc : ∀ i, Continuous (fun t => c t i)) :
    Continuous (fun t => reweightedSimplex (q t) (c t) (pos t)) := by
  unfold reweightedSimplex
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact ((((continuous_apply i).comp continuous_subtype_val).comp hq).mul (hc i)).mul
    ((continuous_weightMass q c hq hc).inv₀ (fun t => (pos t).ne'))

theorem reweightedSimplex_pushforward {a b : SimplexCategory} (f : a ⟶ b) (q : a.toTopObj)
    (c : Fin (b.len+1) → NNReal) (pos : 0 < weightMass (toTopMap f q) c) :
    toTopMap f (reweightedSimplex q (c ∘ f.toOrderHom)
      (by rw [←weightMass_pushforward f q]; exact pos)) =
    reweightedSimplex (toTopMap f q) c pos := by
  classical
  apply toTopObj.ext
  funext j
  change (∑ i ∈ Finset.univ.filter (fun i => f.toOrderHom i=j),
    (q.val i*c (f.toOrderHom i))*(weightMass q (c ∘ f.toOrderHom))⁻¹) =
    ((∑ i ∈ Finset.univ.filter (fun i => f.toOrderHom i=j),q.val i)*c j)*
      (weightMass (toTopMap f q) c)⁻¹
  rw [weightMass_pushforward f q,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

end SimplexCategory
