module

public import Mathlib
public import AutomaticCoherence.ExactFacetNativeGrid
public import AutomaticCoherence.TopologicalSimplexAffineBlend
public import AutomaticCoherence.SimplicialRealizationContinuousDescent

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
universe u

/-- Affine coordinates of one actual ordered source triangulation. -/
noncomputable def orderedDescendantCoordinates (n k : Nat)
    (ordering : LinearOrder (ActiveVertex n (k+1))) :
    RealizationChartMap (orderedDescendantSSet.{u} n k ordering) (mk n).toTopObj where
  chart _ p := ⟨fun w => affineBlend w (fun i => (p.down.val i).coord),
    continuous_affineBlend _⟩
  agree f p w := by
    change affineBlend w (fun i => (p.down.val (f.toOrderHom i)).coord) =
      affineBlend (toTopMap f w) (fun i => (p.down.val i).coord)
    exact (affineBlend_pushWeights f w (fun i => (p.down.val i).coord)).symm

theorem blend_active_mem_standardCell {a : SimplexCategory} {n k : Nat}
    (w : a.toTopObj) (V : Fin (a.len+1) → ActiveVertex n k)
    {T : Finset (Label (Fin (n+1)) k)} (mem : ∀ j, (V j).val ∈ T) :
    affineBlend w (fun j => (V j).coord) ∈ standardCell n k T := by
  classical
  let w' (q : Label (Fin (n+1)) k) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => (V i).val=q), (w.val i : ℝ)
  have lift (j : Fin (a.len+1)) : j∈(Finset.univ : Finset (Fin (a.len+1))) → (V j).val∈T :=
    fun _ => mem j
  refine ⟨w',⟨fun i _ => Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _),?_⟩,?_⟩
  · rw [show (∑ q ∈ T, w' q)=(∑ i, (w.val i : ℝ)) from
      Finset.sum_fiberwise_of_maps_to lift (fun i => (w.val i : ℝ))]
    exact_mod_cast w.property
  · funext j
    change ((∑ i, w.val i * (V i).coord.val j : NNReal) : ℝ) =
      (∑ q ∈ T, w' q • point (e n) k q) j
    rw [Finset.sum_apply,NNReal.coe_sum]
    simp only [NNReal.coe_mul,ActiveVertex.coord_eq,Pi.smul_apply,smul_eq_mul]
    rw [←Finset.sum_fiberwise_of_maps_to lift (fun i =>
      (w.val i : ℝ) * point (e n) k (V i).val j)]
    apply Finset.sum_congr rfl
    intro q hq
    unfold w'
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

end SSet
