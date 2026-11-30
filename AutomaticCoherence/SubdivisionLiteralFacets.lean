module

public import Mathlib
public import AutomaticCoherence.MarkedChartStarCompatibility
public import AutomaticCoherence.TopologicalFaceCoordinates

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped BigOperators NNReal
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open SimplexCategory

private def evaluation {n : Nat} (i : Fin (n+1)) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
  ⟨⟨fun f => f i,fun _ _ => rfl⟩,fun _ _ => rfl⟩

/-- A closed geometric descendant lying over the literal deleted
vertex face has exactly zero in the omitted original coordinate. -/
theorem standardCell_on_deleted_vertex {n k : Nat} (i : Fin (n+1))
    {t : Finset (Label (Fin (n+1)) k)} (D : Descendant ({i}ᶜ : Finset (Fin (n+1))) k t)
    {q : (mk n).toTopObj} (hq : q∈standardCell n k t) : q.val i=0 := by
  classical
  obtain ⟨w,_,eq⟩ := hq
  have H : ∀ j ∈ ({i}ᶜ : Finset (Fin (n+1))), evaluation i (e n j)=0 := by
    intro j hj
    change e n j i=0
    have jn : j≠i := by simpa using hj
    simp [e,jn]
  have zero := descendant_constant (e n) (evaluation i) H D
  have out : (q.val i : ℝ)=0 := by
    have v := congrFun eq i
    rw [Finset.sum_apply] at v
    exact v.trans (Finset.sum_eq_zero (fun j hj => by
      change w j*point (e n) k j i=0
      rw [show point (e n) k j i=0 from zero j hj,mul_zero]))
  exact NNReal.coe_injective out

/-- Recover coordinates in the physically named coface of an original
simplex. This is a continuous map on the literal zero-coordinate
subspace, not a general choice of some occurrence with equal labels. -/
noncomputable def pullbackDeletedVertex {m : Nat} (i : Fin (m+2)) :
    C({q : (mk (m+1)).toTopObj // q.val i=0},(mk m).toTopObj) := by
  let f (p : {q : (mk (m+1)).toTopObj // q.val i=0}) : (mk m).toTopObj :=
    ⟨fun j => p.val.val (i.succAbove j),by
      have e : ∑ j : Fin (m+2),p.val.val j=1 := p.val.property
      rw [Fin.sum_univ_succAbove _ i,p.property,zero_add] at e
      exact e⟩
  refine ⟨f,?_⟩
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (continuous_apply (i.succAbove j)).comp (continuous_subtype_val.comp continuous_subtype_val)

theorem push_pullbackDeletedVertex {m : Nat} (i : Fin (m+2))
    (q : {q : (mk (m+1)).toTopObj // q.val i=0}) :
    toTopMap (δ i) (pullbackDeletedVertex i q)=q.val := by
  apply toTopObj.ext
  funext j
  by_cases hj : j=i
  · subst j
    rw [topFace_omitted,q.property]
  · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [topFace_atImage]
    rfl

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
