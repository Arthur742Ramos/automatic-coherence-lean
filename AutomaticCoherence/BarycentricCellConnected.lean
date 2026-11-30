module

public import AutomaticCoherence.MarkedChartStarLift
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped BigOperators NNReal
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open SimplexCategory

private def realCoord (n : Nat) (p : (mk n).toTopObj) : Fin (n+1) → ℝ :=
  fun i => (p.val i : ℝ)

private theorem realCoord_embedding (n : Nat) : Topology.IsEmbedding (realCoord n) := by
  letI := toTopObj_compact (mk n)
  have continuous : Continuous (realCoord n) := by
    apply continuous_pi
    intro i
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
  apply (continuous.isClosedEmbedding ?_).isEmbedding
  intro x y eq
  apply toTopObj.ext
  funext i
  exact NNReal.coe_injective (congrFun eq i)

private theorem convex_standardCell_image (n k : Nat) (T : Finset (Label (Fin (n+1)) k)) :
    Convex ℝ (realCoord n '' standardCell n k T) := by
  intro x hx y hy a b ap bp sum
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  obtain ⟨l,hl,eL⟩ := hp
  obtain ⟨r,hr,eR⟩ := hq
  let w (i : Label (Fin (n+1)) k) := a*l i+b*r i
  have hw : Weights T w := by
    constructor
    · intro i hi
      exact add_nonneg (mul_nonneg ap (hl.1 i hi)) (mul_nonneg bp (hr.1 i hi))
    · simp [w,Finset.sum_add_distrib,←Finset.mul_sum,hl.2,hr.2,sum]
  let z : (mk n).toTopObj := ⟨fun i => ⟨a*(p.val i : ℝ)+b*(q.val i : ℝ),by positivity⟩,by
    apply NNReal.coe_injective
    erw [NNReal.coe_sum]
    have pE : (∑ i : Fin (n+1),(p.val i : ℝ))=1 := by
      have E : (∑ i : Fin (n+1),p.val i)=1 := p.property
      rw [←NNReal.coe_sum,E]; rfl
    have qE : (∑ i : Fin (n+1),(q.val i : ℝ))=1 := by
      have E : (∑ i : Fin (n+1),q.val i)=1 := q.property
      rw [←NNReal.coe_sum,E]; rfl
    change (∑ i : Fin (n+1), (a*(p.val i : ℝ)+b*(q.val i : ℝ)))=1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,pE,qE,mul_one,mul_one,sum]⟩
  have zE : realCoord n z = a • realCoord n p+b • realCoord n q := rfl
  refine ⟨z,⟨w,hw,?_⟩,zE⟩
  change realCoord n z = _
  rw [zE,show realCoord n p=∑ i ∈ T, l i • point (e n) k i from eL,
    show realCoord n q=∑ i ∈ T, r i • point (e n) k i from eR]
  simp [w,add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

/-- Each actual closed geometric descendant cell is preconnected,
including faces of every dimension; this is from its convex geometry. -/
theorem standardCell_preconnected (n k : Nat) (T : Finset (Label (Fin (n+1)) k)) :
    IsPreconnected (standardCell n k T) :=
  (realCoord_embedding n).isInducing.isPreconnected_image.mp (convex_standardCell_image n k T).isPreconnected

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
