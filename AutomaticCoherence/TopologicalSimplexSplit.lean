module

public import Mathlib
public import AutomaticCoherence.TopologicalHornCompatibility
public import AutomaticCoherence.ContinuousTracksAsTriangles

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval

namespace SimplexCategory

private theorem split_weights (u : I) : toNNReal (symm u) + toNNReal u = 1 := by ext; simp

/-- Split the middle mass of a triangle point into two pieces. Together
with the native square cone this is the precise tetrahedron parametrization. -/
noncomputable def splitTriangle : C(I×(mk 2).toTopObj,(mk 3).toTopObj) where
  toFun z := ⟨![z.2.val 0, toNNReal (symm z.1)*z.2.val 1, toNNReal z.1*z.2.val 1, z.2.val 2], by
    have sum : ∑ j : Fin 3, z.2.val j=1 := z.2.property
    rw [Fin.sum_univ_three] at sum
    change (∑ j : Fin 4, (![z.2.val 0, toNNReal (symm z.1)*z.2.val 1,
      toNNReal z.1*z.2.val 1, z.2.val 2] : Fin 4 → NNReal) j) = 1
    rw [Fin.sum_univ_four]
    change z.2.val 0 + toNNReal (symm z.1)*z.2.val 1 + toNNReal z.1*z.2.val 1 + z.2.val 2 = 1
    rw [add_assoc (z.2.val 0), ←add_mul, split_weights, one_mul]
    exact sum⟩
  continuous_toFun := by
    refine .subtype_mk (continuous_pi fun j => ?_) _
    have hx (j : Fin 3) : Continuous (fun z : I×(mk 2).toTopObj => z.2.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    fin_cases j
    · exact hx 0
    · exact (toNNReal_continuous.comp (continuous_symm.comp continuous_fst)).mul (hx 1)
    · exact (toNNReal_continuous.comp continuous_fst).mul (hx 1)
    · exact hx 2

theorem splitTriangle_coords (u : I) (x : (mk 2).toTopObj) :
    (splitTriangle (u,x)).val =
      ![x.val 0, toNNReal (symm u)*x.val 1, toNNReal u*x.val 1, x.val 2] := rfl

theorem splitTriangle_surjective : Function.Surjective splitTriangle := by
  intro x
  let y : (mk 2).toTopObj := ⟨![x.val 0,x.val 1+x.val 2,x.val 3], by
    have h : ∑ j : Fin 4, x.val j=1 := x.property
    rw [Fin.sum_univ_four] at h
    change (∑ j : Fin 3, (![x.val 0,x.val 1+x.val 2,x.val 3] : Fin 3 → NNReal) j) = 1
    rw [Fin.sum_univ_three]
    change x.val 0 + (x.val 1 + x.val 2) + x.val 3=1
    simpa [←add_assoc] using h⟩
  let a := (x.val (1 : Fin 4) : ℝ)
  let b := (x.val (2 : Fin 4) : ℝ)
  have ha : 0≤a := (x.val 1).property
  have hb : 0≤b := (x.val 2).property
  by_cases h : a+b=0
  · refine ⟨(0,y), ?_⟩
    apply toTopObj.ext
    rw [splitTriangle_coords]
    funext j
    fin_cases j
    · rfl
    · apply NNReal.eq
      change (1-(0 : I).val)*(a+b)=a
      rw [h]
      linarith
    · apply NNReal.eq
      change (0 : I).val*(a+b)=b
      rw [h]
      linarith
    · rfl
  · have hp : 0<a+b := lt_of_le_of_ne (by linarith) (Ne.symm h)
    let u : I := ⟨b/(a+b), by
      constructor
      · exact div_nonneg hb hp.le
      · apply (div_le_iff₀ hp).2
        linarith⟩
    refine ⟨(u,y), ?_⟩
    apply toTopObj.ext
    rw [splitTriangle_coords]
    funext j
    fin_cases j
    · rfl
    · apply NNReal.eq
      change (1-b/(a+b))*(a+b)=a
      field_simp; ring
    · apply NNReal.eq
      change (b/(a+b))*(a+b)=b
      exact div_mul_cancel₀ b h
    · rfl

/-- Equality after a split preserves the original triangle. The parameter
is unique whenever the original middle mass is nonzero. -/
theorem splitTriangle_fibers {u v : I} {x y : (mk 2).toTopObj}
    (h : splitTriangle (u,x) = splitTriangle (v,y)) :
    x=y ∧ (u=v ∨ x.val (1 : Fin 3)=0) := by
  have e := congrArg Subtype.val h
  change (splitTriangle (u,x)).val = (splitTriangle (v,y)).val at e
  rw [splitTriangle_coords,splitTriangle_coords] at e
  have e0 : x.val (0 : Fin 3)=y.val (0 : Fin 3) := congrFun e (0 : Fin 4)
  have e1 : toNNReal (symm u)*x.val (1 : Fin 3)=toNNReal (symm v)*y.val (1 : Fin 3) :=
    congrFun e (1 : Fin 4)
  have e2 : toNNReal u*x.val (1 : Fin 3)=toNNReal v*y.val (1 : Fin 3) := congrFun e (2 : Fin 4)
  have e3 : x.val (2 : Fin 3)=y.val (2 : Fin 3) := congrFun e (3 : Fin 4)
  have ex : x=y := by
    apply toTopObj.ext
    funext j
    fin_cases j
    · exact e0
    · have s := congrArg₂ (·+·) e1 e2
      dsimp only at s
      rw [←add_mul, ←add_mul, split_weights, split_weights, one_mul,one_mul] at s
      exact s
    · exact e3
  refine ⟨ex, ?_⟩
  subst y
  by_cases hz : x.val (1 : Fin 3)=0
  · exact Or.inr hz
  · left
    apply Subtype.ext
    have ee := congrArg NNReal.toReal e2
    change (u : ℝ)*(x.val 1 : ℝ)=(v : ℝ)*(x.val 1 : ℝ) at ee
    exact mul_right_cancel₀ (fun zero => hz (NNReal.eq zero)) ee

end SimplexCategory
