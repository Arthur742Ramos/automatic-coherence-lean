module

public import Mathlib
public import AutomaticCoherence.ContinuousTracksAsTriangles
public import AutomaticCoherence.RelativeEmbeddedCarrier
public import AutomaticCoherence.RealizationCharacteristicFibers

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Topology
open scoped BigOperators NNReal unitInterval
namespace SSet.EndpointCone
open SimplexCategory unitInterval

/-- The literal geometric cone, with new first coordinate equal to
`1-t` and all old coordinates multiplied by `t`. -/
noncomputable def cone (n : ℕ) : C((mk n).toTopObj × I,(mk (n+1)).toTopObj) := by
  let w (z : (mk n).toTopObj × I) : Fin (n+2)→NNReal :=
    Fin.cases (toNNReal (symm z.2)) (fun i => toNNReal z.2*z.1.val i)
  have total (z : (mk n).toTopObj × I) : (∑ i, w z i)=1 := by
    rw [Fin.sum_univ_succ]
    change toNNReal (symm z.2)+(∑ i, toNNReal z.2*z.1.val i)=1
    rw [←Finset.mul_sum,z.1.property,mul_one]
    apply NNReal.eq
    simp
  refine ⟨fun z => ⟨w z,total z⟩,(continuous_pi ?_).subtype_mk _⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (toNNReal_continuous.comp continuous_symm).comp continuous_snd
  · exact (toNNReal_continuous.comp continuous_snd).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))

theorem cone_head (n : ℕ) (x : (mk n).toTopObj) (t : I) :
    (cone n (x,t)).val 0=toNNReal (symm t) := rfl

theorem cone_tail (n : ℕ) (x : (mk n).toTopObj) (t : I) (i : Fin (n+1)) :
    (cone n (x,t)).val i.succ=toNNReal t*x.val i := rfl

theorem cone_surjective (n : ℕ) : Function.Surjective (cone n) := by
  intro y
  let s := ∑ i : Fin (n+1), y.val i.succ
  have sum : y.val 0+s=1 := (Fin.sum_univ_succ y.val).symm.trans y.property
  have sle : s≤1 := by rw [←sum]; exact le_add_of_nonneg_left (zero_le)
  let t : I := ⟨s,⟨s.property,by exact_mod_cast sle⟩⟩
  have hr : toNNReal (symm t)=y.val 0 := by
    apply NNReal.eq
    change 1-(s:ℝ)=_
    have e : ((y.val 0 : NNReal):ℝ)+(s:ℝ)=1 := by exact_mod_cast sum
    linarith
  by_cases h : s=0
  · refine ⟨(geometricVertex (mk n) 0,t),?_⟩
    apply toTopObj.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hr
    · rw [cone_tail]
      have tz : toNNReal t=0 := by change s=0; exact h
      rw [tz,zero_mul]
      have upper : y.val j.succ ≤ s := Finset.single_le_sum (f := fun i : Fin (n+1) => y.val i.succ) (fun _ _ => zero_le) (Finset.mem_univ j)
      exact (le_antisymm (h ▸ upper) (zero_le)).symm
  · let x : (mk n).toTopObj :=
      ⟨fun j => y.val j.succ/s,by
        change (∑ j : Fin (n+1), y.val j.succ/s)=1
        simp_rw [div_eq_mul_inv]
        rw [←Finset.sum_mul,←div_eq_mul_inv,div_self h]⟩
    refine ⟨(x,t),?_⟩
    apply toTopObj.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hr
    · rw [cone_tail]
      change s * (y.val j.succ/s)=_
      rw [mul_comm,div_mul_cancel₀ _ h]

theorem cone_fibres (n : ℕ) (x y : (mk n).toTopObj × I) (h : cone n x=cone n y) :
    x=y ∨ (x.2=0 ∧ y.2=0) := by
  obtain ⟨p,t⟩ := x
  obtain ⟨q,s⟩ := y
  have ts : t=s := by
    have eq := congrArg (fun z : (mk (n+1)).toTopObj => ((z.val 0 : NNReal):ℝ)) h
    change 1-(t:ℝ)=1-(s:ℝ) at eq
    exact Subtype.ext (by linarith)
  subst s
  by_cases tz : t=0
  · exact Or.inr ⟨tz,tz⟩
  · left
    congr 1
    apply toTopObj.ext
    funext i
    have eq := congrArg (fun z : (mk (n+1)).toTopObj => z.val i.succ) h
    change toNNReal t * p.val i = toNNReal t * q.val i at eq
    have ne : toNNReal t ≠ 0 := fun z => tz (Subtype.ext (congrArg NNReal.toReal z))
    exact mul_left_cancel₀ ne eq

theorem cone_quotient (n : ℕ) : Topology.IsQuotientMap (cone n) := by
  letI := toTopObj_compact (mk n)
  exact Topology.IsQuotientMap.of_surjective_continuous (cone_surjective n) (cone n).continuous

theorem cone_one (n : ℕ) (p : (mk n).toTopObj) :
    cone n (p,1)=toTopMap (δ (0 : Fin (n+2))) p := by
  apply toTopObj.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cone_head,topFace_omitted]
    apply NNReal.eq
    simp
  · rw [cone_tail]
    change (1 : NNReal)*p.val j=(toTopMap (δ (0 : Fin (n+2))) p).val j.succ
    rw [one_mul]
    exact (topFace_atImage (0 : Fin (n+2)) p j).symm

theorem geometricVertex_coord (a : SimplexCategory) (i j : Fin (a.len+1)) :
    (geometricVertex a i).val j=if i=j then 1 else 0 := by
  classical
  change (∑ k ∈ Finset.univ.filter (fun k : Fin 1 => i=j),
    (default : (mk 0).toTopObj).val k) = _
  by_cases h : i=j <;> simp [h]

theorem cone_zero (n : ℕ) (p : (mk n).toTopObj) :
    cone n (p,0)=geometricVertex (mk (n+1)) 0 := by
  apply toTopObj.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cone_head,geometricVertex_coord,if_pos rfl]
    apply NNReal.eq
    simp
  · rw [cone_tail,geometricVertex_coord,if_neg (Ne.symm (Fin.succ_ne_zero j))]
    change (0:NNReal)*p.val j=_
    rw [zero_mul]

end SSet.EndpointCone
