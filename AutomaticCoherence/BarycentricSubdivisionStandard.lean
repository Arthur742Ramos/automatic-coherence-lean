module

public import AutomaticCoherence.BarycentricSubdivisionIterated
public import AutomaticCoherence.TopologicalFaceCoordinates
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped BigOperators NNReal
open SimplexCategory
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

section Affine
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A linear functional constant on the original face remains exactly
constant on all chosen descendant vertices. -/
theorem descendant_constant (P : ι → V) (L : V →ₗ[ℝ] ℝ) {s : Finset ι} {a : ℝ}
    (H : ∀ i ∈ s, L (P i)=a) {k : ℕ} {t : Finset (Label ι k)}
    (D : Descendant s k t) : ∀ i ∈ t, L (point P k i)=a := by
  induction k with
  | zero =>
    change t=s at D
    subst t
    exact H
  | succ k ih =>
    obtain ⟨p,pr,hC⟩ := D
    intro i hi
    obtain ⟨non,sub⟩ := hC.2.1 i hi
    change L (center (point P k) i)=a
    obtain ⟨u, hu⟩ : ∃ u : Finset (Label ι k), u = i := ⟨i, rfl⟩
    subst hu
    have hnum : (u.card : ℝ) ≠ 0 := by exact_mod_cast non.card_ne_zero
    rw [center,map_smul,map_sum,Finset.sum_congr rfl (fun j hj => ih pr j (sub hj)),
      Finset.sum_const,nsmul_eq_mul,smul_eq_mul]
    rw [←mul_assoc,inv_mul_cancel₀ hnum,one_mul]

theorem descendant_nonnegative (P : ι → V) (L : V →ₗ[ℝ] ℝ) {s : Finset ι}
    (H : ∀ i ∈ s, 0 ≤ L (P i)) {k : ℕ} {t : Finset (Label ι k)}
    (D : Descendant s k t) : ∀ i ∈ t, 0 ≤ L (point P k i) := by
  induction k with
  | zero =>
    change t=s at D
    subst t
    exact H
  | succ k ih =>
    obtain ⟨p,pr,hC⟩ := D
    intro i hi
    obtain ⟨_,sub⟩ := hC.2.1 i hi
    change 0≤ L (center (point P k) i)
    obtain ⟨u, hu⟩ : ∃ u : Finset (Label ι k), u = i := ⟨i, rfl⟩
    subst hu
    rw [center,map_smul,map_sum,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun j hj => ih pr j (sub hj)))

end Affine

def e (n : ℕ) (i : Fin (n+1)) : Fin (n+1) → ℝ :=
  fun j => if i=j then 1 else 0

private def evalCoord {n : ℕ} (i : Fin (n+1)) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
  ⟨⟨fun x => x i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def coordSum (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, v j
  map_add' u v := Finset.sum_add_distrib
  map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]

def ell1 (n : ℕ) : Gauge (Fin (n+1) → ℝ) where
  val v := ∑ j, |v j|
  zero := by simp
  add_le u v := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => abs_add_le _ _)
  scale c v := by simp only [Pi.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

theorem e_bound (n : ℕ) (i j : Fin (n+1)) :
    (ell1 n).val (e n i-e n j) ≤ (n : ℝ)+1 := by
  change (∑ k, |e n i k-e n j k|) ≤ (n : ℝ)+1
  have b (k : Fin (n+1)) : |e n i k-e n j k| ≤ 1 := by
    by_cases h1 : i=k <;> by_cases h2 : j=k <;> simp [e,h1,h2]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => b k)
  simpa using h

theorem standard_initial_weights (n : ℕ) (p : (SimplexCategory.mk n).toTopObj)
    (s : Finset (Fin (n+1))) (support : ∀ j ∉ s, p.val j=0) :
    Weights s (fun i => (p.val i : ℝ)) ∧
      (∑ i ∈ s, (p.val i : ℝ) • e n i) = (fun j => (p.val j : ℝ)) := by
  classical
  have one : (∑ i : Fin (n+1), (p.val i : ℝ))=1 := by
    have h := p.property
    change (∑ i : Fin (n+1), p.val i)=1 at h
    rw [←NNReal.coe_sum,h]; rfl
  have occupy : Weights s (fun i => (p.val i : ℝ)) := by
    constructor
    · exact fun i _ => NNReal.coe_nonneg (p.val i)
    · rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ h => by rw [support i h]; rfl)]
      exact one
  have expr : (∑ i ∈ s, (p.val i : ℝ) • e n i) = fun j => (p.val j : ℝ) := by
    funext j
    change (∑ i ∈ s, (p.val i : ℝ) • e n i) j = _
    rw [Finset.sum_apply]
    by_cases hj : j∈s
    · rw [Finset.sum_eq_single_of_mem j hj (fun i hi hij => by simp [e,hij])]
      simp [e]
    · have z : (∑ i ∈ s, ((p.val i : ℝ) • e n i) j)=0 :=
        Finset.sum_eq_zero (fun i hi => by
          have ne : i≠j := fun h => hj (h ▸ hi)
          simp [e,ne])
      rw [z,support j hj]
      rfl
  exact ⟨occupy,expr⟩

/-- Every actual coordinate simplex point admits a relative genuine
barycentric descendant of arbitrarily small mesh. All selected vertices
are actual simplex points on the specified original face. -/
theorem exists_relative_standard_descendant (n : ℕ) (p : (SimplexCategory.mk n).toTopObj)
    (s : Finset (Fin (n+1))) (support : ∀ j ∉ s, p.val j=0) {ε : ℝ} (hε : 0<ε) :
    ∃ (k : ℕ) (t : Finset (Label (Fin (n+1)) k)) (l : Label (Fin (n+1)) k → ℝ),
      Descendant s k t ∧ Weights t l ∧
      (fun j => (p.val j : ℝ)) = (∑ i ∈ t, l i • point (e n) k i) ∧
      (∀ i ∈ t, ∃ q : (SimplexCategory.mk n).toTopObj,
        (∀ j, (q.val j : ℝ) = point (e n) k i j) ∧ ∀ j ∉ s, q.val j=0) ∧
      ∀ i ∈ t, ∀ j ∈ t, (ell1 n).val (point (e n) k i-point (e n) k j) < ε := by
  classical
  obtain ⟨occupy,expr⟩ := standard_initial_weights n p s support
  have Hpos : 0 < (n : ℝ)+1 := by positivity
  have qlt : (n : ℝ)/(n+1) < 1 := (div_lt_iff₀ Hpos).mpr (by linarith)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hε Hpos) qlt
  obtain ⟨t,l,Dt,Wt,E,_,mesh⟩ := exists_descendant_cover_mesh (ell1 n) (e n) s _ occupy
    (Finset.card_le_univ s |>.trans_eq (Fintype.card_fin (n+1))) Hpos.le
    (fun i _ j _ => e_bound n i j) k
  refine ⟨k,t,l,Dt,Wt,expr.symm.trans E,?_,?_⟩
  · intro i hi
    have nn (j : Fin (n+1)) : 0 ≤ point (e n) k i j :=
      descendant_nonnegative (e n) (evalCoord j)
        (fun b _ => by change 0≤ e n b j; unfold e; split_ifs <;> norm_num) Dt i hi
    have sum : ∑ j, point (e n) k i j = 1 :=
      descendant_constant (e n) (coordSum n) (fun j _ => by
        change (∑ b, e n j b)=1
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
          (fun b _ h => by simp [e,Ne.symm h])]
        simp [e]) Dt i hi
    let q : (SimplexCategory.mk n).toTopObj := ⟨fun j => ⟨point (e n) k i j,nn j⟩,
      NNReal.eq (by erw [NNReal.coe_sum]; exact sum)⟩
    refine ⟨q,fun _ => rfl,?_⟩
    intro j hj
    apply NNReal.eq
    exact descendant_constant (e n) (evalCoord j)
      (fun b hb => by
        have ne : b≠j := fun h => hj (h ▸ hb)
        change e n b j=0
        simp [e,ne]) Dt i hi
  · intro i hi j hj
    exact (mesh i hi j hj).trans_lt ((lt_div_iff₀ Hpos).mp hk)

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
