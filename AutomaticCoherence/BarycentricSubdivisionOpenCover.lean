module

public import AutomaticCoherence.BarycentricSubdivisionStandard
public import AutomaticCoherence.RealizationCharacteristicFibers
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped BigOperators NNReal
open SimplexCategory
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

section Gauge
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

private theorem weighted_near (N : Gauge V) (P : ι → V) (z : V)
    {C : Finset ι} {w : ι → ℝ} (hw : Weights C w) {D : ℝ}
    (h : ∀ i ∈ C, N.val (P i-z) ≤ D) :
    N.val ((∑ i ∈ C, w i • P i) - z) ≤ D := by
  have E : (∑ i ∈ C, w i • (P i-z)) = (∑ i ∈ C, w i • P i)-z := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_smul,hw.2,one_smul]
  have sumbound (g : ι → V) (S : Finset ι) : N.val (∑ i ∈ S, g i) ≤ ∑ i ∈ S, N.val (g i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using N.zero.le
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (N.add_le _ _).trans (add_le_add_right ih _)
  rw [←E]
  apply (sumbound _ _).trans
  have term (i : ι) (hi : i ∈ C) : N.val (w i • (P i-z)) ≤ w i * D := by
    rw [N.scale,abs_of_nonneg (hw.1 i hi)]
    exact mul_le_mul_of_nonneg_left (h i hi) (hw.1 i hi)
  exact (Finset.sum_le_sum term).trans_eq (by rw [←Finset.sum_mul,hw.2,one_mul])

private theorem weighted_pair_bound (N : Gauge V) (P : ι → V)
    {C : Finset ι} {w w' : ι → ℝ} (hw : Weights C w) (hw' : Weights C w') {D : ℝ}
    (h : ∀ i ∈ C, ∀ j ∈ C, N.val (P i-P j) ≤ D) :
    N.val ((∑ i ∈ C, w i • P i) - (∑ j ∈ C, w' j • P j)) ≤ D := by
  apply weighted_near N P _ hw
  intro i hi
  rw [←neg_sub,←neg_one_smul ℝ,N.scale]
  simp only [abs_neg,abs_one,one_mul]
  exact weighted_near N P _ hw' (fun j hj => h j hj i hi)

end Gauge

def standardCell (n k : ℕ) (t : Finset (Label (Fin (n+1)) k)) : Set (SimplexCategory.mk n).toTopObj :=
  {p | ∃ l, Weights t l ∧ (fun j => (p.val j : ℝ)) = ∑ i ∈ t, l i • point (e n) k i}

theorem standardCell_dist_bound {n k : ℕ} {s : Finset (Fin (n+1))}
    {t : Finset (Label (Fin (n+1)) k)} (D : Descendant s k t)
    {p q : (SimplexCategory.mk n).toTopObj} (hp : p ∈ standardCell n k t)
    (hq : q ∈ standardCell n k t) :
    dist p q ≤ ((n : ℝ)/(n+1))^k*((n : ℝ)+1) := by
  obtain ⟨l,W,E⟩ := hp
  obtain ⟨l',W',E'⟩ := hq
  have Hpos : 0 ≤ (n : ℝ)+1 := by positivity
  have hcard := (Finset.card_le_univ s).trans_eq (Fintype.card_fin (n+1))
  have m := (D.mesh (ell1 n) (e n) hcard Hpos (fun i _ j _ => e_bound n i j)).2
  have h := weighted_pair_bound (ell1 n) (point (e n) k) W W' m
  rw [←E,←E'] at h
  change dist p.val q.val ≤ _
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  change |(p.val j : ℝ)-(q.val j : ℝ)| ≤ _
  exact (Finset.single_le_sum
    (fun i _ => abs_nonneg ((p.val i : ℝ)-(q.val i : ℝ))) (Finset.mem_univ j)).trans h

/-- Every original face is covered at every fixed depth by its own
literal descendant cells, including points on its smaller faces. -/
theorem standardFace_cover_at_depth (n k : ℕ) (p : (SimplexCategory.mk n).toTopObj)
    (s : Finset (Fin (n+1))) (support : ∀ j ∉ s, p.val j=0) :
    ∃ t : Finset (Label (Fin (n+1)) k), Descendant s k t ∧ p ∈ standardCell n k t := by
  obtain ⟨w,E⟩ := standard_initial_weights n p s support
  have Hpos : 0 ≤ (n : ℝ)+1 := by positivity
  have hcard := (Finset.card_le_univ s).trans_eq (Fintype.card_fin (n+1))
  obtain ⟨t,l,D,W,e,_,_⟩ := exists_descendant_cover_mesh (ell1 n) (BarycentricSubdivision.e n)
    s _ w hcard Hpos (fun i _ j _ => e_bound n i j) k
  exact ⟨t,D,l,W,E.symm.trans e⟩

/-- Some uniform depth makes every full closed barycentric cell subordinate
to a prescribed target open cover. The same depth works on every original face. -/
theorem exists_uniform_subdivision_open_cover {Z : Type*} [TopologicalSpace Z]
    (n : ℕ) (F : C((SimplexCategory.mk n).toTopObj,Z)) {J : Type*} (U : J → Set Z)
    (openU : ∀ i, IsOpen (U i)) (cover : ∀ z, ∃ i, F z ∈ U i) :
    ∃ k : ℕ, ∀ (s : Finset (Fin (n+1))) (t : Finset (Label (Fin (n+1)) k)),
      Descendant s k t → ∃ i, ∀ z ∈ standardCell n k t, F z ∈ U i := by
  letI : CompactSpace (SimplexCategory.mk n).toTopObj := toTopObj_compact _
  obtain ⟨δ,hδ,sub⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (Set.univ : Set (SimplexCategory.mk n).toTopObj))
    (fun i => (openU i).preimage F.continuous)
    (by
      intro x _
      obtain ⟨i,hi⟩ := cover x
      exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  have hn : 0 < (n : ℝ)+1 := by positivity
  have frac : (n : ℝ)/(n+1) < 1 := (div_lt_iff₀ hn).mpr (by linarith)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hn) frac
  refine ⟨k,fun s t H => ?_⟩
  by_cases h : (standardCell n k t).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨i,hi⟩ := sub p (Set.mem_univ _)
    refine ⟨i,fun q hq => hi ?_⟩
    apply Metric.mem_ball.mpr
    exact (standardCell_dist_bound H hq hp).trans_lt ((lt_div_iff₀ hn).mp hk)
  · obtain ⟨i,_⟩ := cover (toTopMap (const (SimplexCategory.mk 0) (SimplexCategory.mk n) 0) default)
    exact ⟨i,fun q hq => False.elim (h ⟨q,hq⟩)⟩

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
