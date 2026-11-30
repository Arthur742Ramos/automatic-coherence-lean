module

public import Mathlib
public import AutomaticCoherence.FiniteBarycentricChainUniqueness
public import AutomaticCoherence.DescendantCoordinateRealization

@[expose] public section

open scoped BigOperators NNReal
namespace SSet.BarycentricChains
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open SimplexCategory

noncomputable def evaluation (n k : Nat) (T : Finset (Label (Fin (n+1)) k))
    (w : Label (Fin (n+1)) k → NNReal) : Fin (n+1) → ℝ :=
  fun i => ∑ c ∈ T, (w c : ℝ) * point (HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision.e n) k c i

private theorem evaluation_level_zero (n : Nat) (T : Finset (Fin (n+1)))
    (w : Fin (n+1) → NNReal) (i : Fin (n+1)) :
    evaluation n 0 T w i = if i∈T then (w i : ℝ) else 0 := by
  classical
  change (∑ c∈T, (w c : ℝ) * e n c i) = _
  by_cases hi : i∈T
  · rw [if_pos hi,Finset.sum_eq_single_of_mem i hi]
    · simp [e]
    · intro j hj ne
      simp [e,ne]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    have ne : j≠i := fun e => hi (e ▸ hj)
    simp [e,ne]

private theorem evaluation_step (n k : Nat) [DecidableEq (Label (Fin (n+1)) k)] (T : Finset (Label (Fin (n+1)) (k+1)))
    (w : Label (Fin (n+1)) (k+1) → NNReal) :
    evaluation n (k+1) T w = evaluation n k (T.biUnion id) (profile T w) := by
  classical
  obtain ⟨T', hT⟩ : ∃ T' : Finset (Finset (Label (Fin (n+1)) k)), T' = T := ⟨T, rfl⟩
  obtain ⟨w', hw⟩ : ∃ w' : Finset (Label (Fin (n+1)) k) → NNReal, w' = w := ⟨w, rfl⟩
  subst hT hw
  let P := point (HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision.e n) k
  funext i
  unfold evaluation
  change (∑ c ∈ T', (w' c : ℝ) * center (point (e n) k) c i) =
    ∑ c ∈ T'.biUnion id, ((profile T' w' c : NNReal) : ℝ) * P c i
  have et (z : Finset (Label (Fin (n+1)) k)) :
      center (point (e n) k) z i = (z.card : ℝ)⁻¹ * ∑ c∈z, P c i := by
    unfold center
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,P]
  simp_rw [et,←mul_assoc,Finset.mul_sum]
  conv_rhs =>
    simp only [profile,NNReal.coe_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  let Z : Finset (Label (Fin (n+1)) k) := z
  let U : Finset (Label (Fin (n+1)) k) := T'.biUnion id
  calc
    _ = ∑ j ∈ U.filter (fun c => c∈Z), (w' z : ℝ) * (Z.card : ℝ)⁻¹ * P j i := by
      congr 1
      ext j
      simp only [U,Finset.mem_filter,Finset.mem_biUnion,id_eq]
      exact ⟨fun h => ⟨⟨z,hz,h⟩,h⟩,And.right⟩
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j∈Z
      · rw [if_pos h]
        change (w' z : ℝ) * (Z.card : ℝ)⁻¹ * P j i =
          ((if j∈Z then w' z / Z.card else 0 : NNReal) : ℝ) * P j i
        simp [h,div_eq_mul_inv]
      · rw [if_neg h]
        change 0 = ((if j∈Z then w' z / Z.card else 0 : NNReal) : ℝ) * P j i
        simp [h]

private theorem next_faceChain {n k : Nat} [DecidableEq (Label (Fin (n+1)) k)] {T : Finset (Label (Fin (n+1)) (k+1))}
    (has : ∃ A, Descendant Finset.univ (k+1) A ∧ T⊆A) :
    (∃ A, Descendant Finset.univ k A ∧ T.biUnion id⊆A) ∧ Nested T ∧
      ∀ a∈T, (a : Finset (Label (Fin (n+1)) k)).Nonempty := by
  obtain ⟨A,⟨B,hB,hA⟩,sub⟩ := has
  exact ⟨⟨B,hB,fun v hv => by
      obtain ⟨U,hU,hvU⟩ := Finset.mem_biUnion.mp hv
      exact (hA.2.1 U (sub hU)).2 hvU⟩,
    fun U hU V hV => hA.2.2 U (sub hU) V (sub hV),
    fun U hU => (hA.2.1 U (sub hU)).1⟩

/-- Any two positive, actually supported geometric barycentric expansions
at one fixed depth have literally equal labelled supports and point masses. -/
theorem recover_descendant_weights (n k : Nat)
    (C D : Finset (Label (Fin (n+1)) k)) (w v : Label (Fin (n+1)) k → NNReal)
    (dc : ∃ A, Descendant Finset.univ k A ∧ C⊆A)
    (dd : ∃ A, Descendant Finset.univ k A ∧ D⊆A)
    (pw : ∀ a∈C, 0 < w a) (pv : ∀ a∈D, 0 < v a)
    (eq : evaluation n k C w=evaluation n k D v) :
    C=D ∧ ∀ a∈C, w a=v a := by
  classical
  induction k with
  | zero =>
    have h (i : Fin (n+1)) : (if i∈C then (w i : ℝ) else 0)=if i∈D then (v i : ℝ) else 0 := by
      have e := congrFun eq i
      erw [evaluation_level_zero,evaluation_level_zero] at e
      convert e using 2 <;> exact Iff.rfl
    have same : C=D := by
      ext i
      specialize h i
      by_cases c : i∈C <;> by_cases d : i∈D
      · exact iff_true_intro c |>.trans (iff_true_intro d).symm
      · erw [if_pos c,if_neg d] at h
        exact False.elim ((ne_of_gt (by exact_mod_cast pw i c : 0<(w i : ℝ))) h)
      · erw [if_neg c,if_pos d] at h
        exact False.elim ((ne_of_gt (by exact_mod_cast pv i d : 0<(v i : ℝ))) h.symm)
      · exact (iff_false_intro c).trans (iff_false_intro d).symm
    refine ⟨same,fun i hi => NNReal.eq ?_⟩
    have hh := h i
    erw [if_pos hi,if_pos (same ▸ hi)] at hh
    exact hh
  | succ k ih =>
    obtain ⟨pc,nc,ec⟩ := next_faceChain dc
    obtain ⟨pd,nd,ed⟩ := next_faceChain dd
    have positive {C' : Finset (Label (Fin (n+1)) (k+1))} {w'}
        (hp : ∀ A∈C',0 < w' A) {i : Label (Fin (n+1)) k} (hi : i∈C'.biUnion id) :
        0 < profile C' w' i := by
      obtain ⟨A,hA,hi⟩ := Finset.mem_biUnion.mp hi
      exact (profile_pos_iff hp i).mpr ⟨A,hA,hi⟩
    rw [evaluation_step,evaluation_step] at eq
    obtain ⟨eu,ew⟩ := ih _ _ _ _ pc pd (fun _ => positive pw) (fun _ => positive pv) eq
    have full : profile C w=profile D v := by
      funext i
      by_cases h : i∈C.biUnion id
      · exact ew i h
      · have hn : i∉D.biUnion id := eu ▸ h
        have nn {T : Finset (Label (Fin (n+1)) (k+1))} {f}
            (hp : ∀ A∈T, 0 < f A) (hi : i∉T.biUnion id) :
            profile T f i=0 := by
          apply le_antisymm (le_of_not_gt ?_) (zero_le)
          intro pos
          obtain ⟨A,hA,e⟩ := (profile_pos_iff hp i).mp pos
          exact hi (Finset.mem_biUnion.mpr ⟨A,hA,e⟩)
        rw [nn pw h,nn pv hn]
    have same := recover_chain nc nd ec ed pw pv full
    subst D
    exact ⟨rfl,recover_weights nc ec full⟩

end SSet.BarycentricChains
