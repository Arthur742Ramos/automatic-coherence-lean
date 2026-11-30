module

public import Mathlib
public import AutomaticCoherence.BarycentricSubdivisionOpenCover

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped BigOperators NNReal
open SimplexCategory
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

private def evalCoord' {n : Nat} (i : Fin (n+1)) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
  ⟨⟨fun x => x i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def coordSum' (n : Nat) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, v j
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]

theorem exists_standard_vertex (n k : Nat) {s : Finset (Fin (n+1))}
    {t : Finset (Label (Fin (n+1)) k)} (D : Descendant s k t) (i : Label (Fin (n+1)) k)
    (hi : i ∈ t) : ∃ q : (mk n).toTopObj, ∀ j, (q.val j : ℝ) = point (e n) k i j := by
  classical
  have nn (j : Fin (n+1)) : 0 ≤ point (e n) k i j :=
    descendant_nonnegative (e n) (evalCoord' j)
      (fun b _ => by change 0≤ e n b j; unfold e; split_ifs <;> norm_num) D i hi
  have sum : ∑ j, point (e n) k i j = 1 :=
    descendant_constant (e n) (coordSum' n) (fun j _ => by
      change (∑ b, e n j b)=1
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        (fun b _ h => by simp [e,Ne.symm h])]
      simp [e]) D i hi
  let q : (mk n).toTopObj := ⟨fun j => ⟨point (e n) k i j,nn j⟩,
    NNReal.eq (by rw [NNReal.coe_sum]; exact sum)⟩
  exact ⟨q,fun _ => rfl⟩

/-- The vertices occurring in the actual ambient domain subdivision. -/
def ActiveVertex (n k : Nat) :=
  {i : Label (Fin (n+1)) k //
    ∃ t : Finset (Label (Fin (n+1)) k), Descendant Finset.univ k t ∧ i ∈ t}

private theorem ActiveVertex.exists_coord {n k : Nat} (v : ActiveVertex n k) :
    ∃ q : (mk n).toTopObj, ∀ j, (q.val j : ℝ) = point (e n) k v.val j := by
  obtain ⟨t,D,h⟩ := v.property
  exact exists_standard_vertex n k D v.val h

noncomputable def ActiveVertex.coord {n k : Nat} (v : ActiveVertex n k) : (mk n).toTopObj :=
  Classical.choose v.exists_coord

theorem ActiveVertex.coord_eq {n k : Nat} (v : ActiveVertex n k) (j : Fin (n+1)) :
    (v.coord.val j : ℝ) = point (e n) k v.val j :=
  Classical.choose_spec v.exists_coord j

theorem ActiveVertex.coord_mem {n k : Nat} (v : ActiveVertex n k)
    {t : Finset (Label (Fin (n+1)) k)} (hm : v.val ∈ t) :
    v.coord ∈ standardCell n k t := by
  classical
  let w : Label (Fin (n+1)) k → ℝ := fun u => if u=v.val then 1 else 0
  refine ⟨w,⟨fun i _ => by dsimp [w]; split_ifs <;> norm_num,?_⟩,?_⟩
  · rw [Finset.sum_eq_single_of_mem v.val hm (fun u _ h => by simp [w,h])]
    simp [w]
  · rw [Finset.sum_eq_single_of_mem v.val hm (fun u _ h => by simp [w,h])]
    simpa [w] using funext v.coord_eq

theorem ActiveVertex.of_face {n k : Nat} {s : Finset (Fin (n+1))}
    {t : Finset (Label (Fin (n+1)) (k+1))} (d : Descendant s (k+1) t)
    {v : Label (Fin (n+1)) (k+1)} (hv : v ∈ t) :
    ∃ T : Finset (Label (Fin (n+1)) (k+1)), Descendant Finset.univ (k+1) T ∧ v ∈ T :=
  ⟨t,d.mono (Finset.subset_univ _),hv⟩

/-- Choose a single target cover label for each actual source vertex,
uniformly on the entire closed star of that vertex, not only one
label independently on each maximal cell. This works on every original
face without renaming any active vertex. -/
theorem exists_uniform_vertex_star_cover {Z : Type*} [TopologicalSpace Z]
    (n : Nat) (F : C((mk n).toTopObj,Z)) {J : Type*} (U : J → Set Z)
    (openU : ∀ i, IsOpen (U i)) (cover : ∀ z, ∃ i, F z ∈ U i) :
    ∃ (k : Nat) (tag : ActiveVertex n (k+1) → J),
      ∀ (s : Finset (Fin (n+1))) (t : Finset (Label (Fin (n+1)) (k+1))),
      Descendant s (k+1) t → ∀ (v : ActiveVertex n (k+1)), v.val ∈ t →
        ∀ z ∈ standardCell n (k+1) t, F z ∈ U (tag v) := by
  classical
  letI : CompactSpace (mk n).toTopObj := toTopObj_compact _
  obtain ⟨δ,hδ,sub⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (Set.univ : Set (mk n).toTopObj))
    (fun i => (openU i).preimage F.continuous)
    (by
      intro x _
      obtain ⟨i,hi⟩ := cover x
      exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  have hn : 0 < (n : ℝ)+1 := by positivity
  have q0 : 0 ≤ (n : ℝ)/(n+1) := by positivity
  have q1 : (n : ℝ)/(n+1)<1 := (div_lt_iff₀ hn).mpr (by linarith)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hn) q1
  let get (v : ActiveVertex n (k+1)) := sub v.coord (Set.mem_univ _)
  refine ⟨k,fun v => Classical.choose (get v),fun s t D v hv z hz => ?_⟩
  apply Classical.choose_spec (get v)
  apply Metric.mem_ball.mpr
  have dev := standardCell_dist_bound D hz (v.coord_mem hv)
  have decrease : ((n : ℝ)/(n+1))^(k+1) ≤ ((n : ℝ)/(n+1))^k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg q0 _) q1.le
  exact dev.trans_lt ((mul_le_mul_of_nonneg_right decrease hn.le).trans_lt
    ((lt_div_iff₀ hn).mp hk))

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
