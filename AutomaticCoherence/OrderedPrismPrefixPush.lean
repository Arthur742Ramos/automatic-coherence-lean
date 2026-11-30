module

public import Mathlib
public import AutomaticCoherence.OrderedPrismEndpoints

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory NativeOrdinaryPrism unitInterval
universe u

private theorem cut_exists {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) (k : ℕ) :
    ∃ r : ℕ, ∀ i : Fin (n+1), r ≤ i.val → k≤(f i).val :=
  ⟨n+1,fun i h => False.elim (Nat.not_le_of_lt i.isLt h)⟩

noncomputable def cutIndex {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (cut_exists f k)

theorem cutIndex_le {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) (k : ℕ) : cutIndex f k ≤ n+1 := by
  classical
  unfold cutIndex
  exact Nat.find_min' _ (fun i h => False.elim (Nat.not_le_of_lt i.isLt h))

theorem lt_cutIndex_iff {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) (k : ℕ)
    (i : Fin (n+1)) :
    i.val < cutIndex f k ↔ (f i).val < k := by
  classical
  unfold cutIndex
  constructor
  · intro h
    by_contra! hn
    have c : ∀ j : Fin (n+1), i.val ≤ j.val → k≤(f j).val :=
      fun j hj => hn.trans (f.monotone (show i ≤ j from hj))
    exact (Nat.find_min (cut_exists f k) h) c
  · intro h
    by_contra! nh
    exact (not_le_of_gt h) (Nat.find_spec (cut_exists f k) i nh)

theorem cutIndex_mono {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) : Monotone (cutIndex f) := by
  classical
  intro a b h
  unfold cutIndex
  exact Nat.find_min' (cut_exists f a) (fun i hi => h.trans (Nat.find_spec (cut_exists f b) i hi))

private theorem sum_fin_filter_lt {N : ℕ} (r : ℕ) (h : r ≤ N)
    (g : ℕ→ℝ) :
    (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => j.val < r), g j.val) =
      ∑ j ∈ Finset.range r, g j := by
  classical
  rw [Finset.sum_filter,Fin.sum_univ_eq_sum_range (f := fun i : ℕ => if i < r then g i else 0)]
  trans (∑ j ∈ Finset.range r, if j < r then g j else 0)
  · symm
    exact Finset.sum_subset (Finset.range_mono h) (fun j hj hnot => by simp [Finset.mem_range.mpr.mt hnot])
  · exact Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))

theorem prefixMass_map {n m : ℕ} (f : Fin (n+1) →o Fin (m+1))
    (x : (mk n).toTopObj) (k : ℕ) (hk : k ≤ m+1) :
    prefixMass (toTopMap (Hom.mk f : mk n ⟶ mk m) x) k =
      prefixMass x (cutIndex f k) := by
  classical
  let y := toTopMap (Hom.mk f : mk n ⟶ mk m) x
  have yz (j : Fin (m+1)) : weight y j.val=∑ i ∈ Finset.univ.filter (fun i => f i=j), weight x i.val := by
    simp only [weight,Fin.is_lt,dif_pos,Fin.eta]
    change (↑(∑ i ∈ Finset.univ.filter (fun i => f i=j), x.val i) : ℝ) = _
    exact NNReal.coe_sum _ _
  change prefixMass y k=prefixMass x (cutIndex f k)
  rw [prefixMass,prefixMass,←sum_fin_filter_lt k hk, ←sum_fin_filter_lt (cutIndex f k) (cutIndex_le f k)]
  simp_rw [yz]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,lt_cutIndex_iff]


private theorem split_sum_prefix {n : ℕ} (z : I × (mk n).toTopObj) (r : ℕ) (h : r ≤ n+1) :
    ((∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter (fun i => i.val < r), lower z.1 z.2 i)
      = low 0 (prefixMass z.2 r) (1-(z.1:ℝ))) ∧
    ((∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter (fun i => i.val < r), upper z.1 z.2 i)
      = high 0 (prefixMass z.2 r) (1-(z.1:ℝ))) := by
  constructor
  · unfold lower
    rw [sum_fin_filter_lt _ h (fun i => low (prefixMass z.2 i) (prefixMass z.2 (i+1)) (1-(z.1:ℝ)))]
    simpa [prefix_first] using low_block (prefixMass z.2) 0 r (1-(z.1:ℝ))
  · unfold upper
    rw [sum_fin_filter_lt _ h (fun i => high (prefixMass z.2 i) (prefixMass z.2 (i+1)) (1-(z.1:ℝ)))]
    simpa [prefix_first] using high_block (prefixMass z.2) 0 r (1-(z.1:ℝ))

theorem ordinalMass_fibrewise {n m : ℕ} (f : Fin (n+1) →o Fin (m+1))
    (z : I × (mk n).toTopObj) (j : Fin (m+1)) (t : Fin 2) :
    (∑ i ∈ Finset.univ.filter (fun i => f i=j), mass z (i,t)) =
      mass (z.1,toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) (j,t) := by
  classical
  let a := cutIndex f j.val
  let b := cutIndex f (j.val+1)
  let B : Finset (Fin (n+1)) := Finset.univ.filter (fun i => i.val < b)
  let A : Finset (Fin (n+1)) := Finset.univ.filter (fun i => i.val < a)
  let C : Finset (Fin (n+1)) := Finset.univ.filter (fun i => f i=j)
  have dis : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1 := (lt_cutIndex_iff f _ _).mp (Finset.mem_filter.mp hi).2
    rw [(Finset.mem_filter.mp hj).2] at h1
    exact (lt_irrefl _ h1)
  have uni : A∪C=B := by
    ext i
    simp only [A,B,C,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [lt_cutIndex_iff, lt_cutIndex_iff]
    exact ⟨fun h => h.elim (fun e => by omega) (fun e => by rw [e]; omega),
      fun e => (lt_or_eq_of_le (Nat.le_of_lt_succ e)).imp id (fun h => Fin.ext h)⟩
  have ha := split_sum_prefix z a (cutIndex_le f _)
  have hb := split_sum_prefix z b (cutIndex_le f _)
  have pA := prefixMass_map f z.2 j.val (Nat.le_of_lt j.isLt)
  have pB := prefixMass_map f z.2 (j.val+1) j.isLt
  by_cases h : t=0
  · apply NNReal.eq
    simp only [mass,h,if_pos,NNReal.coe_sum,NNReal.coe_mk]
    change (∑ i∈C, lower z.1 z.2 i)=lower z.1 (toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) j
    have e := Finset.sum_union (f := fun i => lower z.1 z.2 i) dis
    rw [uni,ha.1,hb.1] at e
    change (∑ i∈C, lower z.1 z.2 i)=low (prefixMass (toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) j.val) (prefixMass (toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) (j.val+1)) (1-(z.1:ℝ))
    rw [pA,pB]
    change (∑ i∈C, lower z.1 z.2 i)=low (prefixMass z.2 a) (prefixMass z.2 b) (1-(z.1:ℝ))
    linarith [low_add_adjacent 0 (prefixMass z.2 a) (prefixMass z.2 b) (1-(z.1:ℝ))]
  · apply NNReal.eq
    simp only [mass,h,if_false,NNReal.coe_sum,NNReal.coe_mk]
    change (∑ i∈C, upper z.1 z.2 i)=upper z.1 (toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) j
    have e := Finset.sum_union (f := fun i => upper z.1 z.2 i) dis
    rw [uni,ha.2,hb.2] at e
    change (∑ i∈C, upper z.1 z.2 i)=high (prefixMass (toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) j.val) (prefixMass (toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) (j.val+1)) (1-(z.1:ℝ))
    rw [pA,pB]
    change (∑ i∈C, upper z.1 z.2 i)=high (prefixMass z.2 a) (prefixMass z.2 b) (1-(z.1:ℝ))
    linarith [high_add_adjacent 0 (prefixMass z.2 a) (prefixMass z.2 b) (1-(z.1:ℝ))]

end SSet.OrderedPrismMass
