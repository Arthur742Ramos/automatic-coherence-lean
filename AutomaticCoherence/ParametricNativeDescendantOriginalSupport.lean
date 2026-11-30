module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantSuccessor

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators
namespace SSet.NativeParametricDescendantPairs
universe u
variable {n : Nat}
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable def originalSupport : (k : Nat) → L n k → Finset (Fin (n+1))
  | 0,i => {i}
  | k+1,F => F.biUnion (originalSupport k)

theorem originalSupport_parent_union {k : Nat} {F G : Finset (L n k)} (h : F⊆G) :
    originalSupport (k+1) F⊆originalSupport (k+1) G := by
  intro x hx
  change x∈F.biUnion _ at hx
  change x∈G.biUnion _
  obtain ⟨v,hv,e⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨v,h hv,e⟩

theorem originalSupport_in {S : Finset (Fin (n+1))} {k : Nat} {A : Finset (L n k)}
    (h : supported S k A) {v : L n k} (hv : v∈A) :
    (originalSupport k v).Nonempty ∧ originalSupport k v⊆S := by
  induction k with
  | zero =>
    obtain ⟨W,hw,sub⟩ := h
    change W=S at hw
    exact ⟨Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr (hw ▸ sub hv)⟩
  | succ k ih =>
    obtain ⟨W,⟨B,bprev,chain⟩,sub⟩ := h
    have vp := chain.2.1 v (sub hv)
    change (v.biUnion (originalSupport k)).Nonempty ∧ v.biUnion (originalSupport k)⊆S
    have branch (j : L n k) (hj : j∈childFace v) := ih
      (show supported S k B from ⟨B,bprev,Finset.Subset.rfl⟩) (vp.2 hj)
    constructor
    · obtain ⟨j,hj⟩ := vp.1
      obtain ⟨i,hi⟩ := (branch j hj).1
      exact ⟨i,Finset.mem_biUnion.mpr ⟨j,hj,hi⟩⟩
    · intro i hi
      obtain ⟨j,hj,ij⟩ := Finset.mem_biUnion.mp hi
      exact (branch j hj).2 ij

theorem originalSupport_geometric {S : Finset (Fin (n+1))} {k : Nat} {A : Finset (L n k)}
    (h : supported S k A) {v : L n k} (hv : v∈A) (i : Fin (n+1)) :
    i ∈ originalSupport k v ↔ 0 < point (e n) k v i := by
  induction k with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : Fin (n+1), w = v := ⟨v, rfl⟩
    subst hw
    change i∈({w} : Finset (Fin (n+1))) ↔ 0< e n w i
    by_cases he : i=w <;> simp [e,he,eq_comm]
  | succ k ih =>
    obtain ⟨W,⟨B,bprev,chain⟩,sub⟩ := h
    have vp := chain.2.1 v (sub hv)
    change i∈v.biUnion (originalSupport k) ↔ 0 < center (point (e n) k) v i
    have nn (j : L n k) (hj : j∈childFace v) : 0 ≤ point (e n) k j i := by
      have hp := exists_standard_vertex n k bprev j (vp.2 hj)
      exact hp.choose_spec i ▸ (show 0≤(hp.choose.val i : ℝ) from (hp.choose.val i).property)
    have factor : 0 < ((v.card : ℝ)⁻¹) := inv_pos.mpr (by exact_mod_cast vp.1.card_pos)
    rw [show center (point (e n) k) v i =
      (v.card : ℝ)⁻¹ * ∑ j ∈ v, point (e n) k j i by
      obtain ⟨w, hw⟩ : ∃ w : Finset (L n k), w = v := ⟨v, rfl⟩
      subst hw
      simp [center,Finset.sum_apply]]
    rw [mul_pos_iff_of_pos_left factor]
    constructor
    · intro mem
      obtain ⟨j,hj,jpos⟩ := Finset.mem_biUnion.mp mem
      have hpos := (ih ⟨B,bprev,Finset.Subset.rfl⟩ (vp.2 hj)).mp jpos
      exact Finset.sum_pos' nn ⟨j,hj,hpos⟩
    · intro pos
      by_contra bad
      have zero : ∑ j ∈ v, point (e n) k j i=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        apply le_antisymm _ (nn j hj)
        apply le_of_not_gt
        intro pos'
        exact bad (Finset.mem_biUnion.mpr
          ⟨j,hj,(ih ⟨B,bprev,Finset.Subset.rfl⟩ (vp.2 hj)).mpr pos'⟩)
      linarith

end SSet.NativeParametricDescendantPairs
