module

public import AutomaticCoherence.BarycentricSubdivisionMesh
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- A barycentric child consists of a nonempty chain of nonempty faces
of its parent. -/
def FaceChain (s : Finset ι) (C : Finset (Finset ι)) : Prop :=
  C.Nonempty ∧ (∀ f ∈ C, f.Nonempty ∧ f ⊆ s) ∧
  ∀ f ∈ C, ∀ g ∈ C, f ⊆ g ∨ g ⊆ f

/-- Explicit finite convex weights; no arbitrary choice of simplex label
is baked into the statement. -/
def Weights {α : Type*} (W : Finset α) (w : α → ℝ) : Prop :=
  (∀ i ∈ W, 0 ≤ w i) ∧ ∑ i ∈ W, w i = 1

/-- Every point of the parent simplex is in a barycentric child. The
construction successively subtracts the minimum weight present and
decreases the number of points in its active support. -/
theorem cover_by_face_chain (P : ι → V) (s : Finset ι) (w : ι → ℝ) (hw : Weights s w) :
    ∃ (C : Finset (Finset ι)) (l : Finset ι → ℝ), FaceChain s C ∧ Weights C l ∧
      (∑ i ∈ s, w i • P i) = ∑ f ∈ C, l f • center P f := by
  classical
  induction s using Finset.strongInduction generalizing w with
  | H s IH =>
    have hs : s.Nonempty := by
      by_contra h
      have e := Finset.not_nonempty_iff_eq_empty.mp h
      have z := hw.2
      simp [e] at z
    let M := s.image w
    have hM : M.Nonempty := hs.image w
    let μ := M.min' hM
    obtain ⟨imin,himin,emin⟩ := Finset.mem_image.mp (M.min'_mem hM)
    have μle (i : ι) (hi : i ∈ s) : μ ≤ w i := M.min'_le _ (Finset.mem_image_of_mem w hi)
    change w imin=μ at emin
    have μge : 0 ≤ μ := emin ▸ hw.1 imin himin
    let a : ℝ := (s.card : ℝ)*μ
    let b : ℝ := 1-a
    have hsum : (∑ i ∈ s, (w i-μ)) = b := by
      rw [Finset.sum_sub_distrib,hw.2,Finset.sum_const,nsmul_eq_mul]
    have hneg (i : ι) (hi : i ∈ s) : 0 ≤ w i-μ := sub_nonneg.mpr (μle i hi)
    have hb : 0 ≤ b := hsum ▸ Finset.sum_nonneg hneg
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) μge
    have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    have hcenter : a • center P s = ∑ i ∈ s, μ • P i := by
      rw [center,smul_smul,←Finset.smul_sum]
      dsimp [a]
      rw [mul_comm (s.card : ℝ) μ,mul_assoc,mul_inv_cancel₀ hc,mul_one]
    by_cases bz : b=0
    · have hz : ∑ i ∈ s, (w i-μ) = 0 := hsum.trans bz
      have he : ∀ i ∈ s, w i=μ := by
        intro i hi
        exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hneg).mp hz i hi)
      let C : Finset (Finset ι) := {s}
      refine ⟨C,fun _ => 1,?_,?_,?_⟩
      · refine ⟨⟨s,by simp [C]⟩,?_,?_⟩
        · intro f hf
          have e : f=s := by simpa [C] using hf
          subst f
          exact ⟨hs,Finset.Subset.rfl⟩
        · intro f hf g hg
          have e : f=s := by simpa [C] using hf
          have q : g=s := by simpa [C] using hg
          exact Or.inl (e ▸ q ▸ Finset.Subset.rfl)
      · simp [Weights,C]
      · simp only [C,Finset.sum_singleton,one_smul]
        have ea : a=1 := by dsimp [b] at bz; linarith
        calc
          _ = ∑ i ∈ s, μ • P i := Finset.sum_congr rfl (fun i hi => by rw [he i hi])
          _ = center P s := by rw [←hcenter,ea,one_smul]
    · have bp : 0 < b := lt_of_le_of_ne hb (Ne.symm bz)
      let r := s.filter (fun i => μ < w i)
      let w' (i : ι) := (w i-μ)/b
      have hr : r ⊆ s := Finset.filter_subset _ _
      have hmm : imin ∉ r := by
        intro hi
        exact (lt_irrefl μ) (emin ▸ (Finset.mem_filter.mp hi).2)
      have lt : r ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hr,fun E => hmm (E ▸ himin)⟩
      have outside (i : ι) (hi : i ∈ s) (hout : i ∉ r) : w i=μ := by
        have nh : ¬ μ < w i := by
          intro h
          exact hout (Finset.mem_filter.mpr ⟨hi,h⟩)
        exact (le_of_not_gt nh).antisymm (μle i hi)
      have extend : (∑ i ∈ r, (w i-μ)) = b := by
        rw [Finset.sum_subset hr (fun i hi hout => by rw [outside i hi hout,sub_self])]
        exact hsum
      have wr₁ : ∑ i ∈ r, w' i = 1 := by
        change (∑ i ∈ r, (w i-μ)/b) = 1
        simp_rw [div_eq_mul_inv]
        rw [←Finset.sum_mul,extend,mul_inv_cancel₀ bz]
      have wr₀ : ∀ i ∈ r, 0 ≤ w' i := fun i hi => div_nonneg (hneg i (hr hi)) hb
      obtain ⟨C,l,hC,hl,vec⟩ := IH r lt w' ⟨wr₀,wr₁⟩
      have sn : s ∉ C := by
        intro hin
        have e := Finset.Subset.antisymm hr (hC.2.1 s hin).2
        exact hmm (e ▸ himin)
      let C' := insert s C
      let l' (f : Finset ι) := if f=s then a else b*l f
      have leq (f : Finset ι) (hf : f ∈ C) : l' f = b*l f := by
        have he : f≠s := fun e => sn (e ▸ hf)
        simp [l',he]
      refine ⟨C',l',?_,?_,?_⟩
      · refine ⟨⟨s,Finset.mem_insert_self _ _⟩,?_,?_⟩
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl|hf
          · exact ⟨hs,Finset.Subset.rfl⟩
          · exact ⟨(hC.2.1 _ hf).1,(hC.2.1 _ hf).2.trans hr⟩
        · intro f hf g hg
          rcases Finset.mem_insert.mp hf with rfl|hf
          · rcases Finset.mem_insert.mp hg with rfl|hg
            · exact Or.inl Finset.Subset.rfl
            · exact Or.inr ((hC.2.1 _ hg).2.trans hr)
          · rcases Finset.mem_insert.mp hg with hg'|hg'
            · exact Or.inl (hg'.symm ▸ (hC.2.1 _ hf).2.trans hr)
            · exact hC.2.2 _ hf _ hg' 
      · constructor
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl|hf
          · simpa [l'] using ha
          · rw [leq _ hf]
            exact mul_nonneg hb (hl.1 _ hf)
        · rw [Finset.sum_insert sn,show l' s=a by simp [l']]
          have e : (∑ f ∈ C, l' f) = b := by
            rw [Finset.sum_congr rfl leq,←Finset.mul_sum,hl.2,mul_one]
          rw [e]
          dsimp [b]
          ring
      · rw [Finset.sum_insert sn,show l' s=a by simp [l'],hcenter]
        have rr : (∑ f ∈ C, l' f • center P f) = b • ∑ i ∈ r, w' i • P i := by
          simp_rw [vec,Finset.smul_sum,smul_smul]
          exact Finset.sum_congr rfl (fun f hf => by rw [leq f hf])
        rw [rr,Finset.smul_sum]
        have hp : (∑ i ∈ r, b • (w' i • P i)) = ∑ i ∈ s, (w i-μ) • P i := by
          rw [Finset.sum_subset hr (fun i hi hout => by
            simp [w',outside i hi hout])]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul]
          congr 1
          dsimp [w']
          field_simp
        rw [hp,←Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by rw [←add_smul]; ring_nf)

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
