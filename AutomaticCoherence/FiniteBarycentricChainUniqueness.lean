module

public import Mathlib
public import AutomaticCoherence.BarycentricSubdivisionOpenCover

@[expose] public section

open scoped BigOperators NNReal
namespace SSet.BarycentricChains
variable {V : Type*} [DecidableEq V]

noncomputable def profile (C : Finset (Finset V)) (w : Finset V → NNReal) (x : V) : NNReal :=
  ∑ F∈C, if x∈F then w F / F.card else 0

abbrev Nested (C : Finset (Finset V)) := ∀ F∈C, ∀ G∈C, F⊆G ∨ G⊆F

theorem profile_pos_iff {C : Finset (Finset V)} {w : Finset V → NNReal}
    (pos : ∀ F∈C, 0<w F) (x : V) :
    0<profile C w x ↔ ∃ F∈C, x∈F := by
  constructor
  · intro h
    by_contra! H
    have e : profile C w x=0 := by unfold profile; exact Finset.sum_eq_zero (by simp_all)
    simp [e] at h
  · rintro ⟨F,hF,hx⟩
    unfold profile
    apply Finset.sum_pos' (fun _ _ => zero_le) ⟨F,hF,?_⟩
    rw [if_pos hx]
    exact div_pos (pos F hF) (by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩)

theorem profile_le_of_mem_imp {C : Finset (Finset V)} {w : Finset V → NNReal} {x y : V}
    (inc : ∀ F∈C, x∈F → y∈F) : profile C w x≤profile C w y := by
  unfold profile
  apply Finset.sum_le_sum
  intro F hF
  by_cases hx : x∈F
  · simp [hx,inc F hF hx]
  · simp [hx]

theorem profile_lt_of_separated {C : Finset (Finset V)} {w : Finset V → NNReal} {x y : V}
    (inc : ∀ F∈C, x∈F → y∈F)
    (witness : ∃ F∈C, x∉F ∧ y∈F ∧ 0<w F) :
    profile C w x<profile C w y := by
  unfold profile
  apply Finset.sum_lt_sum
  · intro F hF
    by_cases hx : x∈F
    · simp [hx,inc F hF hx]
    · simp [hx]
  · obtain ⟨F,hF,hx,hy,h⟩ := witness
    refine ⟨F,hF,?_⟩
    rw [if_neg hx,if_pos hy]
    exact div_pos h (by exact_mod_cast Finset.card_pos.mpr ⟨y,hy⟩)

/-- A nonempty member of a finite strict inclusion chain has an
element not in any of its proper predecessor sets. -/
theorem fresh_in_chain {C : Finset (Finset V)} (nested : Nested C)
    {A : Finset V} (_hA : A∈C) (ne : A.Nonempty) :
    ∃ x∈A, ∀ F∈C, F ⊂ A → x∉F := by
  classical
  let pred := C.filter (· ⊂ A)
  by_cases hp : pred.Nonempty
  · obtain ⟨F,hF,largest⟩ := Finset.exists_max_image pred Finset.card hp
    obtain ⟨hm,proper⟩ := Finset.mem_filter.mp hF
    obtain ⟨x,hx,hxf⟩ := Finset.exists_of_ssubset proper
    refine ⟨x,hx,fun G hG hg H => hxf ?_⟩
    have le := largest G (Finset.mem_filter.mpr ⟨hG,hg⟩)
    rcases nested G hG F hm with sub|sub
    · exact sub H
    · exact (Finset.eq_of_subset_of_card_le sub le).symm ▸ H
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun F hF h _ => hp ⟨F,Finset.mem_filter.mpr ⟨hF,h⟩⟩⟩

theorem threshold_of_fresh {C : Finset (Finset V)} (nested : Nested C) {w : Finset V → NNReal}
    {A : Finset V} (hA : A∈C) (weight : 0<w A) {x : V} (hx : x∈A)
    (fresh : ∀ F∈C, F ⊂ A → x∉F) :
    ∀ y, y∈A ↔ profile C w x≤profile C w y := by
  intro y
  constructor
  · intro hy
    apply profile_le_of_mem_imp
    intro F hF hxf
    rcases nested A hA F hF with le | le
    · exact le hy
    · by_cases e : F=A
      · exact e ▸ hy
      · exact False.elim (fresh F hF (Finset.ssubset_iff_subset_ne.mpr ⟨le,e⟩) hxf)
  · by_contra! H
    obtain ⟨e,hy⟩ := H
    have lt : profile C w y<profile C w x := by
      apply profile_lt_of_separated
      · intro F hF hyf
        rcases nested A hA F hF with sub|sub
        · exact sub hx
        · exact False.elim (hy (sub hyf))
      · exact ⟨A,hA,hy,hx,weight⟩
    exact (not_lt_of_ge e) lt

theorem mem_chain_iff_profile_threshold {C : Finset (Finset V)} (nested : Nested C)
    (nonempty : ∀ A∈C, (A : Finset V).Nonempty)
    {w : Finset V → NNReal} (pos : ∀ A∈C, 0<w A) (A : Finset V) :
    A∈C ↔ ∃ x, 0<profile C w x ∧ ∀ y, y∈A ↔ profile C w x≤profile C w y := by
  constructor
  · intro hA
    obtain ⟨x,hx,fr⟩ := fresh_in_chain nested hA (nonempty A hA)
    exact ⟨x,(profile_pos_iff pos x).mpr ⟨A,hA,hx⟩,
       threshold_of_fresh nested hA (pos A hA) hx fr⟩
  · rintro ⟨x,hx,cut⟩
    obtain ⟨F,hF,hxF⟩ := (profile_pos_iff pos x).mp hx
    let cx := C.filter (fun A => x∈A)
    have ne : cx.Nonempty := ⟨F,Finset.mem_filter.mpr ⟨hF,hxF⟩⟩
    obtain ⟨M,hM,hmin⟩ := Finset.exists_min_image cx Finset.card ne
    obtain ⟨mem,hxM⟩ := Finset.mem_filter.mp hM
    have fresh (J : Finset V) (hJ : J∈C) (proper : J ⊂ M) : x∉J := by
      intro H
      exact (not_le_of_gt (Finset.card_lt_card proper)) (hmin J (Finset.mem_filter.mpr ⟨hJ,H⟩))
    have eql : A=M := Finset.ext (fun y => (cut y).trans (threshold_of_fresh nested mem (pos M mem) hxM fresh y).symm)
    exact eql.symm ▸ mem

/-- The actual positive chain labels of a barycentric profile are
uniquely determined by the profile, not just up to a permutation. -/
theorem recover_chain {C D : Finset (Finset V)} {w v : Finset V → NNReal}
    (c : Nested C) (d : Nested D)
    (nc : ∀ A∈C, (A : Finset V).Nonempty) (nd : ∀ A∈D, (A : Finset V).Nonempty)
    (pw : ∀ A∈C, 0<w A) (pv : ∀ A∈D, 0<v A)
    (e : profile C w=profile D v) : C=D := by
  ext A
  rw [mem_chain_iff_profile_threshold c nc pw,mem_chain_iff_profile_threshold d nd pv,e]

/-- With the positive chain recovered, its weights are unique by
descending induction on the cardinals of its nested faces. -/
theorem recover_weights {C : Finset (Finset V)} {w v : Finset V → NNReal}
    (c : Nested C) (nc : ∀ A∈C, (A : Finset V).Nonempty)
    (e : profile C w=profile C v) : ∀ A∈C, w A=v A := by
  classical
  intro A hA
  suffices h : ∀ (k : Nat) (F : Finset V), F∈C → C.card+ (C.biUnion id).card - F.card=k → w F=v F by
    apply h _ A hA rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro F hF hf
    obtain ⟨x,hx,fr⟩ := fresh_in_chain c hF (nc F hF)
    have dif := congrFun e x
    unfold profile at dif
    have other : (∑ G ∈ C.erase F, if x∈G then w G/G.card else 0) =
        ∑ G ∈ C.erase F, if x∈G then v G/G.card else 0 := by
      apply Finset.sum_congr rfl
      intro G hG
      obtain ⟨neG,mem⟩ := Finset.mem_erase.mp hG
      by_cases ex : x∈G
      · have FG : F ⊂ G := by
          rcases c F hF G mem with sub|sub
          · exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm neG⟩
          · exact False.elim (fr G mem (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neG⟩) ex)
        have bound : G.card ≤ (C.biUnion id).card :=
          Finset.card_le_card (fun t ht => Finset.mem_biUnion.mpr ⟨G,mem,ht⟩)
        have less := Finset.card_lt_card FG
        have rank : C.card+(C.biUnion id).card-G.card<k := by omega
        rw [if_pos ex,if_pos ex,ih _ rank _ mem rfl]
      · rw [if_neg ex,if_neg ex]
    rw [←Finset.sum_erase_add C _ hF,←Finset.sum_erase_add C (fun G => if x∈G then v G/G.card else 0) hF,
      other,if_pos hx,if_pos hx] at dif
    have h := add_left_cancel dif
    exact (div_left_inj' (by exact_mod_cast (Finset.card_pos.mpr (nc F hF)).ne')).mp h

end SSet.BarycentricChains
