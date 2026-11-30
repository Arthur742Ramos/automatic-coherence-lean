module

public import Mathlib

@[expose] public section

open CategoryTheory
namespace SimplexCategoryGenRel

/-- If the omitted vertex of the earlier face is lifted through the later
face, the two omissions may be performed in the other order. -/
private theorem swap_face_at_lift {n : Nat} (i : Fin (n+3)) (j : Fin (n+2)) :
    ∃ q : Fin (n+2), δ j ≫ δ i = δ q ≫ δ (i.succAbove j) := by
  by_cases h : j.castSucc < i
  · obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact ⟨p, δ_comp_δ (by simpa using h)⟩
  · have hle : i ≤ j.castSucc := le_of_not_gt h
    obtain ⟨p, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (hle.trans_lt (Fin.castSucc_lt_last j)))
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    exact ⟨p, (δ_comp_δ (by simpa using hle)).symm⟩

private theorem omitted_face {n : Nat} {x : SimplexCategoryGenRel} (f : x ⟶ mk (n+1))
    (hf : P_δ f) (b : Fin (n+2))
    (miss : ∀ t, (toSimplexCategory.map f).toOrderHom t ≠ b) :
    ∃ f' : x ⟶ mk n, P_δ f' ∧ f = f' ≫ δ b := by
  induction n generalizing x with
  | zero =>
    cases hf with
    | of _ h => cases h with
      | δ i =>
        have bi : b = i := by
          by_contra ne
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ne
          exact miss j (by simp [SimplexCategory.δ]; exact hj)
        subst b
        exact ⟨𝟙 _, P_δ.id_mem _, (Category.id_comp _).symm⟩
    | id => exact False.elim (miss b (by simp; rfl))
    | comp_of f g hf hg =>
      cases hg with
      | δ i =>
        obtain ⟨rfl, rfl⟩ | hf' := eq_or_len_le_of_P_δ hf
        · have bi : b = i := by
            by_contra ne
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ne
            exact miss j (by simp [SimplexCategory.δ]; exact hj)
          subst b
          exact ⟨𝟙 _, P_δ.id_mem _, rfl⟩
        · simp at hf'
  | succ n ih =>
    cases hf with
    | of _ h => cases h with
      | δ i =>
        have bi : b = i := by
          by_contra ne
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ne
          exact miss j (by simp [SimplexCategory.δ]; exact hj)
        subst b
        exact ⟨𝟙 _, P_δ.id_mem _, (Category.id_comp _).symm⟩
    | id => exact False.elim (miss b (by simp; rfl))
    | comp_of f g hf hg =>
      cases hg with
      | δ i =>
        by_cases bi : b = i
        · subst b
          exact ⟨f, hf, rfl⟩
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq bi
          have m' : ∀ t, (toSimplexCategory.map f).toOrderHom t ≠ j := by
            intro t ht
            apply miss t
            rw [Functor.map_comp, toSimplexCategory_map_δ]
            change i.succAbove ((toSimplexCategory.map f).toOrderHom t) = b
            rwa [ht]
          obtain ⟨f', hf', hff'⟩ := ih f hf j m'
          obtain ⟨q, swap⟩ := swap_face_at_lift i j
          exact ⟨f' ≫ δ q, P_δ.comp_mem _ _ hf' (P_δ.δ _),
            by rw [hff', Category.assoc, swap, hj, Category.assoc]⟩

/-- Pure face words are distinguished by their ordinary monotone maps. -/
theorem face_words_faithful {x : SimplexCategoryGenRel} (n : Nat)
    (f g : x ⟶ mk n) (hf : P_δ f) (hg : P_δ g)
    (eq : toSimplexCategory.map f = toSimplexCategory.map g) : f = g := by
  induction n generalizing x with
  | zero =>
    obtain ⟨rfl,rfl⟩ | lt := eq_or_len_le_of_P_δ hf
    · obtain ⟨_, rfl⟩ | lt := eq_or_len_le_of_P_δ hg
      · rfl
      · simp at lt
    · simp at lt
  | succ n ih =>
    obtain ⟨rfl,rfl⟩ | lt := eq_or_len_le_of_P_δ hf
    · obtain ⟨_, rfl⟩ | lt := eq_or_len_le_of_P_δ hg
      · rfl
      · simp at lt
    · have hns : ¬Function.Surjective (toSimplexCategory.map f).toOrderHom := by
        intro surj
        have : Epi (toSimplexCategory.map f) := SimplexCategory.epi_iff_surjective.mpr surj
        have le := SimplexCategory.len_le_of_epi (toSimplexCategory.map f)
        change n + 1 ≤ x.len at le
        change x.len < n + 1 at lt
        omega
      obtain ⟨b, hmiss⟩ := not_forall.mp hns
      have miss := not_exists.mp hmiss
      obtain ⟨f', hf', ff⟩ := omitted_face f hf b miss
      obtain ⟨g', hg', gg⟩ := omitted_face g hg b (eq ▸ miss)
      rw [ff,gg]
      have mapped : toSimplexCategory.map f' = toSimplexCategory.map g' := by
        rw [ff, gg, Functor.map_comp, Functor.map_comp] at eq
        have : Mono (toSimplexCategory.map (δ b)) := by
          erw [toSimplexCategory_map_δ]
          exact SimplexCategory.mono_iff_injective.mpr Fin.succAbove_right_injective
        exact (cancel_mono (toSimplexCategory.map (δ b))).mp eq
      rw [ih f' g' hf' hg' mapped]

end SimplexCategoryGenRel
