import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms

open CategoryTheory
namespace SimplexCategoryGenRel

private theorem standardσ_injective_on_admissible (a n : Nat) {L M : List Nat}
    (hL : n + L.length = a) (hM : n + M.length = a)
    (admL : IsAdmissible n L) (admM : IsAdmissible n M)
    (eq : toSimplexCategory.map (standardσ L hL) = toSimplexCategory.map (standardσ M hM)) :
    L = M := by
  have same (j : Nat) (hj : j < a+1) : simplicialEvalσ L j = simplicialEvalσ M j := by
    rw [←simplicialEvalσ_of_isAdmissible L a n admL hL j hj,
      ←simplicialEvalσ_of_isAdmissible M a n admM hM j hj, eq]
  apply admL.sorted.eq_of_mem_iff admM.sorted
  intro j
  rw [mem_isAdmissible_iff L admL, mem_isAdmissible_iff M admM, hL, hM]
  by_cases hj : j < a
  · rw [same j (by omega), same (j+1) (by omega)]
  · simp [hj]

/-- Pure degeneracy words are distinguished by their ordinary monotone maps:
the normal word records exactly the equal adjacent positions. -/
theorem degeneracy_words_faithful {x : SimplexCategoryGenRel} (n : Nat)
    (f g : x ⟶ mk n) (hf : P_σ f) (hg : P_σ g)
    (eq : toSimplexCategory.map f = toSimplexCategory.map g) : f = g := by
  obtain ⟨L, a, b, hy, hx, hL, admL, fL⟩ := exists_normal_form_P_σ f hf
  obtain ⟨M, c, d, hy', hx', hM, admM, gM⟩ := exists_normal_form_P_σ g hg
  have ha : a = n := congrArg len hy
  have hc : c = n := congrArg len hy'
  subst a
  subst c
  have hL' : n + L.length = x.len := by rw [hL, hx, mk_len]
  have hM' : n + M.length = x.len := by rw [hM, hx', mk_len]
  change f = standardσ L hL' at fL
  change g = standardσ M hM' at gM
  rw [fL, gM] at eq ⊢
  obtain rfl := standardσ_injective_on_admissible x.len n hL' hM' admL admM eq
  rfl

end SimplexCategoryGenRel
