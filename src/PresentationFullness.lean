import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono

open CategoryTheory
namespace SimplexCategoryGenRel
open scoped Simplicial

private theorem fullByDimension (N : Nat) :
    ∀ (m n : Nat), m+n=N → ∀ h : SimplexCategory.mk m ⟶ SimplexCategory.mk n,
      ∃ f : mk m ⟶ mk n, toSimplexCategory.map f = h := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m n dim h
    by_cases hinj : Function.Injective h.toOrderHom
    · by_cases hsurj : Function.Surjective h.toOrderHom
      · haveI : Mono h := SimplexCategory.mono_iff_injective.mpr hinj
        haveI : Epi h := SimplexCategory.epi_iff_surjective.mpr hsurj
        have he : m=n := le_antisymm (SimplexCategory.le_of_mono h) (SimplexCategory.le_of_epi h)
        subst n
        exact ⟨𝟙 _, (toSimplexCategory.map_id (mk m)).trans (SimplexCategory.eq_id_of_mono h).symm⟩
      · cases n with
        | zero =>
          exfalso
          apply hsurj
          intro b
          refine ⟨0, ?_⟩
          change (h.toOrderHom 0 : Fin 1) = (b : Fin 1)
          exact @Subsingleton.elim (Fin 1) inferInstance _ _
        | succ n =>
          obtain ⟨i, h', e⟩ := SimplexCategory.eq_comp_δ_of_not_surjective h hsurj
          obtain ⟨f, e'⟩ := ih (m+n) (by omega) m n rfl h'
          exact ⟨f ≫ δ i, by rw [Functor.map_comp, e', toSimplexCategory_map_δ, ←e]⟩
    · cases m with
      | zero =>
        exfalso
        apply hinj
        intro a b _
        exact @Subsingleton.elim (Fin 1) inferInstance _ _
      | succ m =>
        obtain ⟨i, h', e⟩ := SimplexCategory.eq_σ_comp_of_not_injective h hinj
        obtain ⟨f, e'⟩ := ih (m+n) (by omega) m n rfl h'
        exact ⟨σ i ≫ f, by rw [Functor.map_comp, e', toSimplexCategory_map_σ, ←e]⟩

/-- Every ordinary monotone map is represented by a word of face and
degeneracy generators. -/
theorem ordinary_map_surjective (x y : SimplexCategoryGenRel)
    (h : toSimplexCategory.obj x ⟶ toSimplexCategory.obj y) :
    ∃ f : x ⟶ y, toSimplexCategory.map f = h :=
  fullByDimension (x.len+y.len) x.len y.len rfl h

end SimplexCategoryGenRel
