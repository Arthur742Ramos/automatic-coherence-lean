import NaturalCoherence.Ordinary

/-!
# Examples: weakly contractible input shapes

* `weaklyContractible_of_contraction`: a simplicial set whose identity lies in the component of a
  constant map in `Fun(A, A)` is weakly contractible.
* `edge_of_homotopy`, `edgeOfMap`: a map `B ⊗ Δ[1] ⟶ Z` gives an edge of `Fun(B, Z)` between its
  two ends.
* `weaklyContractible_stdSimplex`: every standard simplex `Δ[n]` is weakly contractible (explicit
  contraction `StdSimplexContraction.homotopy` onto the last vertex), so every uniform boundary
  `∂Δ[k] ⟶ U F Δ[n]` has a contractible Kan complex of strictly natural fillers.
* `weaklyContractible_horn_two_one`: the inner horn `Λ[2, 1]` is weakly contractible (an explicit
  zigzag `HornContraction.H₁`, `HornContraction.H₂` onto the vertex `1`).
* `horn_two_one_strict_vs_ordinary`: two different filling problems over the input `Λ[2, 1]`.
  *Boundary* filling (extending along `∂Δ[n] ⟶ Δ[n]`) has a contractible Kan complex of strictly
  natural solutions for every uniform boundary. *Horn* filling (extending the input itself along
  `Λ[2, 1] ⟶ Δ[2]`) has a strictly natural solution (`strictHornFiller`, the chosen filler) but no
  ordinarily natural one.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory

universe u

namespace NaturalCoherence

/-- **Contraction criterion.** -/
theorem weaklyContractible_of_contraction {A : SSet.{u}} (a : Δ[0] ⟶ A)
    (h : π₀.mk (vtx (𝟙 A)) = π₀.mk (vtx (toPt A ≫ a))) : WeaklyContractible A := by
  intro Z _
  constructor
  · intro c c' hcc
    induction c using π₀.rec with | mk u =>
    induction c' using π₀.rec with | mk u' =>
    have := congrArg (mapπ₀ ((MonoidalClosed.pre a).app Z)) hcc
    simp only [mapπ₀_mk] at this
    rw [← vtx_ev u, ← vtx_ev u', pre_app_vtx, pre_app_vtx, pre_app_vtx, pre_app_vtx,
      ← Category.assoc, ← Category.assoc,
      show a ≫ toPt A = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp, Category.id_comp] at this
    simpa only [vtx_ev] using this
  · intro c
    induction c using π₀.rec with | mk w =>
    refine ⟨π₀.mk (vtx (a ≫ ev w)), ?_⟩
    have h₁ := congrArg (mapπ₀ ((ihom A).map (ev w))) h
    simp only [mapπ₀_mk, ihom_map_vtx, Category.id_comp, vtx_ev] at h₁
    rw [mapπ₀_mk, pre_app_vtx, h₁, Category.assoc]

/-- A homotopy `B ⊗ Δ[1] ⟶ Z` from `f` to `g` is an edge of `Fun(B, Z)` from `f` to `g`. -/
noncomputable def edge_of_homotopy {B Z : SSet.{u}} {f g : B ⟶ Z} (H : B ⊗ Δ[1] ⟶ Z)
    (h₀ : B ◁ stdSimplex.δ 1 ≫ H = fst _ _ ≫ f) (h₁ : B ◁ stdSimplex.δ 0 ≫ H = fst _ _ ≫ g) :
    ((ihom B).obj Z).Edge (vtx f) (vtx g) :=
  Edge.mk (yonedaEquiv (curry H))
    (by
      apply yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← curry_natural_left, h₀,
        vtx, Equiv.symm_apply_apply])
    (by
      apply yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← curry_natural_left, h₁,
        vtx, Equiv.symm_apply_apply])

lemma whiskerLeft_δ_one (B : SSet.{u}) :
    B ◁ stdSimplex.δ (1 : Fin 2) = fst B Δ[0] ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext m z
    apply stdSimplex.objEquiv.injective
    ext j
    change ((Fin.succAbove 1 _ : Fin 2) : ℕ) = ((0 : Fin 2) : ℕ)
    simp [Fin.succAbove, Fin.lt_def]

lemma whiskerLeft_δ_zero (B : SSet.{u}) :
    B ◁ stdSimplex.δ (0 : Fin 2) = fst B Δ[0] ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext m z
    apply stdSimplex.objEquiv.injective
    ext j
    change ((Fin.succAbove 0 _ : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ)
    simp

/-- Any map `H : B ⊗ Δ[1] ⟶ Z` is an edge of `Fun(B, Z)` between its two ends. -/
noncomputable def edgeOfMap {B Z : SSet.{u}} (H : B ⊗ Δ[1] ⟶ Z) :
    ((ihom B).obj Z).Edge (vtx (ι₀ ≫ H)) (vtx (ι₁ ≫ H)) :=
  edge_of_homotopy H (by rw [whiskerLeft_δ_one, Category.assoc])
    (by rw [whiskerLeft_δ_zero, Category.assoc])

/-! ### Standard simplices -/

namespace StdSimplexContraction

variable (n : ℕ)

/-- The contraction of `Δ[n]` onto its last vertex: `(s, t) ↦ (j ↦ s j if t j = 0, else n)`. -/
noncomputable def homotopy : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun (z : (Δ[n] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) => stdSimplex.objMk
    ⟨fun j => if stdSimplex.asOrderHom z.2 j = 0 then stdSimplex.asOrderHom z.1 j else Fin.last n,
      fun j j' hjj' => by
        have ht := (stdSimplex.asOrderHom z.2).monotone hjj'
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact (stdSimplex.asOrderHom z.1).monotone hjj'
        · exact Fin.le_last _
        · exact absurd (le_antisymm (h₂ ▸ ht) (Fin.zero_le _)) h₁
        · exact le_rfl⟩
  naturality m m' θ := by
    ext z
    rfl

/-- The last vertex. -/
noncomputable def last : Δ[0] ⟶ (Δ[n] : SSet.{u}) :=
  yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (Fin.last n))

lemma homotopy_zero :
    (Δ[n] : SSet.{u}) ◁ stdSimplex.δ 1 ≫ homotopy n = fst _ _ ≫ 𝟙 _ := by
  ext m z
  apply stdSimplex.objEquiv.injective
  ext j
  have h0 : stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app m z.2) j = 0 := by
    change (Fin.succAbove 1 _ : Fin 2) = 0
    simp [Fin.succAbove, Fin.lt_def]
    exact Subsingleton.elim _ _
  change ((if stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app m z.2) j = 0 then
    stdSimplex.asOrderHom z.1 j else Fin.last n : Fin (n + 1)) : ℕ) = (stdSimplex.asOrderHom z.1 j : ℕ)
  simp only [h0, ↓reduceIte]

lemma homotopy_one :
    (Δ[n] : SSet.{u}) ◁ stdSimplex.δ 0 ≫ homotopy n = fst _ _ ≫ (toPt _ ≫ last n) := by
  ext m z
  apply stdSimplex.objEquiv.injective
  ext j
  have h1 : stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m z.2) j ≠ 0 := by
    change (Fin.succAbove 0 _ : Fin 2) ≠ 0
    simp
  change ((if stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m z.2) j = 0 then
    stdSimplex.asOrderHom z.1 j else Fin.last n : Fin (n + 1)) : ℕ) = _
  simp only [h1, ↓reduceIte]
  rfl

/-- **`Δ[n]` is weakly contractible.** -/
theorem weaklyContractible : WeaklyContractible (Δ[n] : SSet.{u}) :=
  weaklyContractible_of_contraction (last n)
    (π₀.sound (edge_of_homotopy (homotopy n) (homotopy_zero n) (homotopy_one n)))

end StdSimplexContraction

/-! ### The inner horn `Λ[2, 1]` -/

namespace HornContraction

/-- A simplex of `Λ[2, 1]` from a monotone map missing `0` or `2`. -/
noncomputable def mk {m : SimplexCategoryᵒᵖ} (f : Fin (m.unop.len + 1) →o Fin 3)
    (hf : Set.range f ∪ {1} ≠ Set.univ) : (Λ[2, 1] : SSet.{u}).obj m :=
  ⟨stdSimplex.objMk f, hf⟩

lemma range_union_ne {k : ℕ} (s f : Fin k → Fin 3) (hs : Set.range s ∪ {1} ≠ Set.univ)
    (hf : ∀ j, f j = s j ∨ f j = 1) : Set.range f ∪ {1} ≠ Set.univ := by
  intro h
  apply hs
  rw [Set.eq_univ_iff_forall] at h ⊢
  intro y
  rcases h y with ⟨j, rfl⟩ | hy
  · rcases hf j with e | e
    · exact Or.inl ⟨j, e.symm⟩
    · exact Or.inr e
  · exact Or.inr hy

lemma max_one_cases (a : Fin 3) : max a 1 = a ∨ max a 1 = 1 := max_choice a 1

/-- First homotopy: from the identity to `s ↦ max s 1`. -/
noncomputable def H₁ : (Λ[2, 1] : SSet.{u}) ⊗ Δ[1] ⟶ Λ[2, 1] where
  app m := ↾fun (z : (Λ[2, 1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) => mk
    ⟨fun j => if stdSimplex.asOrderHom z.2 j = 0 then stdSimplex.asOrderHom z.1.1 j
        else max (stdSimplex.asOrderHom z.1.1 j) 1,
      fun j j' hjj' => by
        have ht := (stdSimplex.asOrderHom z.2).monotone hjj'
        have hs := (stdSimplex.asOrderHom z.1.1).monotone hjj'
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact hs
        · exact hs.trans (le_max_left _ _)
        · exact absurd (le_antisymm (h₂ ▸ ht) (Fin.zero_le _)) h₁
        · exact max_le_max hs le_rfl⟩
    (range_union_ne _ _ z.1.2 fun j => by
      change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
      split_ifs
      · exact Or.inl rfl
      · exact max_one_cases _)
  naturality m m' θ := by
    ext z
    rfl

/-- Second homotopy: from the constant map at `1` to `s ↦ max s 1`. -/
noncomputable def H₂ : (Λ[2, 1] : SSet.{u}) ⊗ Δ[1] ⟶ Λ[2, 1] where
  app m := ↾fun (z : (Λ[2, 1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) => mk
    ⟨fun j => if stdSimplex.asOrderHom z.2 j = 0 then 1
        else max (stdSimplex.asOrderHom z.1.1 j) 1,
      fun j j' hjj' => by
        have ht := (stdSimplex.asOrderHom z.2).monotone hjj'
        have hs := (stdSimplex.asOrderHom z.1.1).monotone hjj'
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact le_max_right _ _
        · exact absurd (le_antisymm (h₂ ▸ ht) (Fin.zero_le _)) h₁
        · exact max_le_max hs le_rfl⟩
    (range_union_ne _ _ z.1.2 fun j => by
      change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
      split_ifs
      · exact Or.inr rfl
      · exact max_one_cases _)
  naturality m m' θ := by
    ext z
    rfl

/-- The vertex `1` of `Λ[2, 1]`. -/
noncomputable def vertexOne : Δ[0] ⟶ (Λ[2, 1] : SSet.{u}) :=
  yonedaEquiv.symm ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩

lemma ι₀_H₁ : ι₀ ≫ H₁.{u} = 𝟙 _ := by
  ext m z
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext j
  rfl

lemma ι₁_H₁ : ι₁ ≫ H₁.{u} = ι₁ ≫ H₂ := by
  ext m z
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext j
  rfl

lemma ι₀_H₂ : ι₀ ≫ H₂.{u} = toPt _ ≫ vertexOne := by
  ext m z
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext j
  rfl

/-- **The inner horn `Λ[2, 1]` is weakly contractible.** -/
theorem weaklyContractible : WeaklyContractible (Λ[2, 1] : SSet.{u}) := by
  refine weaklyContractible_of_contraction vertexOne ?_
  have e₁ := π₀.sound (edgeOfMap H₁.{u})
  have e₂ := π₀.sound (edgeOfMap H₂.{u})
  rw [ι₀_H₁, ι₁_H₁] at e₁
  rw [ι₀_H₂] at e₂
  exact e₁.trans e₂.symm

end HornContraction

/-- Every standard simplex is weakly contractible. -/
theorem weaklyContractible_stdSimplex (n : ℕ) : WeaklyContractible (Δ[n] : SSet.{u}) :=
  StdSimplexContraction.weaklyContractible n

/-- The inner horn `Λ[2, 1]` is weakly contractible. -/
theorem weaklyContractible_horn_two_one : WeaklyContractible (Λ[2, 1] : SSet.{u}) :=
  HornContraction.weaklyContractible

/-- **Strict boundary fillers versus ordinary horn fillers over the inner `2`-horn.** Over the
input shape `Λ[2, 1]`:

1. every uniform boundary `b : ∂Δ[n] ⟶ U F Λ[2, 1]`, of every dimension `n`, has a contractible
   Kan complex `fiber b` of strictly natural fillers (extensions along `∂Δ[n] ⟶ Δ[n]`);
2. the horn-filling problem for the input itself, `Λ[2, 1].ι ≫ ω(K, x) = x` with
   `ω(K, x) : Δ[2] ⟶ K`, has no ordinarily natural solution, although it has a strictly natural one
   (`strictHornFiller`, see `strict_not_ordinary_horn_two_one`).

These are different extension problems: (1) extends along boundary inclusions, (2) along the horn
inclusion `Λ[2, 1] ⟶ Δ[2]`. -/
theorem horn_two_one_strict_vs_ordinary :
    (∀ (n : ℕ) (b : UniformBoundary (Λ[2, 1] : SSet.{u}) n), IsContractibleKan (fiber b)) ∧
      ¬ ∃ ω : OrdNatOp (Λ[2, 1] : SSet.{u}) Δ[2], ∀ K x, Λ[2, 1].ι ≫ ω.op K x = x :=
  ⟨fun _ b => fiber_isContractibleKan weaklyContractible_horn_two_one b,
    not_exists_ordinaryFiller_horn_two_one⟩

end NaturalCoherence
