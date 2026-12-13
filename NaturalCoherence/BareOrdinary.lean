import NaturalCoherence.Ordinary

/-!
# Ordinary naturality over bare Kan complexes

`OrdNatOp A S` (`Ordinary.lean`) ranges over *chosen* Kan complexes (with a filler function),
natural for all simplicial maps. Here the same notion is stated over bare Kan complexes, i.e.
simplicial sets with Mathlib's `KanComplex` property and no chosen fillers:

* `BareOrdNatOp A S`: for every `X : SSet` with `[KanComplex X]`, a map `(A ⟶ X) → (S ⟶ X)`,
  natural for every simplicial map `X ⟶ Y` between Kan complexes.
* `BareOrdNatOp.equivOrd`: these are the same as `OrdNatOp A S` (the filler choice is never
  used by an ordinarily natural operation; `ChosenKan.ofKanComplex` chooses one).
* `BareOrdNatOp.equiv`: so bare ordinarily natural operations are exactly the precompositions
  `x ↦ s ≫ x` with `s : S ⟶ A`.
* `BareOrdNatOp.exists_hornFiller_iff_eq_zero`: a horn `Λ[n + 1, i]` has a bare ordinarily
  natural filler iff `n = 0`.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

variable {A S : SSet.{u}}

/-- An operation on bare Kan complexes, natural with respect to all simplicial maps. -/
structure BareOrdNatOp (A S : SSet.{u}) : Type (u + 1) where
  /-- The value at a Kan complex and an input. -/
  op : ∀ (X : SSet.{u}) [KanComplex X], (A ⟶ X) → (S ⟶ X)
  /-- Naturality for every simplicial map between Kan complexes. -/
  nat : ∀ (X Y : SSet.{u}) [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (x : A ⟶ X),
    op Y (x ≫ f) = op X x ≫ f

namespace BareOrdNatOp

lemma ext' {φ ψ : BareOrdNatOp A S}
    (h : ∀ (X : SSet.{u}) [KanComplex X] (x : A ⟶ X), φ.op X x = ψ.op X x) : φ = ψ := by
  cases φ; cases ψ; congr; funext X _ x; exact h X x

/-- Restriction to chosen Kan complexes. -/
def toOrd (ω : BareOrdNatOp A S) : OrdNatOp A S :=
  ⟨fun K x => ω.op K.X x, fun K L f x => ω.nat K.X L.X f x⟩

/-- Extension to bare Kan complexes, by choosing fillers. -/
noncomputable def ofOrd (ω : OrdNatOp A S) : BareOrdNatOp A S :=
  ⟨fun X _ x => ω.op (ChosenKan.ofKanComplex X) x,
    fun X Y _ _ f x => ω.nat (ChosenKan.ofKanComplex X) (ChosenKan.ofKanComplex Y) f x⟩

/-- **Bare and chosen ordinary naturality agree.** -/
noncomputable def equivOrd (A S : SSet.{u}) : BareOrdNatOp A S ≃ OrdNatOp A S where
  toFun := toOrd
  invFun := ofOrd
  left_inv ω := ext' fun _ _ _ => rfl
  right_inv ω := OrdNatOp.ext' fun K x => by
    change ω.op (ChosenKan.ofKanComplex K.X) x = ω.op K x
    have := ω.nat K (ChosenKan.ofKanComplex K.X) (𝟙 K.X) x
    exact (congrArg (ω.op (ChosenKan.ofKanComplex K.X)) (Category.comp_id x).symm).trans
      (this.trans (Category.comp_id _))

/-- Precomposition with a map of shapes. -/
def ofHom (s : S ⟶ A) : BareOrdNatOp A S :=
  ⟨fun _ _ x => s ≫ x, fun _ _ _ _ _ _ => (Category.assoc _ _ _).symm⟩

/-- **Bare ordinarily natural operations factor through the input.** -/
theorem exists_factor (ω : BareOrdNatOp A S) :
    ∃ s : S ⟶ A, ∀ (X : SSet.{u}) [KanComplex X] (x : A ⟶ X), ω.op X x = s ≫ x := by
  obtain ⟨s, hs⟩ := ω.toOrd.exists_factor
  exact ⟨s, fun X _ x => hs (ChosenKan.ofKanComplex X) x⟩

/-- **Bare ordinarily natural operations are exactly maps of shapes `S ⟶ A`.** -/
noncomputable def equiv (A S : SSet.{u}) : BareOrdNatOp A S ≃ (S ⟶ A) :=
  (equivOrd A S).trans (OrdNatOp.equiv A S)

lemma equiv_symm_apply (s : S ⟶ A) (X : SSet.{u}) [KanComplex X] (x : A ⟶ X) :
    ((equiv A S).symm s).op X x = s ≫ x := rfl

/-- **Horn fillers.** A horn `Λ[n + 1, i]` has a filler natural for all maps of bare Kan
complexes iff `n = 0`. -/
theorem exists_hornFiller_iff_eq_zero (n : ℕ) (i : Fin (n + 2)) :
    (∃ ω : BareOrdNatOp (Λ[n + 1, i] : SSet.{u}) Δ[n + 1],
        ∀ (X : SSet.{u}) [KanComplex X] (x : (Λ[n + 1, i] : SSet.{u}) ⟶ X),
          Λ[n + 1, i].ι ≫ ω.op X x = x) ↔ n = 0 := by
  rw [← exists_ordinaryHornFiller_iff_eq_zero n i]
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω.toOrd, fun K x => hω K.X x⟩
  · rintro ⟨ω, hω⟩
    exact ⟨ofOrd ω, fun X _ x => hω (ChosenKan.ofKanComplex X) x⟩

end BareOrdNatOp

end NaturalCoherence
