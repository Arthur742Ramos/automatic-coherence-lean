import AutomaticCoherence.NativeBigroupoid
import NaturalCoherence.FixedPentagonNaturality

/-!
# Faithful whiskering in the native bigroupoid

Part of Appendix A asks to compare two back tracks after left whiskering, which needs left
whiskering to be faithful on `3`-cell classes. This file proves that, and the right-handed
version, for every Kan complex with its native recipes.

* **Bicategories.** `Bicategory.whiskerLeft_injective_of_iso`: in any bicategory, if
  `g ≫ f ≅ 𝟙 b` then `f ◁ -` is injective on `2`-morphisms with fixed source and target.
  `Bicategory.whiskerRight_injective_of_iso`: if `h ≫ h' ≅ 𝟙 b` then `- ▷ h` is injective.
  No other structure is used (no adjointness, no triangle law).
* **Native classes.** `VerticalClasses.whiskerLeft_injective`,
  `VerticalClasses.whiskerRight_injective`: in `K.nativeBicategory` (2-cells are `Path3`
  classes of native `Path2`s), whiskering by any path is injective. The inverse used is the
  native `invPath`, with the native inverse cells `leftInversePath2` and `rightInversePath2`.
* **Native `Path3` form.** `nonempty_path3_whiskerLeft_iff`:
  `Nonempty (Path3 (r ◁ α) (r ◁ β)) ↔ Nonempty (Path3 α β)`, and `nonempty_path3_whiskerRight_iff`.
  The forward directions are the faithfulness statements; the backward directions are the
  well-definedness of the native whiskering recipes on `Path3` classes.
* **Comparison of tracks.** `nonempty_path3_of_whiskerLeft_trans`: two `2`-cells `α β : p ⇒ q`
  are joined by a `3`-cell as soon as `(r ◁ α) · γ` and `(r ◁ β) · γ` are, for some `2`-cell
  `γ` out of `r · q`. This is the cancellation used to compare two tracks that agree after a
  common left whiskering and a common continuation.

What is not here: the manuscript's two specific back tracks and the split-duration / defect
cocycle material of Appendix A. The manuscript is not in the repository, so their exact
statements are unknown; see `STATUS.md`, section 22.
-/

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B]

/-- In any bicategory, left whiskering by `f` is injective as soon as `f` has a left inverse up
to an invertible `2`-cell (`g ≫ f ≅ 𝟙 b`). -/
theorem whiskerLeft_injective_of_iso {a b c : B} (f : a ⟶ b) (g : b ⟶ a) (e₀ : g ≫ f ≅ 𝟙 b)
    {p q : b ⟶ c} : Function.Injective (fun θ : p ⟶ q => f ◁ θ) := by
  intro θ θ' h
  simp only at h
  have h1 : (g ≫ f) ◁ θ = (g ≫ f) ◁ θ' := by
    rw [comp_whiskerLeft, comp_whiskerLeft, h]
  have e : ∀ θ : p ⟶ q,
      𝟙 b ◁ θ = (whiskerRightIso e₀ p).inv ≫ (g ≫ f) ◁ θ ≫ (whiskerRightIso e₀ q).hom := by
    intro θ
    rw [whiskerRightIso_hom, whisker_exchange, whiskerRightIso_inv, ← Category.assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have h2 : 𝟙 b ◁ θ = 𝟙 b ◁ θ' := by rw [e θ, e θ', h1]
  rw [id_whiskerLeft, id_whiskerLeft] at h2
  simpa using h2

/-- In any bicategory, right whiskering by `h` is injective as soon as `h` has a right inverse
up to an invertible `2`-cell (`h ≫ h' ≅ 𝟙 b`). -/
theorem whiskerRight_injective_of_iso {a b c : B} (h : b ⟶ c) (h' : c ⟶ b) (e₀ : h ≫ h' ≅ 𝟙 b)
    {p q : a ⟶ b} : Function.Injective (fun θ : p ⟶ q => θ ▷ h) := by
  intro θ θ' hθ
  simp only at hθ
  have h1 : θ ▷ (h ≫ h') = θ' ▷ (h ≫ h') := by
    rw [whiskerRight_comp, whiskerRight_comp, hθ]
  have e : ∀ θ : p ⟶ q,
      θ ▷ 𝟙 b = (whiskerLeftIso p e₀).inv ≫ θ ▷ (h ≫ h') ≫ (whiskerLeftIso q e₀).hom := by
    intro θ
    rw [whiskerLeftIso_hom, ← whisker_exchange, whiskerLeftIso_inv, ← Category.assoc,
      ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have h2 : θ ▷ 𝟙 b = θ' ▷ 𝟙 b := by rw [e θ, e θ', h1]
  rw [whiskerRight_id, whiskerRight_id] at h2
  simpa using h2

end CategoryTheory.Bicategory

namespace HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses

/-- Native left whiskering is injective on `Path3` classes. -/
theorem whiskerLeft_injective (K : KanComplex) {a b c : K.Obj} (r : K.PathSpace a b)
    {p q : K.PathSpace b c} : Function.Injective (fun θ : Hom K p q => whiskerLeft K r θ) := by
  let _ : Bicategory (NativeBigroupoidObj K) := K.nativeBicategory
  exact Bicategory.whiskerLeft_injective_of_iso (B := NativeBigroupoidObj K)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) r (K.invPath r) (localIso K (K.leftInversePath2 r))
    (p := p) (q := q)

/-- Native right whiskering is injective on `Path3` classes. -/
theorem whiskerRight_injective (K : KanComplex) {a b c : K.Obj} (r : K.PathSpace b c)
    {p q : K.PathSpace a b} : Function.Injective (fun θ : Hom K p q => whiskerRight K θ r) := by
  let _ : Bicategory (NativeBigroupoidObj K) := K.nativeBicategory
  exact Bicategory.whiskerRight_injective_of_iso (B := NativeBigroupoidObj K)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) r (K.invPath r) (localIso K (K.rightInversePath2 r))
    (p := p) (q := q)

end HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

variable (K : KanComplex)

/-- Faithful left whiskering, in `Path3` form: `r ◁ α` and `r ◁ β` are joined by a `3`-cell
iff `α` and `β` are. -/
theorem nonempty_path3_whiskerLeft_iff {a b c : K.Obj} (r : K.PathSpace a b)
    {p q : K.PathSpace b c} (α β : K.Path2 p q) :
    Nonempty (K.Path3 (K.whiskerLeftPath2 r α) (K.whiskerLeftPath2 r β)) ↔
      Nonempty (K.Path3 α β) := by
  rw [← VerticalClasses.equal_iff_path3, ← VerticalClasses.equal_iff_path3]
  constructor
  · intro h
    exact VerticalClasses.whiskerLeft_injective K r (p := p) (q := q) h
  · intro h
    change VerticalClasses.whiskerLeft K r (VerticalClasses.ofPath2 K α) =
      VerticalClasses.whiskerLeft K r (VerticalClasses.ofPath2 K β)
    rw [h]

/-- Faithful right whiskering, in `Path3` form. -/
theorem nonempty_path3_whiskerRight_iff {a b c : K.Obj} (r : K.PathSpace b c)
    {p q : K.PathSpace a b} (α β : K.Path2 p q) :
    Nonempty (K.Path3 (K.whiskerRightPath2 α r) (K.whiskerRightPath2 β r)) ↔
      Nonempty (K.Path3 α β) := by
  rw [← VerticalClasses.equal_iff_path3, ← VerticalClasses.equal_iff_path3]
  constructor
  · intro h
    exact VerticalClasses.whiskerRight_injective K r (p := p) (q := q) h
  · intro h
    change VerticalClasses.whiskerRight K (VerticalClasses.ofPath2 K α) r =
      VerticalClasses.whiskerRight K (VerticalClasses.ofPath2 K β) r
    rw [h]

/-- Comparison of two tracks through a common left whiskering and a common continuation: if
`(r ◁ α) · γ` and `(r ◁ β) · γ` are joined by a `3`-cell, so are `α` and `β`. -/
theorem nonempty_path3_of_whiskerLeft_trans {a b c : K.Obj} (r : K.PathSpace a b)
    {p q : K.PathSpace b c} {s : K.PathSpace a c} (α β : K.Path2 p q)
    (γ : K.Path2 (K.compPath r q) s)
    (h : Nonempty (K.Path3 (K.transPath2 (K.whiskerLeftPath2 r α) γ)
      (K.transPath2 (K.whiskerLeftPath2 r β) γ))) :
    Nonempty (K.Path3 α β) := by
  rw [← nonempty_path3_whiskerLeft_iff K r, ← VerticalClasses.equal_iff_path3]
  rw [← VerticalClasses.equal_iff_path3] at h
  have h' : VerticalClasses.compose K (VerticalClasses.ofPath2 K (K.whiskerLeftPath2 r α))
        (VerticalClasses.ofPath2 K γ) =
      VerticalClasses.compose K (VerticalClasses.ofPath2 K (K.whiskerLeftPath2 r β))
        (VerticalClasses.ofPath2 K γ) := h
  calc VerticalClasses.ofPath2 K (K.whiskerLeftPath2 r α)
      _ = VerticalClasses.compose K (VerticalClasses.compose K
            (VerticalClasses.ofPath2 K (K.whiskerLeftPath2 r α)) (VerticalClasses.ofPath2 K γ))
            (VerticalClasses.inverse K (VerticalClasses.ofPath2 K γ)) :=
        VerticalClasses.resolveRight K _ _ _ rfl
      _ = VerticalClasses.ofPath2 K (K.whiskerLeftPath2 r β) := by
        rw [h']; exact (VerticalClasses.resolveRight K _ _ _ rfl).symm

end NaturalCoherence
