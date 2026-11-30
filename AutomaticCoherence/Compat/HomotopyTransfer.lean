module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Simplicial homotopy equivalences and isomorphisms

Elementary facts about Mathlib's `SSet.Homotopy` used to transport the main theorem
from the `ℝ≥0`-coordinate model to Mathlib's realization–singular adjunction:
homotopies can be whiskered by maps on both sides, and the property of being a
simplicial homotopy equivalence (with homotopies in both directions) is stable under
postcomposition with an isomorphism.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

variable {X Y Z W : SSet.{u}}

/-- Whiskering a homotopy `f ⟹ g` by `a` on the left and `b` on the right. -/
def Homotopy.whisker {f g : Y ⟶ Z} (H : Homotopy f g) (a : X ⟶ Y) (b : Z ⟶ W) :
    Homotopy (a ≫ f ≫ b) (a ≫ g ≫ b) :=
  ((H.precomp (RelativeMorphism.botEquiv.symm a) (φψ := Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _)).postcomp
    (RelativeMorphism.botEquiv.symm b) (φψ := Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) :)

/-- `f` is a simplicial homotopy equivalence: it has a two-sided homotopy inverse, with
homotopies (through `Δ[1]`) from the composites to the identities. -/
def IsHomotopyEquivalence (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y))

theorem IsHomotopyEquivalence.comp_iso {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) (e : Y ≅ Z) :
    IsHomotopyEquivalence (f ≫ e.hom) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  refine ⟨e.inv ≫ g, ⟨?_⟩, ⟨?_⟩⟩
  · have : (f ≫ e.hom) ≫ e.inv ≫ g = f ≫ g := by simp
    rw [this]; exact H₁
  · have H := H₂.whisker e.inv e.hom
    have e₁ : e.inv ≫ (g ≫ f) ≫ e.hom = (e.inv ≫ g) ≫ f ≫ e.hom := by simp
    have e₂ : e.inv ≫ 𝟙 Y ≫ e.hom = 𝟙 Z := by simp
    rw [e₁, e₂] at H
    exact H

end SSet
