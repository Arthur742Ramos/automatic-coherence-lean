module

public import Mathlib
public import AutomaticCoherence.Compat.NNSimplexBridge
public import AutomaticCoherence.Compat.HomotopyTransfer
public import AutomaticCoherence.RealizationUnitOrdinaryHomotopyEquivalence

/-!
# The main theorem, stated with Mathlib's definitions

`SSet.realizationUnit_ordinary_homotopy_equivalence` proves that the unit of the
`ℝ≥0`-coordinate realization–singular adjunction `nnSSetTopAdj` is a homotopy equivalence,
with homotopies given through the repository's ordered prism path object. Here we

1. convert those homotopies into Mathlib's `SSet.Homotopy` (maps `X ⊗ Δ[1] ⟶ Y`), and
2. transport the result along the comparison isomorphisms of
   `AutomaticCoherence.Compat.NNSimplexBridge` to Mathlib's unit `sSetTopAdj.unit.app X`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace SSet.OrdinaryKanMappingPath

/-- The product `X ⊗ Δ[1]` maps to the repository's cylinder `X × Time` by reading an
`n`-simplex of `Δ[1]` as a monotone map `Fin (n + 1) → Fin 2`. -/
def tensorToCylinder (X : SSet.{u}) : X ⊗ Δ[1] ⟶ cylinder X where
  app _ := ↾fun v => (v.1, ULift.up (stdSimplex.objEquiv v.2).toOrderHom)
  naturality _ _ _ := rfl

theorem ι₀_tensorToCylinder (X : SSet.{u}) : ι₀ ≫ tensorToCylinder X = atTime X 0 := rfl

theorem ι₁_tensorToCylinder (X : SSet.{u}) : ι₁ ≫ tensorToCylinder X = atTime X 1 := rfl

/-- A homotopy through the ordered prism path object gives a Mathlib simplicial homotopy. -/
theorem OrdinaryHomotopic.nonempty_homotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : OrdinaryHomotopic f g) : Nonempty (SSet.Homotopy f g) := by
  obtain ⟨H, h0, h1⟩ := h
  exact ⟨{ h := tensorToCylinder X ≫ pathUncurry H
           h₀ := by
             change ι₀ ≫ tensorToCylinder X ≫ pathUncurry H = f
             rw [← Category.assoc, ι₀_tensorToCylinder, atTime_uncurry, h0]
           h₁ := by
             change ι₁ ≫ tensorToCylinder X ≫ pathUncurry H = g
             rw [← Category.assoc, ι₁_tensorToCylinder, atTime_uncurry, h1]
           rel := by
             ext n ⟨⟨_, h⟩, _⟩
             exact h.elim }⟩

theorem ordinaryHomotopyEquivalence.isHomotopyEquivalence {X Y : SSet.{u}} {p : X ⟶ Y}
    (h : ordinaryHomotopyEquivalence p) : SSet.IsHomotopyEquivalence p := by
  obtain ⟨g, h₁, h₂⟩ := h
  exact ⟨g, h₁.nonempty_homotopy, h₂.nonempty_homotopy⟩

end SSet.OrdinaryKanMappingPath

namespace AutomaticCoherence.MainTheorem

/-- **Main theorem.** For every Kan complex `X`, the unit `X ⟶ Sing |X|` of Mathlib's
realization–singular adjunction `sSetTopAdj` is a simplicial homotopy equivalence. -/
theorem realizationUnit_isHomotopyEquivalence (X : SSet.{u}) [X.KanComplex] :
    ∃ g : TopCat.toSSet.obj (SSet.toTop.obj X) ⟶ X,
      Nonempty (SSet.Homotopy (sSetTopAdj.unit.app X ≫ g) (𝟙 X)) ∧
      Nonempty (SSet.Homotopy (g ≫ sSetTopAdj.unit.app X)
        (𝟙 (TopCat.toSSet.obj (SSet.toTop.obj X)))) := by
  have h := (SSet.realizationUnit_ordinary_homotopy_equivalence X).isHomotopyEquivalence
  have h' := h.comp_iso (SSet.nnSingRealIso X)
  rw [← SSet.sSetTopAdj_unit_app_eq] at h'
  exact h'

end AutomaticCoherence.MainTheorem
