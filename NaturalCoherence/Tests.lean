import NaturalCoherence

/-!
# Tests for the natural-coherence tranche

Each `example` instantiates an exported theorem at a concrete input shape, so that a change that
weakens a statement (for instance by adding a hypothesis) breaks this file.  Run with
`lake env lean NaturalCoherence/Tests.lean`.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence.Tests

universe u

/-- Weak contractibility alone (no hypothesis on `U F A`) gives natural fillers. -/
example (A : SSet.{u}) (hA : WeaklyContractible A) (n : ℕ) (b : UniformBoundary A n) :
    ∃ ω : NatOp A (Δ[n] : SSet.{u}), ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X),
      ∂Δ[n].ι ≫ ω.op K x = b.eval K x :=
  exists_naturalFiller_of_weaklyContractible hA b

/-- Over the input `Δ[3]`, every uniform `2`-boundary has a natural filler at degree zero. -/
example (b : UniformBoundary (Δ[3] : SSet.{u}) 2) : Nonempty (NaturalFillers b 0) :=
  nonempty_naturalFillers_zero (weaklyContractible_stdSimplex 3) b

/-- Over the input `Λ[2, 1]`, every `∂Δ[4]`-family of natural fillers of a uniform `1`-boundary
extends to a `Δ[4]`-family. -/
example (b : UniformBoundary (Λ[2, 1] : SSet.{u}) 1) (σ : (∂Δ[4] : SSet.{u}) ⟶ fiber b) :
    ∃ τ : Δ[4] ⟶ fiber b, ∂Δ[4].ι ≫ τ = σ :=
  fiber_extend weaklyContractible_horn_two_one b σ

/-- Any two natural fillers over the input `Δ[1]` are joined by a natural homotopy. -/
example (b : UniformBoundary (Δ[1] : SSet.{u}) 2) (F₀ F₁ : NaturalFillers b 0) :
    ∃ H : NaturalFillers b 1, H.map (stdSimplex.δ 1) = F₀ ∧ H.map (stdSimplex.δ 0) = F₁ :=
  exists_naturalFillers_one (weaklyContractible_stdSimplex 1) b F₀ F₁

/-- The bridge is an equivalence. -/
example (A : SSet.{u}) : WeaklyContractible A ↔ IsContractibleKan (free A).X :=
  weaklyContractible_iff_isContractibleKan_free

/-- The obstruction is genuine: two points are not weakly contractible. -/
example : ¬ WeaklyContractible (∂Δ[1] : SSet.{u}) := not_weaklyContractible_boundaryOne

/-- … and for them some uniform boundary has no natural filler. -/
example : ∃ (n : ℕ) (b : UniformBoundary (∂Δ[1] : SSet.{u}) n),
    ∀ ω, ¬ IsNaturalFiller b ω :=
  exists_boundary_without_naturalFiller not_weaklyContractible_boundaryOne

/-- The discrete chosen Kan complex fills horns by constants. -/
example (n : ℕ) (i : Fin (n + 2)) (h : (Λ[n + 1, i] : SSet.{u}) ⟶ disc (ULift.{u} Bool)) :
    ∃ t, (discKan (ULift.{u} Bool)).fill h = discConst _ t :=
  ⟨_, rfl⟩

/-- Ordinary naturality forces factorization through the input. -/
example (A S : SSet.{u}) (s : S ⟶ A) : OrdNatOp.equiv A S (OrdNatOp.ofHom s) = s :=
  (OrdNatOp.equiv A S).right_inv s

/-- The inner `2`-horn: strict natural fillers everywhere, no ordinary filler. -/
example : (∀ (n : ℕ) (b : UniformBoundary (Λ[2, 1] : SSet.{u}) n), IsContractibleKan (fiber b)) ∧
    ¬ ∃ ω : OrdNatOp (Λ[2, 1] : SSet.{u}) Δ[2], ∀ K x, Λ[2, 1].ι ≫ ω.op K x = x :=
  horn_two_one_strict_vs_ordinary

/-- The chosen-filler operation is a strictly natural filler of the inner horn that is not
ordinarily natural. -/
example : ¬ ∃ ω' : OrdNatOp (Λ[2, 1] : SSet.{u}) Δ[2], ω'.toNatOp = strictHornFiller 1 1 :=
  strict_not_ordinary_horn_two_one.2 _ (strictHornFiller_spec 1 1)

end NaturalCoherence.Tests
