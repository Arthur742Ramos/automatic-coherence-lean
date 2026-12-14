import NaturalCoherence.HornSearch
import NaturalCoherence.Obstruction

/-!
# Horn search for strictly natural fillers

`HornSearch.lean` gives a fair, computable search over finite-stage horn words of the free
chosen Kan complex `F A` on an effective input `A`, with a decidable candidate check. This file
connects it to uniform boundaries `b : ∂Δ[n + 1] ⟶ U F A` and to strictly natural fillers
(`exists_naturalFiller_iff`, section 2 of `STATUS.md`).

* `extends_iff_faces`: a map `∂Δ[n + 1] ⟶ X` extends to `Δ[n + 1]` iff some `(n + 1)`-simplex
  of `X` has the faces of the boundary.
* `exists_boundaryWords`: every uniform boundary is represented by finitely many words (its
  `n + 2` faces).
* `exists_naturalFiller_iff_search`: for boundary words representing `b`, `b` has a strictly
  natural filler iff the search succeeds at some finite bound. So the search is a semi-decision
  procedure: it terminates exactly when a filler exists.
-/

set_option autoImplicit false

open CategoryTheory Simplicial SSet Opposite

namespace NaturalCoherence

namespace HornSearch

lemma extends_iff_faces {X : SSet.{0}} {n : ℕ} (b : (∂Δ[n + 1] : SSet.{0}) ⟶ X) :
    (∃ σ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ σ = b) ↔
      ∃ y : X _⦋n + 1⦌, ∀ j, X.δ j y = SSet.yonedaEquiv (boundary.ι j ≫ b) := by
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨SSet.yonedaEquiv σ, fun j => ?_⟩
    rw [← Category.assoc, boundary.ι_ι]
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨y, hy⟩
    refine ⟨SSet.yonedaEquiv.symm y, boundary.hom_ext fun j => ?_⟩
    rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, hy,
      Equiv.symm_apply_apply]

variable {R0 : Raw} (h0 : R0.Lawful)

/-- The boundary words `w` represent the uniform boundary `b`. -/
def Represents {n : ℕ} (w : Fin (n + 2) → Word R0 n)
    (b : UniformBoundary (input h0) (n + 1)) : Prop :=
  ∀ j, (w j).interp h0 = SSet.yonedaEquiv (boundary.ι j ≫ b)

/-- Every uniform boundary is finitely represented by words. -/
theorem exists_boundaryWords {n : ℕ} (b : UniformBoundary (input h0) (n + 1)) :
    ∃ w : Fin (n + 2) → Word R0 n, Represents h0 w b := by
  choose m x hx using fun j => interp_surjective h0 (SSet.yonedaEquiv (boundary.ι j ≫ b))
  exact ⟨fun j => ⟨m j, x j⟩, hx⟩

/-- **Search for strictly natural fillers.** For boundary words representing a uniform boundary
`b` of the free chosen Kan complex on an effective input, `b` has a strictly natural filler iff
the fair search over finite-stage horn words succeeds at some finite bound. -/
theorem exists_naturalFiller_iff_search {n : ℕ} (b : UniformBoundary (input h0) (n + 1))
    (w : Fin (n + 2) → Word R0 n) (hw : Represents h0 w b) :
    (∃ ω, IsNaturalFiller b ω) ↔ ∃ N, (search w N).isSome := by
  rw [exists_naturalFiller_iff, extends_iff_faces, exists_search_iff h0]
  simp only [Fills, fun j => (hw j).symm]

/-- A certificate found by the search gives a strictly natural filler. -/
theorem exists_naturalFiller_of_search {n : ℕ} (b : UniformBoundary (input h0) (n + 1))
    (w : Fin (n + 2) → Word R0 n) (hw : Represents h0 w b) {N : ℕ} {c : Word R0 (n + 1)}
    (hc : search w N = some c) : ∃ ω, IsNaturalFiller b ω :=
  (exists_naturalFiller_iff_search h0 b w hw).2 ⟨N, by rw [hc]; rfl⟩

end HornSearch

end NaturalCoherence
