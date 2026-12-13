import NaturalCoherence.ActualSpheres
import NaturalCoherence.BallNoRetraction

/-!
# The actual spheres `Sⁿ⁺¹` are not contractible; the `S²`/`S³` obstructions unconditionally

`ActualSpheres.lean` reduces the degree-one versus degree-zero obstructions for `Sing Sⁿ⁺¹`
exactly to the criterion `SphereNotContractible n := ¬ ContractibleSpace Sⁿ⁺¹`, proved there only
for `n = 0` (through `π₁` of the circle). `BallNoRetraction.lean` proves, in every dimension and
without any hypothesis, that the unit sphere of `ℝᴺ` is not contractible (no-retraction theorem
and Brouwer, by an analytic argument). Here `Sⁿ⁺¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1`
is literally that sphere with `N = n + 2`, so:

* **`sphereNotContractible n`** for every `n`; in particular `sphereNotContractible_one` (`S²`)
  and `sphereNotContractible_two` (`S³`). (For `n = 0` this is a second, independent proof of
  `sphereNotContractible_zero`.)
* All the conditional statements of `ActualSpheres` become unconditional: `sigma_class_ne_one'`,
  `isEmpty_relStruct₀`, `isEmpty_homotopyRel`, `no_filler`, `not_subsingleton` for every `n`, and
  the named `S2` / `S3` forms below.
-/

open CategoryTheory Simplicial SSet TopCat

noncomputable section

namespace NaturalCoherence

namespace ActualSpheres

open SphereQuotient SingularRelHomotopy Geometric SingularLoops

/-- **No sphere `Sⁿ⁺¹ ⊆ ℝⁿ⁺²` is contractible** (unconditional). -/
theorem sphereNotContractible (n : ℕ) : SphereNotContractible n :=
  BallNoRetraction.not_contractibleSpace_sphere (N := n + 2)

/-- **`S²` is not contractible.** -/
theorem sphereNotContractible_one : SphereNotContractible 1 := sphereNotContractible 1

/-- **`S³` is not contractible.** -/
theorem sphereNotContractible_two : SphereNotContractible 2 := sphereNotContractible 2

variable (n : ℕ)

/-- The degree-one class of `Sing Sⁿ⁺¹` is not the base point, for every `n`. -/
theorem sigma_class_ne_one' : HomotopyClasses.mk (sigma n) ≠ HomotopyClasses.one :=
  sigma_class_ne_one (sphereNotContractible n)

/-- No singular `(n + 2)`-simplex relates `sigma n` to the constant simplex. -/
theorem isEmpty_relStruct₀ : IsEmpty (PtSimplex.RelStruct₀ (sigma n) RelativeMorphism.const) :=
  ⟨fun ρ => sphereNotContractible n (relStruct₀_sigma_iff.1 ⟨ρ⟩)⟩

/-- The quotient map `q n : Δⁿ⁺¹ → Sⁿ⁺¹` is not null-homotopic relative to `∂Δⁿ⁺¹`. -/
theorem isEmpty_homotopyRel :
    IsEmpty ((q n).HomotopyRel (ContinuousMap.const _ (south n)) (boundarySet (n + 1))) :=
  ⟨fun F => sphereNotContractible n (homotopyRel_q_iff.1 ⟨F⟩)⟩

/-- The pointed boundary `(sigma n, const, …, const)` of `Δ[n + 2]` has no filler in `Sing Sⁿ⁺¹`. -/
theorem no_filler :
    ¬ ∃ τ : Δ[n + 2] ⟶ toSSet.obj (SphT n), ∂Δ[n + 2].ι ≫ τ = NaturalCoherence.sphere (sigma n) :=
  fun h => sphereNotContractible n (sphere_sigma_extends_iff.1 h)

/-- The classes of `Sing Sⁿ⁺¹` in degree `n + 1` at the south pole are not all trivial. -/
theorem not_subsingleton :
    ¬ Subsingleton (HomotopyClasses (toSSet.obj (SphT n)) (n + 1) (pt (south n))) :=
  fun h => sphereNotContractible n (subsingleton_iff.1 h)

/-! ### `K(S²)`: degree one versus degree zero, unconditionally -/

namespace S2

/-- **The degree-one and degree-zero classes of `π₂ (Sing S²)` differ.** -/
theorem class_ne_one : HomotopyClasses.mk (sigma 1) ≠ HomotopyClasses.one :=
  class_ne_iff.2 sphereNotContractible_one

/-- No singular tetrahedron of `S²` relates the degree-one triangle to the constant one. -/
theorem isEmpty_relStruct₀ : IsEmpty (PtSimplex.RelStruct₀ (sigma 1) RelativeMorphism.const) :=
  not_relStruct₀ sphereNotContractible_one

/-- The boundary `(sigma 1, const, const, const)` of `Δ[3]` has no filler in `Sing S²`. -/
theorem no_filler :
    ¬ ∃ τ : Δ[3] ⟶ toSSet.obj (SphT 1), ∂Δ[3].ι ≫ τ = NaturalCoherence.sphere (sigma 1) :=
  not_extends sphereNotContractible_one

/-- `π₂ (Sing S², south)` is not trivial. -/
theorem not_subsingleton :
    ¬ Subsingleton (HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt (south 1))) :=
  ActualSpheres.not_subsingleton 1

end S2

/-! ### `K(S³)`: distinct same-boundary tetrahedra, unconditionally -/

namespace S3

/-- **The two tetrahedra of `S³` with the same boundary are not homotopic relative to `∂Δ³`.** -/
theorem isEmpty_homotopyRel :
    IsEmpty ((q 2).HomotopyRel (ContinuousMap.const _ (south 2)) (boundarySet 3)) :=
  not_homotopyRel sphereNotContractible_two

/-- The degree-one and degree-zero classes of `π₃ (Sing S³)` differ. -/
theorem class_ne_one : HomotopyClasses.mk (sigma 2) ≠ HomotopyClasses.one :=
  class_ne_iff.2 sphereNotContractible_two

/-- No singular `4`-simplex of `S³` relates the two tetrahedra. -/
theorem isEmpty_relStruct₀ : IsEmpty (PtSimplex.RelStruct₀ (sigma 2) RelativeMorphism.const) :=
  not_relStruct₀ sphereNotContractible_two

/-- The boundary `(sigma 2, const, …, const)` of `Δ[4]` has no filler in `Sing S³`. -/
theorem no_filler :
    ¬ ∃ τ : Δ[4] ⟶ toSSet.obj (SphT 2), ∂Δ[4].ι ≫ τ = NaturalCoherence.sphere (sigma 2) :=
  ActualSpheres.no_filler 2

end S3

end ActualSpheres

end NaturalCoherence
