import NaturalCoherence.SphereNonContractible
import NaturalCoherence.SphereApprox

/-!
# Low homotopy classes of the actual spheres vanish; `π₂ (Sing S³)` and `π₁` are trivial

`Sⁿ⁺¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1` and `Sing Sⁿ⁺¹ = TopCat.toSSet.obj Sⁿ⁺¹`
as in `ActualSpheres.lean`. Nothing about any homotopy group of a sphere is assumed, and no
algebraic model (`K(A, n)`, `BZ`, …) stands in for a sphere.

## Main results

* **`homotopyClasses_eq_one_of_lt`**: for `k < n`, every pointed `(k + 1)`-simplex of `Sing Sⁿ⁺¹`
  at any base point is in the trivial class. **`subsingleton_homotopyClasses_of_lt`**: the set of
  classes `HomotopyClasses (Sing Sⁿ⁺¹) (k + 1) x` is a singleton at **every** vertex `x`.
  The topological input is `SphereApprox.nullHomotopyRel_of_finrank_lt` (Stone–Weierstrass
  smoothing, Mathlib's Sard-type `Differentiable.dense_compl_range_of_finrank_lt_finrank` and a
  stereographic contraction), transported by the relative-homotopy comparison
  `homotopyClasses_mk_eq_one_iff` of `SingularRelHomotopy.lean`.
* **`S3.pi2_trivial`**, `S3.pi1_trivial`, `S2.pi1_trivial`. Consequences: every
  `∂Δ[3] ⟶ Sing S³` (`S3.every_boundary_three_extends`) and every `∂Δ[2] ⟶ Sing S³`, `Sing S²`
  extends to the simplex.
* **Degree-zero criterion in the top dimension** (`homotopyClasses_eq_one_of_not_surjective`): a
  pointed simplex of `Sing Sⁿ⁺¹`, of any dimension, whose underlying map misses a point is in the
  trivial class. Hence (with section 36) **every** pointed simplex in the class of the degree-one
  simplex `sigma n` is surjective (`surjective_of_class_eq_sigma`), and two constant-boundary
  tetrahedra of `S³` lie in different classes as soon as one misses a point and the other is
  related to `sigma 2` (`S3.class_ne_of_missed`).

## What this does not do

It does not compute `π₂ (Sing S²)` and defines no degree. See the `S²` section of `STATUS.md`
(section 37) for the exact missing bridge.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace ActualSpheres

open SphereQuotient SingularRelHomotopy Geometric SingularLoops IntervalExample

/-! ### The coordinate injection of the topological simplex -/

/-- The first `k + 1` barycentric coordinates of a point of `Δᵏ⁺¹`; the last one is determined. -/
def coords (k : ℕ) (x : StdSimplex ℝ (Fin (k + 2))) : Fin (k + 1) → ℝ :=
  fun i => x.weights i.castSucc

lemma continuous_coords (k : ℕ) : Continuous (coords k) := by
  have h := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 2))).continuous
  exact continuous_pi fun i => (continuous_apply i.castSucc).comp h

lemma coords_injective (k : ℕ) : Function.Injective (coords k) := by
  intro x y h
  have hc : ∀ i : Fin (k + 1), x.weights i.castSucc = y.weights i.castSucc := fun i =>
    congrFun h i
  have hx := sum_weights x
  have hy := sum_weights y
  rw [Fin.sum_univ_castSucc] at hx hy
  simp_rw [hc] at hx
  have hl : x.weights (Fin.last (k + 1)) = y.weights (Fin.last (k + 1)) := by linarith
  apply StdSimplex.ext
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact hc j
  · exact hl

lemma finrank_coords_lt {k n : ℕ} (hk : k < n) :
    Module.finrank ℝ (Fin (k + 1) → ℝ) + 1 < Module.finrank ℝ (E n) := by
  rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  omega

/-! ### Classes below the top dimension vanish -/

variable {n k : ℕ}

/-- **Below the top dimension every class of `Sing Sⁿ⁺¹` is trivial.** For `k < n`, every pointed
`(k + 1)`-simplex of `Sing Sⁿ⁺¹`, at any base point `t₀`, is null-homotopic relative to the
boundary, hence in the class of the constant simplex. -/
theorem homotopyClasses_eq_one_of_lt (hk : k < n) (t₀ : Sph n)
    (f : (toSSet.obj (SphT n)).PtSimplex (k + 1) (pt t₀)) :
    HomotopyClasses.mk f = HomotopyClasses.one := by
  rw [homotopyClasses_mk_eq_one_iff]
  exact SphereApprox.nullHomotopyRel_of_finrank_lt (coords k) (continuous_coords k)
    (coords_injective k) (finrank_coords_lt hk) (cont f.map) t₀ (boundarySet (k + 1))
    (fun _ hx => cont_ptSimplex_of_mem_boundary f hx)

/-- Every vertex of `Sing T` is the vertex of a point. -/
lemma exists_pt_eq {T : TopCat.{0}} (x : (toSSet.obj T) _⦋0⦌) : ∃ t : T, pt t = x :=
  ⟨toSSetObj₀Equiv x, Equiv.symm_apply_apply _ _⟩

/-- **`π_(k+1) (Sing Sⁿ⁺¹, x)` is trivial for `k < n`, at every vertex `x`.** -/
theorem subsingleton_homotopyClasses_of_lt (hk : k < n) (x : (toSSet.obj (SphT n)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (toSSet.obj (SphT n)) (k + 1) x) := by
  obtain ⟨t₀, rfl⟩ := exists_pt_eq x
  constructor
  intro a b
  induction a using Quot.ind with | mk f => ?_
  induction b using Quot.ind with | mk g => ?_
  exact (homotopyClasses_eq_one_of_lt hk t₀ f).trans (homotopyClasses_eq_one_of_lt hk t₀ g).symm

/-- In the form of `RelStruct₀`: every pointed `(k + 1)`-simplex, `k < n`, is related to the
constant one by a singular `(k + 2)`-simplex. -/
theorem nonempty_relStruct₀_of_lt (hk : k < n) (t₀ : Sph n)
    (f : (toSSet.obj (SphT n)).PtSimplex (k + 1) (pt t₀)) :
    Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const) :=
  (subsingleton_homotopyClasses_iff.1 (subsingleton_homotopyClasses_of_lt hk (pt t₀))) f

/-- Every boundary `∂Δ[k + 2] ⟶ Sing Sⁿ⁺¹` extends to `Δ[k + 2]`, for `k < n`. -/
theorem boundary_extends_of_lt (hk : k < n) (b : (∂Δ[k + 2] : SSet.{0}) ⟶ toSSet.obj (SphT n)) :
    ∃ τ : Δ[k + 2] ⟶ toSSet.obj (SphT n), ∂Δ[k + 2].ι ≫ τ = b :=
  forall_extends_iff_subsingleton.2 (subsingleton_homotopyClasses_of_lt hk) b

/-! ### The degree-zero criterion in any dimension -/

/-- **A pointed simplex that misses a point is in the trivial class** (any dimension, any sphere):
the stereographic projection from the missed point contracts it relative to the boundary. -/
theorem homotopyClasses_eq_one_of_not_surjective (t₀ : Sph n)
    (f : (toSSet.obj (SphT n)).PtSimplex (k + 1) (pt t₀))
    (hf : ¬ Function.Surjective (cont f.map)) :
    HomotopyClasses.mk f = HomotopyClasses.one := by
  obtain ⟨p, hp⟩ := not_forall.1 hf
  have hp' : ∀ z, cont f.map z ≠ p := fun z h => hp ⟨z, h⟩
  have hbd : (StdSimplex.map (Fin.succAbove 0) (default : StdSimplex ℝ (Fin (k + 1)))) ∈
      boundarySet (k + 1) := map_mem_boundarySet 0 default
  have ht₀ : t₀ ≠ p := fun h => hp' _ ((cont_ptSimplex_of_mem_boundary f hbd).trans h)
  rw [homotopyClasses_mk_eq_one_iff]
  exact ⟨SphereApprox.homotopyRelConstOfMissed (cont f.map) p t₀ hp' ht₀ (boundarySet (k + 1))
    (fun _ hx => cont_ptSimplex_of_mem_boundary f hx)⟩

/-- **Every pointed simplex in the class of `sigma n` is surjective.** -/
theorem surjective_of_class_eq_sigma
    (f : (toSSet.obj (SphT n)).PtSimplex (n + 1) (pt (south n)))
    (hf : HomotopyClasses.mk f = HomotopyClasses.mk (sigma n)) :
    Function.Surjective (cont f.map) := by
  by_contra h
  exact sigma_class_ne_one' n (hf.symm.trans (homotopyClasses_eq_one_of_not_surjective _ f h))

/-- The degree-one simplex itself is surjective (this is also `q_surjective`). -/
theorem surjective_cont_sigma : Function.Surjective (cont (sigma n).map) :=
  surjective_of_class_eq_sigma (sigma n) rfl

/-- **Two pointed top simplices, one missing a point, the other in the degree-one class, are in
different classes.** -/
theorem class_ne_of_missed
    (f g : (toSSet.obj (SphT n)).PtSimplex (n + 1) (pt (south n)))
    (hf : ¬ Function.Surjective (cont f.map))
    (hg : HomotopyClasses.mk g = HomotopyClasses.mk (sigma n)) :
    HomotopyClasses.mk f ≠ HomotopyClasses.mk g := by
  rw [homotopyClasses_eq_one_of_not_surjective _ f hf, hg]
  exact (sigma_class_ne_one' n).symm

/-! ### `S³` -/

namespace S3

/-- **`π₂ (Sing S³, x)` is trivial at every vertex `x`.** -/
theorem pi2_trivial (x : (toSSet.obj (SphT 2)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (toSSet.obj (SphT 2)) 2 x) :=
  subsingleton_homotopyClasses_of_lt (k := 1) (by norm_num) x

/-- `π₁ (Sing S³, x)` is trivial at every vertex `x`. -/
theorem pi1_trivial (x : (toSSet.obj (SphT 2)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (toSSet.obj (SphT 2)) 1 x) :=
  subsingleton_homotopyClasses_of_lt (k := 0) (by norm_num) x

/-- Every pointed singular triangle of `S³` is related to the constant triangle. -/
theorem triangle_relStruct₀ (t₀ : Sph3) (f : (toSSet.obj (SphT 2)).PtSimplex 2 (pt t₀)) :
    Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const) :=
  nonempty_relStruct₀_of_lt (k := 1) (by norm_num) t₀ f

/-- Every boundary `∂Δ[3] ⟶ Sing S³` extends to a singular tetrahedron. -/
theorem every_boundary_three_extends (b : (∂Δ[3] : SSet.{0}) ⟶ toSSet.obj (SphT 2)) :
    ∃ τ : Δ[3] ⟶ toSSet.obj (SphT 2), ∂Δ[3].ι ≫ τ = b :=
  boundary_extends_of_lt (k := 1) (by norm_num) b

/-- Every boundary `∂Δ[2] ⟶ Sing S³` extends to a singular triangle. -/
theorem every_boundary_two_extends (b : (∂Δ[2] : SSet.{0}) ⟶ toSSet.obj (SphT 2)) :
    ∃ τ : Δ[2] ⟶ toSSet.obj (SphT 2), ∂Δ[2].ι ≫ τ = b :=
  boundary_extends_of_lt (k := 0) (by norm_num) b

/-- **Degree zero:** a constant-boundary tetrahedron of `S³` that misses a point is related to the
constant tetrahedron. -/
theorem tetrahedron_class_eq_one_of_missed (t₀ : Sph3)
    (f : (toSSet.obj (SphT 2)).PtSimplex 3 (pt t₀)) (hf : ¬ Function.Surjective (cont f.map)) :
    HomotopyClasses.mk f = HomotopyClasses.one :=
  homotopyClasses_eq_one_of_not_surjective t₀ f hf

/-- **Degree one versus degree zero:** a constant-boundary tetrahedron that misses a point is not
in the class of `sigma 2`. -/
theorem class_ne_sigma_of_missed (f : (toSSet.obj (SphT 2)).PtSimplex 3 (pt (south 2)))
    (hf : ¬ Function.Surjective (cont f.map)) :
    HomotopyClasses.mk f ≠ HomotopyClasses.mk (sigma 2) :=
  class_ne_of_missed f (sigma 2) hf rfl

/-- Every constant-boundary tetrahedron in the class of `sigma 2` is surjective onto `S³`. -/
theorem surjective_of_class_eq_sigma (f : (toSSet.obj (SphT 2)).PtSimplex 3 (pt (south 2)))
    (hf : HomotopyClasses.mk f = HomotopyClasses.mk (sigma 2)) :
    Function.Surjective (cont f.map) :=
  ActualSpheres.surjective_of_class_eq_sigma f hf

end S3

/-! ### `S²` -/

namespace S2

/-- `π₁ (Sing S², x)` is trivial at every vertex `x`. -/
theorem pi1_trivial (x : (toSSet.obj (SphT 1)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (toSSet.obj (SphT 1)) 1 x) :=
  subsingleton_homotopyClasses_of_lt (k := 0) (by norm_num) x

/-- Every boundary `∂Δ[2] ⟶ Sing S²` extends to a singular triangle. -/
theorem every_boundary_two_extends (b : (∂Δ[2] : SSet.{0}) ⟶ toSSet.obj (SphT 1)) :
    ∃ τ : Δ[2] ⟶ toSSet.obj (SphT 1), ∂Δ[2].ι ≫ τ = b :=
  boundary_extends_of_lt (k := 0) (by norm_num) b

/-- **Degree zero:** a constant-boundary triangle of `S²` that misses a point is in the trivial
class of `π₂ (Sing S²)`. -/
theorem triangle_class_eq_one_of_missed (t₀ : Sph2)
    (f : (toSSet.obj (SphT 1)).PtSimplex 2 (pt t₀)) (hf : ¬ Function.Surjective (cont f.map)) :
    HomotopyClasses.mk f = HomotopyClasses.one :=
  homotopyClasses_eq_one_of_not_surjective t₀ f hf

/-- A constant-boundary triangle that misses a point is not in the class of `sigma 1`. -/
theorem class_ne_sigma_of_missed (f : (toSSet.obj (SphT 1)).PtSimplex 2 (pt (south 1)))
    (hf : ¬ Function.Surjective (cont f.map)) :
    HomotopyClasses.mk f ≠ HomotopyClasses.mk (sigma 1) :=
  class_ne_of_missed f (sigma 1) hf rfl

/-- Every constant-boundary triangle in the class of `sigma 1` is surjective onto `S²`. -/
theorem surjective_of_class_eq_sigma (f : (toSSet.obj (SphT 1)).PtSimplex 2 (pt (south 1)))
    (hf : HomotopyClasses.mk f = HomotopyClasses.mk (sigma 1)) :
    Function.Surjective (cont f.map) :=
  ActualSpheres.surjective_of_class_eq_sigma f hf

end S2

end ActualSpheres

end NaturalCoherence
