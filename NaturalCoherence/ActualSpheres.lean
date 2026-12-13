import NaturalCoherence.SphereQuotient
import NaturalCoherence.SingularCircle

/-!
# The singular complexes of the actual spheres `S¹`, `S²`, `S³`

`Sⁿ⁺¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1` (`SphereQuotient.Sph n`), the
standard unit sphere, and its Mathlib singular complex `Sing Sⁿ⁺¹ = TopCat.toSSet.obj Sⁿ⁺¹` (a
Kan complex). No algebraic model stands in for the sphere.

## The degree-one simplex

`sigma n : (Sing Sⁿ⁺¹).PtSimplex (n + 1) (pt south)` is the singular simplex given by the quotient
map `q n : Δⁿ⁺¹ → Sⁿ⁺¹` of `SphereQuotient.lean` (boundary to the south pole, homeomorphism of
`Δⁿ⁺¹/∂Δⁿ⁺¹` onto the sphere). The constant simplex has the same (constant) boundary.

* `sigma_ne_const`: the two are distinct simplices (unconditional).
* **`contractible_of_homotopyRel`**: a null-homotopy of `q n` relative to `∂Δⁿ⁺¹` descends along
  the quotient map `I × Δⁿ⁺¹ → I × Sⁿ⁺¹` to a null-homotopy of the identity of `Sⁿ⁺¹`.
* **`sigma_class_eq_one_iff`**: the class of `sigma n` in
  `HomotopyClasses (Sing Sⁿ⁺¹) (n + 1) (pt south)` is the base point **iff `Sⁿ⁺¹` is
  contractible**. Variants: `relStruct₀_sigma_iff`, `homotopyRel_q_iff`, `subsingleton_iff`,
  `sphere_sigma_extends_iff` (the pointed boundary `∂Δ[n + 2] ⟶ Sing Sⁿ⁺¹` with faces
  `(sigma n, const, …, const)` extends iff `Sⁿ⁺¹` is contractible).

So for `Sⁿ⁺¹` the negative statement "the degree-one class is not the degree-zero class" is
**exactly equivalent** to `¬ ContractibleSpace Sⁿ⁺¹` (`SphereNotContractible n`).

## What is proved unconditionally, and what is open

* `n = 0` (the circle): `sphereNotContractible_zero`, from Mathlib's computation of the
  fundamental group of `Circle` through the covering `exp : ℝ → S¹` (`ℤ ∙ 2π` is not trivial) and
  the isometry `ℂ ≃ ℝ²`. Hence `S1.sigma_class_ne_one`, `S1.not_relStruct₀`,
  `S1.not_extends`: the full route is verified in dimension one.
* `n = 1, 2` (`S²`, `S³`): the pinned Mathlib has no Brouwer fixed point theorem, no degree theory
  and no homology computation of spheres, so `SphereNotContractible 1` and
  `SphereNotContractible 2` are **open hypotheses** here. The theorems in the `S2`, `S3`
  sections are stated as exact equivalences with them, and as implications from them; nothing
  is assumed beyond the displayed hypothesis.
* (Closed downstream: `SphereNonContractible.lean` proves `sphereNotContractible n` for every
  `n`, from the no-retraction theorem of `BallNoRetraction.lean`, and states the `S2`/`S3`
  obstructions unconditionally.)
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace ActualSpheres

open SphereQuotient SingularRelHomotopy SingularLoops CoveringLift Geometric Based
  IntervalExample

/-- The sphere `Sⁿ⁺¹` as an object of `TopCat`. -/
abbrev SphT (n : ℕ) : TopCat.{0} := TopCat.of (Sph n)

variable {n : ℕ}

/-- **The degree-one pointed simplex** of `Sing Sⁿ⁺¹`: the quotient map `Δⁿ⁺¹ → Sⁿ⁺¹`. -/
def sigma (n : ℕ) : (toSSet.obj (SphT n)).PtSimplex (n + 1) (pt (south n)) :=
  ptOfCont (E := SphT n) (q n) (south n) fun j z => q_of_mem_boundary (map_mem_boundarySet j z)

lemma cont_sigma : cont (sigma n).map = q n :=
  cont_simplexOfCont (T := SphT n) (q n)

lemma cont_const_eq (n : ℕ) :
    cont (RelativeMorphism.const : (toSSet.obj (SphT n)).PtSimplex (n + 1) (pt (south n))).map =
      ContinuousMap.const _ (south n) := by
  ext1 z
  exact cont_const (T := SphT n) (south n) z

/-- The degree-one simplex and the constant simplex are distinct (same boundary). -/
theorem sigma_ne_const : sigma n ≠ RelativeMorphism.const := by
  intro h
  have := congrArg (fun f : (toSSet.obj (SphT n)).PtSimplex (n + 1) (pt (south n)) =>
    cont f.map (bary n)) h
  simp only [cont_sigma, cont_const_eq, ContinuousMap.const_apply, q_bary] at this
  exact north_ne_south this

/-! ### Descent of a relative null-homotopy -/

/-- The quotient map `I × Δⁿ⁺¹ → I × Sⁿ⁺¹`. -/
def prodQ (n : ℕ) : C(I × Simp n, I × Sph n) := (ContinuousMap.id I).prodMap (q n)

lemma isQuotientMap_prodQ : Topology.IsQuotientMap (prodQ n) :=
  .of_surjective_continuous
    (fun ty => by
      obtain ⟨x, hx⟩ := q_surjective ty.2
      exact ⟨(ty.1, x), Prod.ext rfl hx⟩)
    (prodQ n).continuous

/-- **A null-homotopy of `q` relative to `∂Δⁿ⁺¹` makes `Sⁿ⁺¹` contractible.** -/
theorem contractible_of_homotopyRel
    (F : (q n).HomotopyRel (ContinuousMap.const _ (south n)) (boundarySet (n + 1))) :
    ContractibleSpace (Sph n) := by
  have hfac : Function.FactorsThrough F.toContinuousMap (prodQ n) := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨ht, hq⟩ := Prod.ext_iff.1 h
    change t = t' at ht
    change q n x = q n x' at hq
    subst ht
    rcases (q_eq_iff x x').1 hq with rfl | ⟨hx, hx'⟩
    · rfl
    · change F (t, x) = F (t, x')
      rw [F.eq_fst t hx, F.eq_fst t hx', q_of_mem_boundary hx, q_of_mem_boundary hx']
  let G := isQuotientMap_prodQ.lift F.toContinuousMap hfac
  have hG : ∀ t x, G (t, q n x) = F (t, x) := fun t x =>
    congrFun (congrArg DFunLike.coe (isQuotientMap_prodQ.lift_comp F.toContinuousMap hfac)) (t, x)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨south n, ⟨{
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩⟩
  · obtain ⟨x, rfl⟩ := q_surjective y
    change G (0, q n x) = q n x
    rw [hG, F.apply_zero]
  · obtain ⟨x, rfl⟩ := q_surjective y
    change G (1, q n x) = south n
    rw [hG, F.apply_one]; rfl

/-- If `Sⁿ⁺¹` is contractible, every homotopy class of `Sing Sⁿ⁺¹`, in every degree, is trivial. -/
theorem subsingleton_of_contractible (h : ContractibleSpace (Sph n)) (k : ℕ)
    (x : (toSSet.obj (SphT n)) _⦋0⦌) : Subsingleton (HomotopyClasses (toSSet.obj (SphT n)) k x) :=
  have : ContractibleSpace (SphT n) := h
  (forall_extends_iff_subsingleton.1
    (isContractibleKan_iff_forall_extends.1
      ((simpliciallyContractible_toSSet (SphT n)).isContractibleKan) (k + 1))) x

/-! ### The exact equivalences -/

/-- **The degree-one class is trivial iff the sphere is contractible.** -/
theorem sigma_class_eq_one_iff :
    HomotopyClasses.mk (sigma n) = HomotopyClasses.one ↔ ContractibleSpace (Sph n) := by
  constructor
  · intro h
    obtain ⟨F⟩ := homotopyClasses_mk_eq_one_iff.1 h
    rw [cont_sigma] at F
    exact contractible_of_homotopyRel F
  · intro h
    have := subsingleton_of_contractible h (n + 1) (pt (south n))
    exact Subsingleton.elim _ _

/-- The same, for the simplicial relation to the constant simplex. -/
theorem relStruct₀_sigma_iff :
    Nonempty (PtSimplex.RelStruct₀ (sigma n) RelativeMorphism.const) ↔
      ContractibleSpace (Sph n) := by
  rw [← sigma_class_eq_one_iff]
  exact ⟨fun h => Quot.sound h, fun h =>
    (relStruct₀_const_iff_of_eqvGen (Quot.eqvGen_exact h)).2 ⟨PtSimplex.RelStruct.refl _ _⟩⟩

/-- The same, for the topological relative null-homotopy of the quotient map. -/
theorem homotopyRel_q_iff :
    Nonempty ((q n).HomotopyRel (ContinuousMap.const _ (south n)) (boundarySet (n + 1))) ↔
      ContractibleSpace (Sph n) := by
  rw [← relStruct₀_sigma_iff, relStruct₀_const_iff_homotopyRel, cont_sigma]

/-- Triviality of the whole set of classes in degree `n + 1` at the south pole. -/
theorem subsingleton_iff :
    Subsingleton (HomotopyClasses (toSSet.obj (SphT n)) (n + 1) (pt (south n))) ↔
      ContractibleSpace (Sph n) :=
  ⟨fun _ => sigma_class_eq_one_iff.1 (Subsingleton.elim _ _),
    fun h => subsingleton_of_contractible h _ _⟩

/-- The pointed boundary `∂Δ[n + 2] ⟶ Sing Sⁿ⁺¹` with faces `(sigma n, const, …, const)` extends
to `Δ[n + 2]` iff the sphere is contractible. -/
theorem sphere_sigma_extends_iff :
    (∃ τ : Δ[n + 2] ⟶ toSSet.obj (SphT n), ∂Δ[n + 2].ι ≫ τ = NaturalCoherence.sphere (sigma n)) ↔
      ContractibleSpace (Sph n) := by
  rw [NaturalCoherence.sphere_extends_iff, relStruct₀_sigma_iff]

/-! ### The open criterion and the verified case `n = 0` -/

/-- **The non-nullhomotopy criterion** for `Sⁿ⁺¹`: the sphere is not contractible (equivalently,
by `contractible_iff_id_nullhomotopic`, its identity is not null-homotopic). Proved for `n = 0`;
open for `n ≥ 1` at the pinned Mathlib. -/
def SphereNotContractible (n : ℕ) : Prop := ¬ ContractibleSpace (Sph n)

/-- Mathlib's `Circle` is not contractible: its fundamental group is the deck group `ℤ ∙ 2π`
of `exp : ℝ → S¹`. -/
theorem not_contractibleSpace_circle : ¬ ContractibleSpace Circle := by
  intro h
  let e : Circle.exp ⁻¹' {1} := ⟨0, by simp⟩
  have : Subsingleton (FundamentalGroup Circle 1) := inferInstance
  have hs := (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).toEquiv.symm.subsingleton
  have := @Subsingleton.elim _ hs (MulOpposite.op (Multiplicative.ofAdd 0))
    (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩))
  have h2 := congrArg (fun z => ((Multiplicative.toAdd (MulOpposite.unop z) :
    AddSubgroup.zmultiples (2 * Real.pi)) : ℝ)) this
  simp only [MulOpposite.unop_op, toAdd_ofAdd, ZeroMemClass.coe_zero] at h2
  linarith [Real.pi_pos]

/-- The standard circle `S¹ ⊆ ℝ²` is homeomorphic to Mathlib's `Circle ⊆ ℂ`. -/
def sphOneHomeomorphCircle : Sph 0 ≃ₜ Circle :=
  (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype (p := (· ∈ Metric.sphere 0 1))
    (q := (· ∈ Metric.sphere (0 : ℂ) 1)) fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
        LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.norm_map])

/-- **`S¹` is not contractible.** -/
theorem sphereNotContractible_zero : SphereNotContractible 0 := fun _ =>
  not_contractibleSpace_circle (sphOneHomeomorphCircle.symm.contractibleSpace)

/-- Under the criterion, the degree-one class differs from the base point. -/
theorem sigma_class_ne_one (h : SphereNotContractible n) :
    HomotopyClasses.mk (sigma n) ≠ HomotopyClasses.one := fun h' =>
  h (sigma_class_eq_one_iff.1 h')

/-! ### `S¹`: verified -/

namespace S1

/-- **The degree-one loop of the standard circle is not null** (unconditional). -/
theorem sigma_class_ne_one : HomotopyClasses.mk (sigma 0) ≠ HomotopyClasses.one :=
  ActualSpheres.sigma_class_ne_one sphereNotContractible_zero

theorem not_relStruct₀ : IsEmpty (PtSimplex.RelStruct₀ (sigma 0) RelativeMorphism.const) :=
  ⟨fun ρ => sphereNotContractible_zero (relStruct₀_sigma_iff.1 ⟨ρ⟩)⟩

theorem not_homotopyRel :
    IsEmpty ((q 0).HomotopyRel (ContinuousMap.const _ (south 0)) (boundarySet 1)) :=
  ⟨fun F => sphereNotContractible_zero (homotopyRel_q_iff.1 ⟨F⟩)⟩

theorem not_extends :
    ¬ ∃ τ : Δ[2] ⟶ toSSet.obj (SphT 0), ∂Δ[2].ι ≫ τ = NaturalCoherence.sphere (sigma 0) :=
  fun h => sphereNotContractible_zero (sphere_sigma_extends_iff.1 h)

theorem not_subsingleton :
    ¬ Subsingleton (HomotopyClasses (toSSet.obj (SphT 0)) 1 (pt (south 0))) :=
  fun h => sphereNotContractible_zero (subsingleton_iff.1 h)

end S1

/-! ### `K(S²)`: degree one versus degree zero -/

/-- `S² ⊆ ℝ³`. -/
abbrev Sph2 := Sph 1

namespace S2

/-- The degree-one triangle and the degree-zero (constant) triangle of `Sing S²` have the same
boundary and are distinct (unconditional). -/
theorem degreeOne_ne_degreeZero : sigma 1 ≠ RelativeMorphism.const := sigma_ne_const

/-- **Exact form of the obstruction.** The degree-one and degree-zero classes of
`π₂ (Sing S²)` differ iff `S²` is not contractible. -/
theorem class_ne_iff :
    HomotopyClasses.mk (sigma 1) ≠ HomotopyClasses.one ↔ SphereNotContractible 1 :=
  not_congr sigma_class_eq_one_iff

/-- Under the open criterion, no singular tetrahedron of `S²` relates the degree-one triangle to
the constant one. -/
theorem not_relStruct₀ (h : SphereNotContractible 1) :
    IsEmpty (PtSimplex.RelStruct₀ (sigma 1) RelativeMorphism.const) :=
  ⟨fun ρ => h (relStruct₀_sigma_iff.1 ⟨ρ⟩)⟩

/-- Under the open criterion, the boundary `∂Δ[3] ⟶ Sing S²` with faces
`(sigma 1, const, const, const)` has no filler. -/
theorem not_extends (h : SphereNotContractible 1) :
    ¬ ∃ τ : Δ[3] ⟶ toSSet.obj (SphT 1), ∂Δ[3].ι ≫ τ = NaturalCoherence.sphere (sigma 1) :=
  fun h' => h (sphere_sigma_extends_iff.1 h')

/-- Conversely, if the degree-one triangle were null, `Sing S²` would have trivial classes in
every degree at every vertex (because `S²` would be contractible). -/
theorem all_trivial_of_class_eq_one (h : HomotopyClasses.mk (sigma 1) = HomotopyClasses.one)
    (k : ℕ) (x : (toSSet.obj (SphT 1)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (toSSet.obj (SphT 1)) k x) :=
  subsingleton_of_contractible (sigma_class_eq_one_iff.1 h) k x

end S2

/-! ### `K(S³)`: distinct tetrahedra with the same boundary -/

/-- `S³ ⊆ ℝ⁴`. -/
abbrev Sph3 := Sph 2

namespace S3

/-- Two singular tetrahedra of `S³` with the same (constant) boundary, distinct (unconditional). -/
theorem tetrahedra_ne : (sigma 2).map ≠ (RelativeMorphism.const :
    (toSSet.obj (SphT 2)).PtSimplex 3 (pt (south 2))).map := fun h =>
  sigma_ne_const (RelativeMorphism.ext h)

theorem same_boundary :
    ∂Δ[3].ι ≫ (sigma 2).map = ∂Δ[3].ι ≫ (RelativeMorphism.const :
      (toSSet.obj (SphT 2)).PtSimplex 3 (pt (south 2))).map := by
  rw [(sigma 2).comm, RelativeMorphism.const.comm]

/-- **Relative homotopy obstruction, exact form.** The two tetrahedra are homotopic relative to
`∂Δ³` (Mathlib's `HomotopyRel`, through the quotient map) iff `S³` is contractible. -/
theorem homotopyRel_iff :
    Nonempty ((q 2).HomotopyRel (ContinuousMap.const _ (south 2)) (boundarySet 3)) ↔
      ContractibleSpace Sph3 :=
  homotopyRel_q_iff

theorem class_ne_iff :
    HomotopyClasses.mk (sigma 2) ≠ HomotopyClasses.one ↔ SphereNotContractible 2 :=
  not_congr sigma_class_eq_one_iff

/-- Under the open criterion, the two tetrahedra are not related by a relative homotopy. -/
theorem not_homotopyRel (h : SphereNotContractible 2) :
    IsEmpty ((q 2).HomotopyRel (ContinuousMap.const _ (south 2)) (boundarySet 3)) :=
  ⟨fun F => h (homotopyRel_q_iff.1 ⟨F⟩)⟩

theorem not_relStruct₀ (h : SphereNotContractible 2) :
    IsEmpty (PtSimplex.RelStruct₀ (sigma 2) RelativeMorphism.const) :=
  ⟨fun ρ => h (relStruct₀_sigma_iff.1 ⟨ρ⟩)⟩

end S3

end ActualSpheres

end NaturalCoherence
