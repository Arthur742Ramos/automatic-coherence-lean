import NaturalCoherence.BasedSubcomplex
import AutomaticCoherence.SingularKan
import AutomaticCoherence.Compat.NNSimplexBridge
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometric instances: singular complexes of the empty space, contractible spaces and `S⁰`

All models here are Mathlib's singular simplicial sets `TopCat.toSSet.obj T` of actual
topological spaces (no algebraic `K(A, n)` substitutes).

* `kanComplex_toSSet`: the singular complex of every space is a Kan complex. This uses the
  repository's `TopCat.singular_kan` (for the `ℝ≥0`-model `TopCat.nnToSSet`) transported along
  `TopCat.nnToSSetIso : nnToSSet ≅ toSSet`; Mathlib itself still lists this as a TODO.
* `basedSingular T t₀`: the **based-vertex singular subcomplex** `S(T, t₀)` (simplices whose
  vertices are all at `t₀`); `basedSingular_kanComplex`, it has one vertex, and
  `basedSingular_homotopyClassesEquiv` identifies its `πₙ` (underlying pointed sets, `n ≥ 1`)
  with those of `Sing T` at `t₀`.
* Empty space: `Sing ∅` has no vertex, so no `e : Sing ∅ ⟶ (Sing ∅)^(Sing ∅)` is surjective on
  components (`not_surjective_empty`), although the mapping complex `(Sing ∅)^(Sing ∅)` is
  nonempty and in fact simplicially contractible (`simpliciallyContractible_ihom_of_isEmpty`,
  valid for every source without vertices). Step 1 of the diagonal theorem is sharp here.
  Conversely `Fun(A, Sing ∅)` has no vertex when `A` has one (`isEmpty_ihom_empty`).
* Contractible spaces: for `ContractibleSpace T`, `Sing T` is simplicially contractible
  (`simpliciallyContractible_toSSet`, via Mathlib's `TopCat.Homotopy.toSSet`), so the
  constant-map map `Sing T ⟶ (Sing T)^(Sing T)` is surjective on components. Instances: the
  unit interval (`interval_exists_surjective`) and `ℝ` (`real_exists_surjective`).
* The `0`-sphere `S⁰ = {x : ℝ | ‖x‖ = 1}`: `Sing S⁰` has two distinct components
  (`sphereZero_components_ne`, from the intermediate value theorem and Mathlib's
  `TopCat.zerothHomotopyEquiv`), hence **no** simplicial map `Sing S⁰ ⟶ (Sing S⁰)^(Sing S⁰)` is
  surjective on components (`sphereZero_not_surjective`) and `Sing S⁰` is not simplicially
  contractible.

Not covered (missing infrastructure in the pinned Mathlib): non-contractibility of `Sing Sⁿ`
for `n ≥ 1` (needs `πₙ Sⁿ ≠ 0`, or at least `π₁ S¹ ≠ 0`, compared with simplicial homotopy
classes), the comparison of simplicial `πₙ (Sing T)` with topological homotopy groups, and the
maximal Kan subcomplex/core constructions.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory TopCat

universe u

noncomputable section

namespace NaturalCoherence

namespace Geometric

open HomotopyDiagonal Based

/-! ### Kan property of singular complexes -/

open modelCategoryQuillen in
lemma kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [KanComplex X] : KanComplex Y :=
  HomotopicalAlgebra.isFibrant_of_fibration e.inv

/-- The singular complex of every topological space is a Kan complex. -/
instance kanComplex_toSSet (T : TopCat.{u}) : KanComplex (toSSet.obj T) := by
  have := TopCat.singular_kan T
  exact kanComplex_of_iso (TopCat.nnToSSetIso.app T)

/-! ### The based-vertex singular subcomplex -/

/-- The vertex of `Sing T` at a point. -/
noncomputable def pt {T : TopCat.{u}} (t₀ : T) : (toSSet.obj T) _⦋0⦌ := toSSetObj₀Equiv.symm t₀

/-- **The based-vertex singular subcomplex** `S(T, t₀)`. -/
noncomputable def basedSingular (T : TopCat.{u}) (t₀ : T) : SSet.{u} :=
  (basedSubcomplex (pt t₀) : SSet.{u})

instance basedSingular_kanComplex (T : TopCat.{u}) (t₀ : T) : KanComplex (basedSingular T t₀) :=
  basedSubcomplex_kanComplex (pt t₀)

instance (T : TopCat.{u}) (t₀ : T) : Unique ((basedSingular T t₀) _⦋0⦌) :=
  basedSubcomplex_vertex_unique (pt t₀)

/-- `πₙ (S(T, t₀)) ≃ πₙ (Sing T, t₀)` for `n ≥ 1` (underlying pointed sets). -/
noncomputable def basedSingular_homotopyClassesEquiv (T : TopCat.{u}) (t₀ : T) (n : ℕ) :
    HomotopyClasses (basedSingular T t₀) (n + 1) (basePt (pt t₀)) ≃
      HomotopyClasses (toSSet.obj T) (n + 1) (pt t₀) :=
  homotopyClassesEquiv (pt t₀) n

/-! ### Empty sources and the empty space -/

section Empty

variable {A : SSet.{u}}

lemma isEmpty_obj_of_isEmpty [IsEmpty (A _⦋0⦌)] (m : SimplexCategoryᵒᵖ) : IsEmpty (A.obj m) :=
  ⟨fun a => IsEmpty.false (A.map (SimplexCategory.const ⦋0⦌ m.unop 0).op a)⟩

/-- The map out of a simplicial set without vertices. -/
def fromEmpty [IsEmpty (A _⦋0⦌)] (Z : SSet.{u}) : A ⟶ Z where
  app m := ↾fun a => ((isEmpty_obj_of_isEmpty m).false a).elim
  naturality m _ _ := by
    ext a
    exact ((isEmpty_obj_of_isEmpty m).false a).elim

lemma hom_ext_of_isEmpty {B Z : SSet.{u}} (h : ∀ m, IsEmpty (B.obj m)) (f g : B ⟶ Z) : f = g := by
  ext m b
  exact ((h m).false b).elim

instance subsingleton_ihom_obj [IsEmpty (A _⦋0⦌)] (Z : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Subsingleton (((ihom A).obj Z).obj m) := by
  constructor
  intro s t
  induction m using Opposite.rec with | op m =>
  apply yonedaEquiv.symm.injective
  apply uncurry_injective
  apply hom_ext_of_isEmpty
  intro k
  exact ⟨fun p => (isEmpty_obj_of_isEmpty k).false p.1⟩

/-- **Mapping complexes out of a simplicial set without vertices are simplicially
contractible** (one simplex in each degree). -/
theorem simpliciallyContractible_ihom_of_isEmpty [IsEmpty (A _⦋0⦌)] (Z : SSet.{u}) :
    SimpliciallyContractible ((ihom A).obj Z) :=
  ⟨vtx (fromEmpty Z), ⟨mkHomotopy (fst _ _) (SSet.ι₀_fst _) (by
    rw [SSet.ι₁_fst]
    ext m s
    exact Subsingleton.elim _ _)⟩⟩

/-- The singular complex of the empty space has no vertex. -/
instance isEmpty_toSSet_empty : IsEmpty ((toSSet.obj (TopCat.of PEmpty.{u + 1})) _⦋0⦌) :=
  ⟨fun x => (toSSetObj₀Equiv x).elim⟩

/-- `Fun(A, Sing ∅)` has no vertex as soon as `A` has one. -/
lemma isEmpty_ihom_empty (a : A _⦋0⦌) :
    IsEmpty (((ihom A).obj (toSSet.obj (TopCat.of PEmpty.{u + 1}))) _⦋0⦌) :=
  ⟨fun v => IsEmpty.false ((ev v).app _ a)⟩

/-- **Empty space.** No map `Sing ∅ ⟶ (Sing ∅)^(Sing ∅)` is surjective on components, although
the mapping complex is nonempty (indeed simplicially contractible). -/
theorem not_surjective_empty
    (e : toSSet.obj (TopCat.of PEmpty.{u + 1}) ⟶
      (ihom (toSSet.obj (TopCat.of PEmpty.{u + 1}))).obj (toSSet.obj (TopCat.of PEmpty))) :
    ¬ Function.Surjective (mapπ₀ e) := fun he =>
  IsEmpty.false (nonempty_of_surjective e he).some

end Empty

/-! ### Contractible spaces -/

/-- The singular complex of a contractible space is simplicially contractible. -/
theorem simpliciallyContractible_toSSet (T : TopCat.{u}) [ContractibleSpace T] :
    SimpliciallyContractible (toSSet.obj T) := by
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic T
  refine ⟨pt y, ⟨?_⟩⟩
  have K := TopCat.Homotopy.toSSet (f := 𝟙 T) (g := TopCat.const y) H
  rwa [CategoryTheory.Functor.map_id, toSSet_map_const] at K

/-- For a contractible space, the constant-map map of `Sing T` is surjective on components. -/
theorem exists_surjective_of_contractibleSpace (T : TopCat.{u}) [ContractibleSpace T] :
    ∃ e : toSSet.obj T ⟶ (ihom (toSSet.obj T)).obj (toSSet.obj T),
      Function.Surjective (mapπ₀ e) :=
  ⟨_, surjective_constMap (simpliciallyContractible_toSSet T)⟩

instance : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The interval: `Sing [0, 1]` admits a component-surjective map to its mapping complex. -/
theorem interval_exists_surjective :
    ∃ e : toSSet.obj (TopCat.of unitInterval) ⟶
      (ihom (toSSet.obj (TopCat.of unitInterval))).obj (toSSet.obj (TopCat.of unitInterval)),
      Function.Surjective (mapπ₀ e) :=
  exists_surjective_of_contractibleSpace (TopCat.of unitInterval)

/-- The real line: `Sing ℝ` admits a component-surjective map to its mapping complex. -/
theorem real_exists_surjective :
    ∃ e : toSSet.obj (TopCat.of ℝ) ⟶ (ihom (toSSet.obj (TopCat.of ℝ))).obj (toSSet.obj (TopCat.of ℝ)),
      Function.Surjective (mapπ₀ e) :=
  exists_surjective_of_contractibleSpace (TopCat.of ℝ)

/-! ### The `0`-sphere -/

/-- The `0`-sphere `{x : ℝ | ‖x‖ = 1}`. -/
abbrev S0 : TopCat.{0} := TopCat.of (Metric.sphere (0 : ℝ) 1)

/-- The north pole `1`. -/
def north : S0 := ⟨1, by simp⟩

/-- The south pole `-1`. -/
def south : S0 := ⟨-1, by simp⟩

/-- The two points of `S⁰` are not joined by a path (intermediate value theorem). -/
lemma not_joined_south_north : ¬ Joined south north := by
  rintro ⟨γ⟩
  have hc : Continuous fun t => ((γ t : Metric.sphere (0 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp γ.continuous
  have h0 : (0 : ℝ) ∈ Set.Icc ((γ 0 : ℝ)) ((γ 1 : ℝ)) := by
    rw [γ.source, γ.target]
    simp [south, north]
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc h0
  have := (γ t).2
  rw [mem_sphere_zero_iff_norm] at this
  simp only at ht
  rw [ht, norm_zero] at this
  exact zero_ne_one this

/-- `Sing S⁰` has two distinct components. -/
theorem sphereZero_components_ne :
    π₀.mk (pt south) ≠ π₀.mk (pt north) := by
  intro h
  have := congrArg zerothHomotopyEquiv.symm h
  rw [zerothHomotopyEquiv_symm_mk, zerothHomotopyEquiv_symm_mk, pt, pt,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact not_joined_south_north (Quotient.exact this)

/-- **The `0`-sphere.** No simplicial map `Sing S⁰ ⟶ (Sing S⁰)^(Sing S⁰)` is surjective on
components. -/
theorem sphereZero_not_surjective (e : toSSet.obj S0 ⟶ (ihom (toSSet.obj S0)).obj (toSSet.obj S0)) :
    ¬ Function.Surjective (mapπ₀ e) := fun he =>
  sphereZero_components_ne (@Subsingleton.elim _ (subsingleton_π₀_of_surjective e he) _ _)

/-- `Sing S⁰` is not simplicially contractible. -/
theorem sphereZero_not_contractible : ¬ SimpliciallyContractible (toSSet.obj S0) := fun h =>
  sphereZero_not_surjective _ (surjective_constMap h)

end Geometric

end NaturalCoherence

end
