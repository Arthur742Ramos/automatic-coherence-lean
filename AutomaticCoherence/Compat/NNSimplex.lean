/-
Portions copyright (c) 2021 Adam Topaz and (c) 2023 Johan Commelin.
Adapted from Mathlib (`Mathlib/AlgebraicTopology/TopologicalSimplex.lean` and
`Mathlib/AlgebraicTopology/SingularSet.lean` at commit
f897ebcf72cd16f89ab4577d0c826cd14afaafc7), released under the Apache 2.0
licence. Original authors: Johan Commelin, Adam Topaz, Kim Morrison.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Category.TopCat.ULift
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The `ℝ≥0`-coordinate model of topological simplices, singular sets and realization

The formalization was originally developed against a version of Mathlib in which the
topological `n`-simplex was the subspace `{ f : Fin (n+1) → ℝ≥0 // ∑ i, f i = 1 }`.
Current Mathlib uses `StdSimplex ℝ (Fin (n+1))` instead. This file reproduces the
earlier definitions verbatim (under `nn`-prefixed names where the current Mathlib
name is taken):

* `SimplexCategory.toTopObj`, `SimplexCategory.toTopMap`;
* `SimplexCategory.nnToTop₀`, `SimplexCategory.nnToTop` (the cosimplicial space);
* `TopCat.nnToSSet` (singular simplicial set), `SSet.nnToTop` (geometric realization)
  and the adjunction `nnSSetTopAdj`.

They are mathematically the same objects as Mathlib's `SimplexCategory.toTop`,
`TopCat.toSSet`, `SSet.toTop` and `sSetTopAdj`; the comparison is made explicit in
`AutomaticCoherence.Compat.NNSimplexBridge`, which is what allows the final theorem to
be stated purely in terms of current Mathlib.
-/

@[expose] public section

universe u

noncomputable section

namespace SimplexCategory

open Simplicial NNReal CategoryTheory

/-- The topological simplex associated to `x : SimplexCategory`, as the subspace
of `ℝ≥0`-valued functions on the vertices summing to one. -/
def toTopObj (x : SimplexCategory) := { f : ToType x → ℝ≥0 | ∑ i, f i = 1 }

instance (x : SimplexCategory) : CoeFun x.toTopObj fun _ => ToType x → ℝ≥0 :=
  ⟨fun f => (f : ToType x → ℝ≥0)⟩

@[ext]
theorem toTopObj.ext {x : SimplexCategory} (f g : x.toTopObj) :
    (f : ToType x → ℝ≥0) = g → f = g :=
  Subtype.ext

@[simp]
lemma toTopObj_zero_apply_zero (f : ⦋0⦌.toTopObj) : f 0 = 1 := by
  simpa [toType_apply] using show ∑ _, _ = _ from f.2

lemma toTopObj_one_add_eq_one (f : ⦋1⦌.toTopObj) : f 0 + f 1 = 1 := by
  simpa [toType_apply, Finset.sum] using show ∑ _, _ = _ from f.2

lemma toTopObj_one_coe_add_coe_eq_one (f : ⦋1⦌.toTopObj) : (f 0 : ℝ) + f 1 = 1 := by
  norm_cast
  rw [toTopObj_one_add_eq_one]

instance (x : SimplexCategory) : Nonempty x.toTopObj :=
  ⟨⟨Pi.single 0 1, (show ∑ _, _ = _ by simp)⟩⟩

instance : Unique ⦋0⦌.toTopObj :=
  ⟨⟨1, show ∑ _, _ = _ by simp [toType_apply]⟩, fun f ↦ by ext i; fin_cases i; simp⟩

open unitInterval in
/-- The one-dimensional topological simplex is homeomorphic to the unit interval. -/
def toTopObjOneHomeo : ⦋1⦌.toTopObj ≃ₜ I where
  toFun f := ⟨f 0, (f 0).2, toTopObj_one_coe_add_coe_eq_one f ▸ le_add_of_nonneg_right (f 1).2⟩
  invFun x := ⟨![toNNReal x, toNNReal (σ x)],
    show ∑ _, _ = _ by ext; simp [toType_apply, Finset.sum]⟩
  left_inv f := by ext i; fin_cases i <;> simp [← toTopObj_one_coe_add_coe_eq_one f]
  right_inv x := by simp
  continuous_toFun := .subtype_mk (continuous_subtype_val.comp
    ((continuous_apply _).comp continuous_subtype_val)) _
  continuous_invFun := .subtype_mk (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop) _

open unitInterval in
instance (x : SimplexCategory) : PathConnectedSpace x.toTopObj := by
  refine ⟨inferInstance, ?_⟩
  intro f g
  dsimp [toTopObj, toType_apply] at f g ⊢
  refine ⟨⟨fun j ↦ ⟨toNNReal (symm j) • f.1 + toNNReal j • g.1, ?_⟩, ?_⟩, ?_, ?_⟩
  · have hf : ∑ i, f.1 i = 1 := f.2
    have hg : ∑ i, g.1 i = 1 := g.2
    show ∑ i, (toNNReal (σ j) • f.1 + toNNReal j • g.1) i = 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hf, hg, mul_one]
    ext; simp
  · fun_prop
  · ext; simp
  · ext; simp

open Classical in
/-- A morphism in `SimplexCategory` induces a map on the associated topological spaces. -/
def toTopMap {x y : SimplexCategory} (f : x ⟶ y) (g : x.toTopObj) : y.toTopObj :=
  ⟨fun i => ∑ j ∈ Finset.univ.filter (f · = i), g j, by
    simp only [toTopObj, Set.mem_ofPred]
    rw [← Finset.sum_biUnion]
    · have hg : ∑ i : ToType x, g i = 1 := g.2
      convert hg
      simp [Finset.eq_univ_iff_forall]
    · convert Set.pairwiseDisjoint_filter _ _ _⟩

open Classical in
@[simp]
theorem coe_toTopMap {x y : SimplexCategory} (f : x ⟶ y) (g : x.toTopObj) (i : ToType y) :
    toTopMap f g i = ∑ j ∈ Finset.univ.filter (f · = i), g j :=
  rfl

@[continuity, fun_prop]
theorem continuous_toTopMap {x y : SimplexCategory} (f : x ⟶ y) : Continuous (toTopMap f) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  dsimp only [coe_toTopMap]
  exact continuous_finsetSum _ (fun j _ => (continuous_apply _).comp continuous_subtype_val)

/-- The functor `SimplexCategory ⥤ TopCat.{0}` associating the `ℝ≥0`-coordinate
topological `n`-simplex to `⦋n⦌ : SimplexCategory`. -/
@[simps obj map]
def nnToTop₀ : SimplexCategory ⥤ TopCat.{0} where
  obj x := TopCat.of x.toTopObj
  map f := TopCat.ofHom ⟨toTopMap f, by fun_prop⟩
  map_id := by
    classical
    intro Δ
    ext f
    simp [Finset.sum_filter]
  map_comp := fun f g => by
    classical
    ext h : 3
    dsimp
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr
      · exact Finset.ext (fun j => ⟨fun hj => by simpa using hj, fun hj => by simpa using hj⟩)
      · tauto
    · apply Set.pairwiseDisjoint_filter

/-- The functor `SimplexCategory ⥤ TopCat.{u}` associating the `ℝ≥0`-coordinate
topological `n`-simplex to `⦋n⦌ : SimplexCategory`. -/
@[simps! obj map, pp_with_univ]
def nnToTop : SimplexCategory ⥤ TopCat.{u} :=
  nnToTop₀ ⋙ TopCat.uliftFunctor

end SimplexCategory

open CategoryTheory

/-- The singular simplicial set of a topological space, built from the
`ℝ≥0`-coordinate simplices. -/
noncomputable def TopCat.nnToSSet : TopCat.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} SimplexCategory.nnToTop.{u}

/-- If `X : TopCat.{u}` and `n : SimplexCategoryᵒᵖ`, then `(nnToSSet.obj X).obj n`
identifies to the type of continuous maps from `n.unop.toTopObj` to `X`. -/
def TopCat.nnToSSetObjEquiv (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (nnToSSet.obj X).obj n ≃ C(n.unop.toTopObj, X) :=
  Equiv.ulift.{0}.trans (ConcreteCategory.homEquiv.trans
    (Homeomorph.ulift.continuousMapCongr (.refl _)))

/-- Geometric realization: the left Kan extension of `SimplexCategory.nnToTop` along
the Yoneda embedding. -/
noncomputable def SSet.nnToTop : SSet.{u} ⥤ TopCat.{u} :=
  stdSimplex.{u}.leftKanExtension SimplexCategory.nnToTop.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Geometric realization is left adjoint to the singular simplicial set. -/
noncomputable def nnSSetTopAdj : SSet.nnToTop.{u} ⊣ TopCat.nnToSSet.{u} :=
  Presheaf.uliftYonedaAdjunction
    (SSet.stdSimplex.{u}.leftKanExtension SimplexCategory.nnToTop.{u})
    (SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.nnToTop.{u})

/-- The geometric realization of the representable simplicial sets agree
with the topological simplices. -/
noncomputable def SSet.nnToTopSimplex :
    SSet.stdSimplex.{u} ⋙ SSet.nnToTop.{u} ≅ SimplexCategory.nnToTop.{u} :=
  Presheaf.isExtensionAlongULiftYoneda _

set_option backward.isDefEq.respectTransparency false in
instance : SSet.nnToTop.{u}.IsLeftKanExtension SSet.nnToTopSimplex.inv :=
  inferInstanceAs (Functor.IsLeftKanExtension _
    (SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.nnToTop.{u}))

instance : SSet.nnToTop.{u}.IsLeftAdjoint := nnSSetTopAdj.isLeftAdjoint
instance : TopCat.nnToSSet.{u}.IsRightAdjoint := nnSSetTopAdj.isRightAdjoint

end
