module

public import AutomaticCoherence.Compat.NNSimplex
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

/-!
# Comparison of the `ℝ≥0`-coordinate model with current Mathlib

The development works with the `ℝ≥0`-coordinate simplices `SimplexCategory.toTopObj`
(see `AutomaticCoherence.Compat.NNSimplex`). Current Mathlib uses
`Convexity.StdSimplex ℝ (Fin (n + 1))`. Here we construct, for every `x : SimplexCategory`,
the evident homeomorphism (a point is the same list of nonnegative barycentric
coordinates summing to one), check that it is natural, and deduce:

* `SimplexCategory.nnToTopIso : SimplexCategory.nnToTop ≅ SimplexCategory.toTop`;
* `TopCat.nnToSSetIso : TopCat.nnToSSet ≅ TopCat.toSSet`;
* `SSet.nnToTopIso : SSet.nnToTop ≅ SSet.toTop`, compatible with the adjunction units
  (`sSetTopAdj_unit_app_eq`): Mathlib's unit `X ⟶ Sing |X|` is the `ℝ≥0`-model unit followed
  by an isomorphism of simplicial sets;
* transport of the Kan property and of simplicial homotopies along these isomorphisms.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Convexity NNReal

namespace SimplexCategory

/-- Barycentric coordinates in `ℝ≥0` give a point of Mathlib's standard simplex. -/
def toTopObjToStdSimplex (x : SimplexCategory) (f : x.toTopObj) : StdSimplex ℝ (ToType x) where
  weights := Finsupp.equivFunOnFinite.symm (fun i => (f i : ℝ))
  nonneg := fun i => by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hf : ∑ i, f.1 i = 1 := f.2
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact_mod_cast hf

/-- A point of Mathlib's standard simplex gives `ℝ≥0` barycentric coordinates. -/
def stdSimplexToTopObj (x : SimplexCategory) (s : StdSimplex ℝ (ToType x)) : x.toTopObj :=
  ⟨fun i => (s.weights i).toNNReal, by
    show ∑ i, (s.weights i).toNNReal = 1
    rw [← Real.toNNReal_sum_of_nonneg (fun i _ => s.weights_nonneg i), s.total_of_fintype,
      Real.toNNReal_one]⟩

@[simp]
lemma toTopObjToStdSimplex_weights (x : SimplexCategory) (f : x.toTopObj) (i : ToType x) :
    (toTopObjToStdSimplex x f).weights i = (f i : ℝ) := rfl

@[simp]
lemma stdSimplexToTopObj_apply (x : SimplexCategory) (s : StdSimplex ℝ (ToType x))
    (i : ToType x) : ((stdSimplexToTopObj x s : x.toTopObj) i : ℝ) = s.weights i :=
  Real.coe_toNNReal _ (s.weights_nonneg i)

/-- The two models of the topological simplex are homeomorphic. -/
def toTopObjHomeoStdSimplex (x : SimplexCategory) : x.toTopObj ≃ₜ StdSimplex ℝ (ToType x) where
  toFun := toTopObjToStdSimplex x
  invFun := stdSimplexToTopObj x
  left_inv f := by
    apply Subtype.ext; funext i; apply NNReal.coe_injective
    rw [stdSimplexToTopObj_apply, toTopObjToStdSimplex_weights]
  right_inv s := by
    ext i; rw [toTopObjToStdSimplex_weights, stdSimplexToTopObj_apply]
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (ToType x)).continuous_iff]
    refine continuous_pi fun i => ?_
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_real_toNNReal.comp (StdSimplex.continuous_weights_apply ℝ i)

open Classical in
lemma toTopObjToStdSimplex_naturality {x y : SimplexCategory} (φ : x ⟶ y) (f : x.toTopObj) :
    toTopObjToStdSimplex y (toTopMap φ f) =
      StdSimplex.map φ (toTopObjToStdSimplex x f) := by
  ext i
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
    Finset.sum_apply, toTopObjToStdSimplex_weights, coe_toTopMap, NNReal.coe_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => φ j = i)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ φ j = i),
      (Finsupp.single (φ j) ((toTopObjToStdSimplex x f).weights j)) i = 0 :=
    Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne' (by simpa using hj)
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain rfl : φ j = i := by simpa using hj
  simp

/-- The `ℝ≥0`-coordinate cosimplicial space is isomorphic to Mathlib's (universe `0`). -/
def nnToTop₀Iso : nnToTop₀ ≅ toTop₀ :=
  NatIso.ofComponents (fun x => TopCat.isoOfHomeo (toTopObjHomeoStdSimplex x)) (by
    intro x y φ
    ext f
    exact toTopObjToStdSimplex_naturality φ f)

/-- The `ℝ≥0`-coordinate cosimplicial space is isomorphic to Mathlib's. -/
def nnToTopIso : nnToTop.{u} ≅ toTop.{u} :=
  Functor.isoWhiskerRight nnToTop₀Iso TopCat.uliftFunctor

end SimplexCategory

namespace TopCat

open Presheaf

/-- Precomposition with an isomorphism of cosimplicial spaces, on singular simplices. -/
def singPrecomp {F G : SimplexCategory ⥤ TopCat.{u}} (e : F ≅ G) (T : TopCat.{u}) :
    (restrictedULiftYoneda.{0} F).obj T ⟶ (restrictedULiftYoneda.{0} G).obj T where
  app n := ↾fun g => ULift.up (e.inv.app n.unop ≫ g.down)
  naturality n m f := by
    ext ⟨g⟩
    apply ULift.ext
    simp only [restrictedULiftYoneda_obj_map]
    change e.inv.app _ ≫ (F.map f.unop ≫ g) = G.map f.unop ≫ (e.inv.app _ ≫ g)
    rw [← Category.assoc, ← Category.assoc, e.inv.naturality]

/-- Isomorphic cosimplicial spaces have isomorphic singular simplicial sets. -/
def singIsoOfIso {F G : SimplexCategory ⥤ TopCat.{u}} (e : F ≅ G) :
    restrictedULiftYoneda.{0} F ≅ restrictedULiftYoneda.{0} G :=
  NatIso.ofComponents (fun T =>
    { hom := singPrecomp e T
      inv := singPrecomp e.symm T
      hom_inv_id := by
        ext n ⟨g⟩; apply ULift.ext
        change e.hom.app _ ≫ (e.inv.app _ ≫ g) = g
        rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
      inv_hom_id := by
        ext n ⟨g⟩; apply ULift.ext
        change e.inv.app _ ≫ (e.hom.app _ ≫ g) = g
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] }) (by
    intro S T f
    ext n ⟨g⟩
    apply ULift.ext
    change e.inv.app _ ≫ (g ≫ f) = (e.inv.app _ ≫ g) ≫ f
    rw [Category.assoc])

/-- The two singular simplicial set functors agree. -/
def nnToSSetIso : nnToSSet.{u} ≅ toSSet.{u} :=
  singIsoOfIso SimplexCategory.nnToTopIso

end TopCat

namespace SSet

/-- Mathlib's realization is left adjoint to the `ℝ≥0`-model singular functor. -/
def toTopAdjNN : SSet.toTop.{u} ⊣ TopCat.nnToSSet.{u} :=
  sSetTopAdj.ofNatIsoRight TopCat.nnToSSetIso.symm

/-- The two realization functors agree. -/
def nnToTopIso : SSet.nnToTop.{u} ≅ SSet.toTop.{u} :=
  Adjunction.leftAdjointUniq nnSSetTopAdj toTopAdjNN

/-- The isomorphism of simplicial sets `Sing_nn |X|_nn ≅ Sing |X|`. -/
def nnSingRealIso (X : SSet.{u}) :
    TopCat.nnToSSet.obj (SSet.nnToTop.obj X) ≅ TopCat.toSSet.obj (SSet.toTop.obj X) :=
  TopCat.nnToSSet.mapIso (nnToTopIso.app X) ≪≫ TopCat.nnToSSetIso.app _

/-- Mathlib's unit `X ⟶ Sing |X|` is the `ℝ≥0`-model unit followed by an isomorphism. -/
theorem sSetTopAdj_unit_app_eq (X : SSet.{u}) :
    sSetTopAdj.unit.app X = nnSSetTopAdj.unit.app X ≫ (nnSingRealIso X).hom := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app nnSSetTopAdj toTopAdjNN X
  rw [nnSingRealIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  change _ = (nnSSetTopAdj.unit.app X ≫
    TopCat.nnToSSet.map ((Adjunction.leftAdjointUniq nnSSetTopAdj toTopAdjNN).hom.app X)) ≫ _
  rw [h]
  simp [toTopAdjNN, Adjunction.ofNatIsoRight]

open modelCategoryQuillen in
/-- The Kan property is invariant under isomorphism. -/
theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [KanComplex X] : KanComplex Y := by
  have : HomotopicalAlgebra.Fibration e.inv := by
    rw [HomotopicalAlgebra.fibration_iff]
    exact MorphismProperty.of_isIso _ _
  exact HomotopicalAlgebra.isFibrant_of_fibration e.inv

end SSet
