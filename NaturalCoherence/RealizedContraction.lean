import NaturalCoherence.QuasiCoreKan
import NaturalCoherence.Obstruction
import AutomaticCoherence.OrderedPrismRealization
import AutomaticCoherence.Compat.NNSimplexBridge

/-!
# Contractible Kan complexes have contractible realizations

This file closes the *topological* contractibility step for a contractible Kan complex `C`
(`IsContractibleKan C`: `C ⟶ *` has the right lifting property against all monomorphisms),
directly, without a Whitehead theorem and without any statement about `Sing |C|`.

## Main results

* `isContractibleKan_ihom`: `Fun(B, W)` is a contractible Kan complex when `W` is.
* `simpliciallyContractible_of_isContractibleKan`: a contractible Kan complex has a simplicial
  contraction, i.e. a simplicial homotopy `C ⊗ Δ[1] ⟶ C` from `𝟙 C` to a constant map
  (`SimpliciallyContractible`, `HomotopyDiagonal.lean`). Proof: `Fun(C, C)` is again a
  contractible Kan complex, so `vtx (𝟙 C)` and `vtx (const x)` are joined by an edge, and an
  edge of the mapping complex *is* a homotopy (`homotopyOfEdge`).
* `realizeCylinder X : C(I × |X|, |X ⊗ Δ[1]|)`: the geometric cylinder comparison, glued by chart
  descent (`RealizationChartMap.descend`) from the repository's geometric prisms
  `standardPrism n : C(I × Δⁿ, |N(Fin (n+1) × Fin 2)|)` (`OrderedPrismChamberGluing.lean`),
  pushed along the simplicial maps `N(Fin (n+1) × Fin 2) ⟶ X ⊗ Δ[1]` of the simplices of `X`.
  Its ends are the realized inclusions `|ι₀|`, `|ι₁|` (`realizeCylinder_zero`,
  `realizeCylinder_one`). No product-preservation property of realization is used: only the
  weak-topology descent along characteristic maps.
* `contractibleSpace_toTop_of_simpliciallyContractible`: a simplicial contraction realizes to a
  topological contraction, so `|X|` is a `ContractibleSpace` (for Mathlib's realization
  `SSet.toTop`, transported along `nnToTopIso`).
* `contractibleSpace_toTop_of_isContractibleKan`: `IsContractibleKan C → ContractibleSpace |C|`.
* `core_comp_realization_contractibleSpace`: for a quasicategory `X` with empty or contractible
  mapping spaces and the residual special outer horns of dimension `≥ 3`
  (`CoreOuterHornsFill X`, equivalently `KanComplex (core X)` by `kanComplex_core_iff`), the
  realization `|C|` of the simplicial component `C = Comp x` of every vertex of the core is a
  `ContractibleSpace`; `core_comp_realization_contractibleSpace_four` takes the current residual
  `CoreOuterHornsFillFour X` (dimension `3` is proved upstream); unconditionally for nerves of
  preorders (`nerve_core_comp_realization_contractibleSpace`).

## Exact scope

The application is about the realization of the *simplicial* component `Comp x` of `core X`.
It does not identify `|Comp x|` with a path component of `|core X|` (that topological component
correspondence is not proved here). The only hypotheses beyond the quasicategory are
`CoreOuterHornsFill X` (equivalently `CoreOuterHornsFillFour X`) and
`EmptyOrContractibleMaps X`; the general results `contractibleSpace_toTop_of_isContractibleKan`
and `contractibleSpace_toTop_of_simpliciallyContractible` assume no horn filling at all.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite
open scoped unitInterval

universe u

namespace NaturalCoherence

namespace RealizedContraction

open HomotopyDiagonal SSet.OrderedPrismMass SimplexCategory

/-! ### Contractible Kan complexes are simplicially contractible -/

/-- `Fun(B, Δ[0])` is terminal. -/
noncomputable def isTerminal_ihom_pt (B : SSet.{u}) : IsTerminal ((ihom B).obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom (fun Y => curry (toPt _)) (fun Y f => by
    rw [← curry_uncurry f]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The mapping complex `Fun(B, W)` into a contractible Kan complex is a contractible Kan
complex. -/
theorem isContractibleKan_ihom (B : SSet.{u}) {W : SSet.{u}} (hW : IsContractibleKan W) :
    IsContractibleKan ((ihom B).obj W) := by
  have e : terminal.from ((ihom B).obj W) =
      (ihom B).map (toPt W) ≫ ((isTerminal_ihom_pt B).uniqueUpToIso terminalIsTerminal).hom :=
    terminal.hom_ext _ _
  unfold IsContractibleKan
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (ihom_map_toPt_rlp B hW)
    (MorphismProperty.rlp_of_isIso _ _)

/-- **A contractible Kan complex is simplicially contractible**: there is a vertex `x` and a
simplicial homotopy `C ⊗ Δ[1] ⟶ C` from `𝟙 C` to `const x`. -/
theorem simpliciallyContractible_of_isContractibleKan {C : SSet.{u}} (hC : IsContractibleKan C) :
    SimpliciallyContractible C := by
  have := hC.kanComplex
  obtain ⟨x₀⟩ := hC.nonempty
  have hF := isContractibleKan_ihom C hC
  have := hF.kanComplex
  obtain ⟨-, hsub, -⟩ := (isContractibleKan_iff_homotopicallyTrivial.1 hF)
  let x : C _⦋0⦌ := SSet.yonedaEquiv x₀
  refine ⟨x, ⟨homotopyOfEdge (nonempty_edge_of_π₀_eq (Subsingleton.elim _ _)).some⟩⟩

/-! ### The geometric cylinder comparison `I × |X| ⟶ |X ⊗ Δ[1]|` -/

/-- The ordered nerve of `Fin (n+1)` maps to `Δ[n]` (a `k`-simplex is a monotone map). -/
def ordToStd (n : ℕ) : orderedNerve.{u} (Fin (n+1)) ⟶ Δ[n] where
  app _ := ↾fun p => stdSimplex.objEquiv.symm (Hom.mk p.down)
  naturality _ _ _ := rfl

/-- First and second projection of the ordered product. -/
def fstOrd (n : ℕ) : (Fin (n+1) × Fin 2) →o Fin (n+1) := ⟨Prod.fst, fun _ _ h => h.1⟩
def sndOrd (n : ℕ) : (Fin (n+1) × Fin 2) →o Fin 2 := ⟨Prod.snd, fun _ _ h => h.2⟩

/-- The simplicial prism of an `n`-simplex `x` of `X`: `N(Fin (n+1) × Fin 2) ⟶ X ⊗ Δ[1]`. -/
noncomputable def prismToTensor {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    orderedNerve.{u} (Fin (n+1) × Fin 2) ⟶ X ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (orderedNerveMap (fstOrd n) ≫ ordToStd n ≫ SSet.yonedaEquiv.symm x)
    (orderedNerveMap (sndOrd n) ≫ ordToStd 1)

lemma prismToTensor_map {X : SSet.{u}} {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌) :
    prismToTensor (X.map f.op x) =
      orderedNerveMap (ordinalProduct f.toOrderHom) ≫ prismToTensor x := by
  apply CartesianMonoidalCategory.hom_ext
  · have hy : SSet.yonedaEquiv.symm (X.map f.op x) =
        SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm x :=
      uliftYonedaEquiv_symm_map f.op x
    simp only [prismToTensor, Category.assoc, hy]
    simp only [← Category.assoc]
    congr 1
  · simp only [prismToTensor, lift_snd, Category.assoc]
    rfl

/-- Geometric charts of the cylinder comparison. -/
noncomputable def cylinderCharts (X : SSet.{u}) :
    RealizationChartMap X C(I, SSet.nnToTop.obj (X ⊗ Δ[1])) where
  chart a x := (((SSet.nnToTop.map (prismToTensor (n := a.len) x)).hom.comp
    (standardPrism.{u} a.len)).comp ⟨Prod.swap, continuous_swap⟩).curry
  agree := by
    intro a b f x z
    induction a using SimplexCategory.rec
    induction b using SimplexCategory.rec
    apply ContinuousMap.ext
    intro t
    change SSet.nnToTop.map (prismToTensor (X.map f.op x)) (standardPrism.{u} _ (t, z)) =
      SSet.nnToTop.map (prismToTensor x) (standardPrism.{u} _ (t, toTopMap f z))
    rw [prismToTensor_map, Functor.map_comp]
    change SSet.nnToTop.map (prismToTensor x)
      (SSet.nnToTop.map (orderedNerveMap.{u} (ordinalProduct f.toOrderHom))
        (standardPrism.{u} _ (t, z))) = _
    rw [standardPrism_natural]
    rfl

/-- **The geometric cylinder comparison** `I × |X| ⟶ |X ⊗ Δ[1]|`. -/
noncomputable def realizeCylinder (X : SSet.{u}) :
    C(I × SSet.nnToTop.obj X, SSet.nnToTop.obj (X ⊗ Δ[1])) :=
  (cylinderCharts X).descend.uncurry.comp ⟨Prod.swap, continuous_swap⟩

theorem realizeCylinder_chart (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) (w : (mk n).toTopObj)
    (t : I) :
    realizeCylinder X (t, X.characteristicMapAt _ x w) =
      SSet.nnToTop.map (prismToTensor x) (standardPrism.{u} n (t, w)) := by
  change ((cylinderCharts X).descend (X.characteristicMapAt _ x w)) t = _
  rw [RealizationChartMap.descend_characteristic]
  rfl

lemma prismToTensor_endLabel_zero {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    (prismToTensor x).app _ (endLabel n 0) = (ι₀ : X ⟶ X ⊗ Δ[1]).app _ x := by
  refine Prod.ext ?_ ?_
  · change X.map (𝟙 ⦋n⦌).op x = x
    rw [op_id, FunctorToTypes.map_id_apply]
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    rfl

lemma prismToTensor_endLabel_one {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    (prismToTensor x).app _ (endLabel n 1) = (ι₁ : X ⟶ X ⊗ Δ[1]).app _ x := by
  refine Prod.ext ?_ ?_
  · change X.map (𝟙 ⦋n⦌).op x = x
    rw [op_id, FunctorToTypes.map_id_apply]
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    rfl

theorem realizeCylinder_zero (X : SSet.{u}) (z : SSet.nnToTop.obj X) :
    realizeCylinder X (0, z) = SSet.nnToTop.map ι₀ z := by
  obtain ⟨n, x, w, rfl⟩ := X.exists_characteristic_preimage z
  have := standardPrism_end.{u} (n := n) 0 w
  simp only [↓reduceIte] at this
  rw [realizeCylinder_chart, this, characteristicMapAt_map, characteristicMapAt_map,
    prismToTensor_endLabel_zero]

theorem realizeCylinder_one (X : SSet.{u}) (z : SSet.nnToTop.obj X) :
    realizeCylinder X (1, z) = SSet.nnToTop.map ι₁ z := by
  obtain ⟨n, x, w, rfl⟩ := X.exists_characteristic_preimage z
  have := standardPrism_end.{u} (n := n) 1 w
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at this
  rw [realizeCylinder_chart, this, characteristicMapAt_map, characteristicMapAt_map,
    prismToTensor_endLabel_one]

/-! ### Realizing a simplicial contraction -/

/-- The realization of `Δ[0]` is a single point. -/
noncomputable def nnToTopPtHomeo :
    SSet.nnToTop.obj (Δ[0] : SSet.{u}) ≃ₜ SimplexCategory.nnToTop.{u}.obj ⦋0⦌ :=
  TopCat.homeoOfIso (SSet.nnToTopSimplex.app ⦋0⦌)

instance subsingleton_nnToTop_pt : Subsingleton (SSet.nnToTop.obj (Δ[0] : SSet.{u})) :=
  ⟨fun _ _ => nnToTopPtHomeo.injective
    (Subsingleton.elim (α := ULift.{u} ⦋0⦌.toTopObj) _ _)⟩

instance nonempty_nnToTop_pt : Nonempty (SSet.nnToTop.obj (Δ[0] : SSet.{u})) :=
  ⟨nnToTopPtHomeo.symm (ULift.up (default : ⦋0⦌.toTopObj))⟩

/-- **A simplicial homotopy realizes to a topological homotopy**: for `H : f ≃ g` with
`f g : X ⟶ Y`, the composite `I × |X| ⟶ |X ⊗ Δ[1]| ⟶ |Y|` goes from `|f|` to `|g|`. -/
noncomputable def realizeHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    ContinuousMap.Homotopy (SSet.nnToTop.map f).hom (SSet.nnToTop.map g).hom where
  toContinuousMap := (SSet.nnToTop.map H.h).hom.comp (realizeCylinder X)
  map_zero_left z := by
    change SSet.nnToTop.map H.h (realizeCylinder X (0, z)) = SSet.nnToTop.map f z
    rw [realizeCylinder_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, H.h₀]
  map_one_left z := by
    change SSet.nnToTop.map H.h (realizeCylinder X (1, z)) = SSet.nnToTop.map g z
    rw [realizeCylinder_one, ← ConcreteCategory.comp_apply, ← Functor.map_comp, H.h₁]

/-- **A simplicially contractible simplicial set has a contractible (`ℝ≥0`-model)
realization.** -/
theorem contractibleSpace_nnToTop_of_simpliciallyContractible {X : SSet.{u}}
    (hX : SimpliciallyContractible X) : ContractibleSpace (SSet.nnToTop.obj X) := by
  obtain ⟨x, ⟨H⟩⟩ := hX
  rw [contractible_iff_id_nullhomotopic]
  let y : Δ[0] ⟶ X := SSet.yonedaEquiv.symm x
  obtain ⟨z₀⟩ : Nonempty (SSet.nnToTop.obj (Δ[0] : SSet.{u})) := inferInstance
  refine ⟨SSet.nnToTop.map y z₀, ?_⟩
  have hid : (SSet.nnToTop.map (𝟙 X)).hom = ContinuousMap.id _ := by
    ext z
    rw [CategoryTheory.Functor.map_id]
    rfl
  have hc : (SSet.nnToTop.map (const x : X ⟶ X)).hom =
      ContinuousMap.const _ (SSet.nnToTop.map y z₀) := by
    ext z
    rw [const_eq_toPt_comp, Functor.map_comp]
    change SSet.nnToTop.map y (SSet.nnToTop.map (toPt X) z) = _
    rw [Subsingleton.elim (SSet.nnToTop.map (toPt X) z) z₀]
    rfl
  rw [← hid, ← hc]
  exact ⟨realizeHomotopy H⟩

/-- **A simplicially contractible simplicial set has a contractible geometric realization**
(Mathlib's `SSet.toTop`). -/
theorem contractibleSpace_toTop_of_simpliciallyContractible {X : SSet.{u}}
    (hX : SimpliciallyContractible X) : ContractibleSpace (SSet.toTop.obj X) := by
  have := contractibleSpace_nnToTop_of_simpliciallyContractible hX
  exact (TopCat.homeoOfIso (SSet.nnToTopIso.app X)).symm.contractibleSpace

/-- **Contractible Kan complexes have contractible realizations.** If `C ⟶ *` has the right
lifting property against all monomorphisms, then `|C|` is a `ContractibleSpace`. -/
theorem contractibleSpace_toTop_of_isContractibleKan {C : SSet.{u}} (hC : IsContractibleKan C) :
    ContractibleSpace (SSet.toTop.obj C) :=
  contractibleSpace_toTop_of_simpliciallyContractible
    (simpliciallyContractible_of_isContractibleKan hC)

/-! ### Application to the components of the core -/

section Core

open NaturalCoherence.QuasiCore

variable {X : SSet.{u}} [X.Quasicategory]

/-- **Realized core components are contractible spaces.** For a quasicategory `X` with empty or
contractible mapping spaces and the residual special outer horns of dimension `≥ 3`
(`CoreOuterHornsFill X`, equivalently `KanComplex (core X)`), the geometric realization `|C|` of
the simplicial component `C = Comp x` of every vertex `x` of the core is contractible. -/
theorem core_comp_realization_contractibleSpace (hres : CoreOuterHornsFill X)
    (h : EmptyOrContractibleMaps X) (x : (core X : SSet.{u}) _⦋0⦌) :
    ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  contractibleSpace_toTop_of_isContractibleKan (core_comp_isContractibleKan hres h x)

/-- The same conclusion under the current residual `CoreOuterHornsFillFour X` (special outer
horns of dimension `≥ 4`; dimension `3` is proved, `coreOuterHornsFill_iff_four`). -/
theorem core_comp_realization_contractibleSpace_four (hres : CoreOuterHornsFillFour X)
    (h : EmptyOrContractibleMaps X) (x : (core X : SSet.{u}) _⦋0⦌) :
    ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  core_comp_realization_contractibleSpace (coreOuterHornsFill_iff_four.2 hres) h x

omit [X.Quasicategory] in
/-- The same conclusion with the residual hypothesis replaced by `KanComplex (core X)`. -/
theorem core_comp_realization_contractibleSpace_of_kanComplex [KanComplex (core X : SSet.{u})]
    (h : EmptyOrContractibleMaps X) (x : (core X : SSet.{u}) _⦋0⦌) :
    ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  contractibleSpace_toTop_of_isContractibleKan
    (isContractibleKan_comp (core_emptyOrContractibleMaps h) x)

/-- **Unconditional instance.** For any preorder `P` (not necessarily antisymmetric), the
realization of every component of the core of `nerve P` is a contractible space (the residual is
proved for nerves, `nerve_coreOuterHornsFill`). -/
theorem nerve_core_comp_realization_contractibleSpace {P : Type u} [Preorder P]
    (x : (core (nerve P) : SSet.{u}) _⦋0⦌) :
    ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  core_comp_realization_contractibleSpace nerve_coreOuterHornsFill
    (nerve_emptyOrContractibleMaps P) x

end Core

end RealizedContraction

end NaturalCoherence
