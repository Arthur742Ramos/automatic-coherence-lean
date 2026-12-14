import NaturalCoherence.FixedDim
import NaturalCoherence.BasedSubcomplex
import NaturalCoherence.CircleCover
import NaturalCoherence.SphereNonContractible
import NaturalCoherence.PosetCore
import NaturalCoherence.GeometricExamples
import AutomaticCoherence.MainTheorem
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# The core of a simplicial set with empty or contractible mapping spaces

Mathlib (pinned) has `Quasicategory`, inner fibrations, the homotopy category, `Edge.InvStruct`
(edges invertible up to `2`-simplices) and pointed simplices `PtSimplex` with `RelStruct`, but
**no mapping spaces, no core and no Joyal theorem** (the core of a quasicategory is Kan). This
file supplies the first two and proves the conditional theorem without the third.

## Definitions

* `shiftHom`, `Dec X`: the left cone `[n] ↦ [n + 1]` on `SimplexCategory` and the décalage
  `(Dec X)_n = X_{n+1}`.
* `LMap X x y` (**left mapping space** `Hom^L_X(x, y)`): the subcomplex of `Dec X` of
  `(n + 1)`-simplices with vertex `0` at `x` and `0`-th face the constant simplex at `y`.
  `lmapZeroEquivEdge`: its vertices are the edges `x → y`. `lmapMap`: functoriality.
* `IsInvEdge e := Nonempty (Edge.InvStruct (Edge.mk' e))` and `core X`: the subcomplex of
  simplices **all of whose edges are invertible**. Neither that it is a Kan complex (Joyal's
  theorem, for a quasicategory) nor that it is maximal among Kan subcomplexes is proved here;
  Kan-ness is used only where it is an explicit `[KanComplex (core X)]` hypothesis, and
  maximality is never used.
* `EmptyOrContractible W := IsEmpty (W _⦋0⦌) ∨ IsContractibleKan W` and
  `EmptyOrContractibleMaps X := ∀ x y, EmptyOrContractible (LMap X x y)`: the hypothesis.
  Contractibility of a mapping space is in its Kan-complex form `IsContractibleKan` (Kan, and
  every sphere bounds). That `Hom^L_X(x, y)` is Kan for a quasicategory is not proved here, so the
  Kan condition is part of the hypothesis.

## Results

* **Theorem A** (`core_lmap_full`, `core_emptyOrContractibleMaps`): a simplex of
  `Hom^L_X(x, y)` comes from `Hom^L_{core X}(x, y)` as soon as its vertices (edges `x → y`) are
  invertible (`mem_core_of_vEdge`): the inclusion `Hom^L_{core X}(x, y) ⟶ Hom^L_X(x, y)` is a
  full monomorphism, onto the full subcomplex on the invertible vertices (nothing is claimed
  about components). Full monomorphisms inherit sphere filling
  (`allSpheresFill_of_full`), so the hypothesis passes from `X` to `core X`.
* **Theorem B** (`relStruct₀_of_lmap`, `homotopyClasses_subsingleton_of_lmap`): a pointed
  `(n + 1)`-simplex of any simplicial set `K` at `x` is an `n`-simplex of `Hom^L_K(x, x)` with
  constant boundary (`ptLMap`); a filler of its pointed sphere in the mapping space is a
  `PtSimplex.RelStruct₀` to the constant simplex in `K`. So a contractible `Hom^L_K(x, x)` kills
  all positive homotopy classes at `x`. No Kan hypothesis.
* **Main theorem** (`core_homotopyClasses_subsingleton`): under the hypothesis the core has
  trivial positive homotopy classes at every vertex, in every degree (singleton sets of pointed
  classes; no Kan hypothesis). With an explicit Kan hypothesis: `core_spheres_extend` (assuming
  `[KanComplex (core X)]`, i.e. Joyal's theorem as a hypothesis: every sphere of dimension `≥ 1`
  in the core bounds); for any Kan `K`, `π₀_eq_iff_lmap_nonempty` (components are the classes of
  edges) and `isContractibleKan_of_connected` (a connected Kan complex satisfying the hypothesis
  is contractible in the Kan sense `IsContractibleKan`, i.e. every sphere bounds; topological
  contractibility of a realization is not claimed).
* **Comparison sets** (`LPath2`, `LPath3`, `Comparison`, `comparison_unique`,
  `core_comparison_unique`): `2`-cells between parallel edges with the native `Path2`/`Path3`
  boundary conventions; for a contractible mapping space the comparison set is a singleton.
* **Realization** (`realization_spheres_extend`, `realization_homotopyClasses_subsingleton`,
  `realization_nullRel`, `core_realization_nullRel`): for a **Kan** complex `K` (for the core:
  assuming `[KanComplex (core X)]`), through the main theorem
  `realizationUnit_isHomotopyEquivalence`, every sphere of `Sing |K|` of the same dimension
  bounds, and every continuous `Δⁿ⁺¹ → |K|` with boundary at a point is null-homotopic relative
  to the boundary (`SingularRelHomotopy.homotopyClasses_mk_eq_one_iff`). This is vanishing of
  relative-simplex homotopy at every point, not topological contractibility of components.
* **Conditional sphere incompatibility** (`not_retract_sphere`, `core_not_retract_sphere`):
  a simplicial set with contractible endomorphism mapping space at the relevant vertex does not
  retract onto `Sing Sⁿ⁺¹` (uses the unconditional `sigma_class_ne_one'` of section 36).
* **Examples and precision**: `disc_emptyOrContractibleMaps`, `nerve_emptyOrContractibleMaps`
  (any preorder), `mem_core_nerve_iff` (core of a preorder nerve = pairwise-equivalent chains),
  `sphere_not_emptyOrContractibleMaps`, `based_sphere_antisymmetric_not_hypothesis` (one vertex,
  hence an antisymmetric homotopy preorder, yet the hypothesis and the conclusion fail).

## Not proved (exact gaps)

* Joyal's theorem `KanComplex (core X)` for a quasicategory `X` (special outer horns), and the
  fact that `Hom^L_X(x, y)` is a Kan complex. The latter is why the hypothesis is stated with
  `IsContractibleKan` rather than a Kan-free notion of weak contractibility.
* Comparison of `Hom^L` with `Hom^R` or with the fibre of `Fun(Δ[1], X) ⟶ X × X`.
* Topological contractibility of the components of `|core X|`: the realized statement is the
  vanishing of relative-simplex homotopy at every point; Whitehead's theorem for CW complexes is
  not in the pinned Mathlib.
-/

open CategoryTheory Simplicial SSet Opposite

universe u

namespace NaturalCoherence.QuasiCore

section

/-- Left cone on a map of `SimplexCategory`: `0 ↦ 0`, `i + 1 ↦ f i + 1`. -/
def shiftHom {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i => Fin.cases 0 (fun j => (f.toOrderHom j).succ) i, by
      intro i j hij
      induction i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j =>
          simp only [Fin.cases_succ, Fin.succ_le_succ_iff]
          exact f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij)⟩

@[simp] lemma shiftHom_zero {a b : SimplexCategory} (f : a ⟶ b) :
    (shiftHom f).toOrderHom 0 = 0 := rfl

@[simp] lemma shiftHom_succ {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (a.len + 1)) :
    (shiftHom f).toOrderHom j.succ = (f.toOrderHom j).succ := rfl

/-- The left-cone functor `[n] ↦ [n + 1]`. -/
def shiftFunctor : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map f := shiftHom f
  map_id a := by
    ext i; induction i using Fin.cases <;> rfl
  map_comp f g := by
    ext i; induction i using Fin.cases <;> rfl

lemma shiftHom_id (a : SimplexCategory) : shiftHom (𝟙 a) = 𝟙 _ := shiftFunctor.map_id a

lemma shiftHom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    shiftHom (f ≫ g) = shiftHom f ≫ shiftHom g := shiftFunctor.map_comp f g

/-- The décalage: `(Dec X)_n = X_{n+1}`. -/
def Dec (X : SSet.{u}) : SSet.{u} where
  obj m := X.obj (op ⦋m.unop.len + 1⦌)
  map g := X.map (shiftHom g.unop).op
  map_id m := by
    change X.map (shiftHom (𝟙 m.unop)).op = _
    rw [shiftHom_id]; exact X.map_id _
  map_comp f g := by
    change X.map (shiftHom (g.unop ≫ f.unop)).op = _
    rw [shiftHom_comp, op_comp, X.map_comp]

lemma const_shift {a b : SimplexCategory} (f : a ⟶ b) :
    SimplexCategory.const ⦋0⦌ ⦋a.len + 1⦌ 0 ≫ shiftHom f = SimplexCategory.const ⦋0⦌ _ 0 := by
  ext i; fin_cases i; rfl

lemma δ_shift {a b : SimplexCategory} (f : a ⟶ b) :
    SimplexCategory.δ (n := a.len) 0 ≫ shiftHom f = f ≫ SimplexCategory.δ 0 := by
  ext i; rfl

lemma mapmap (X : SSet.{u}) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (z : X.obj (op c)) :
    X.map f.op (X.map g.op z) = X.map (f ≫ g).op z := by
  rw [op_comp, Functor.map_comp_apply]

lemma lmap_mem_aux (X : SSet.{u}) (x y : X _⦋0⦌) {a b : SimplexCategory} (f : a ⟶ b)
    (z : X.obj (op ⦋b.len + 1⦌))
    (h0 : X.map (SimplexCategory.const ⦋0⦌ ⦋b.len + 1⦌ 0).op z = x)
    (h1 : X.map (SimplexCategory.δ (n := b.len) 0).op z = X.map (SimplexCategory.const b ⦋0⦌ 0).op y) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋a.len + 1⦌ 0).op (X.map (shiftHom f).op z) = x ∧
      X.map (SimplexCategory.δ (n := a.len) 0).op (X.map (shiftHom f).op z) =
        X.map (SimplexCategory.const a ⦋0⦌ 0).op y := by
  constructor
  · rw [mapmap, const_shift, h0]
  · rw [mapmap, δ_shift, ← mapmap, h1, mapmap]
    rfl

/-- The left mapping space `Hom^L_X(x, y)`: `n`-simplices are `(n+1)`-simplices of `X` with
vertex `0` at `x` and `0`-th face the constant `n`-simplex at `y`. -/
def LMapSub (X : SSet.{u}) (x y : X _⦋0⦌) : (Dec X).Subcomplex where
  obj m := {z | X.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ 0).op (z : X _⦋m.unop.len + 1⦌) = x ∧
      X.map (SimplexCategory.δ (n := m.unop.len) 0).op (z : X _⦋m.unop.len + 1⦌) =
        X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op y}
  map {_ _} g z hz := lmap_mem_aux X x y g.unop z hz.1 hz.2

/-- The left mapping space as a simplicial set. -/
abbrev LMap (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} := (LMapSub X x y).toSSet

end

section

variable {X : SSet.{u}}

/-- An edge is *invertible* if it has an inverse up to `2`-simplices (Mathlib's `InvStruct`). -/
def IsInvEdge (e : X _⦋1⦌) : Prop := Nonempty (Edge.InvStruct (Edge.mk' e))

lemma isInvEdge_σ (v : X _⦋0⦌) : IsInvEdge (X.σ 0 v) := by
  have h1 : X.δ 1 (X.σ 0 v) = v := (Edge.id v).src_eq
  have h0 : X.δ 0 (X.σ 0 v) = v := (Edge.id v).tgt_eq
  exact ⟨(Edge.InvStruct.invStructId v).ofEq rfl⟩

/-- The constant edges `X.map (const ⦋1⦌ ⦋0⦌ 0).op v` are invertible. -/
lemma isInvEdge_const (v : X _⦋0⦌) :
    IsInvEdge (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) := by
  have : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
    ext i; fin_cases i <;> rfl
  rw [this]
  exact isInvEdge_σ v

variable (X) in
/-- The **core** of `X`: simplices all of whose edges are invertible. That it is a Kan complex
for a quasicategory (Joyal), or maximal among Kan subcomplexes, is *not* proved here; Kan-ness
appears only as an explicit hypothesis and maximality is never used. -/
def core : X.Subcomplex where
  obj m := {s | ∀ g : ⦋1⦌ ⟶ m.unop, IsInvEdge (X.map g.op s)}
  map {m m'} f s hs g := by
    have := hs (g ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at this

lemma mem_core_iff {n : ℕ} (s : X _⦋n⦌) :
    s ∈ (core X).obj (op ⦋n⦌) ↔ ∀ g : ⦋1⦌ ⟶ ⦋n⦌, IsInvEdge (X.map g.op s) := Iff.rfl

/-- Every vertex lies in the core. -/
lemma vertex_mem_core (v : X _⦋0⦌) : v ∈ (core X).obj (op ⦋0⦌) := by
  intro g
  have : g = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [this]
  exact isInvEdge_const v


/-- The `k`-th "vertex edge" `0 → k + 1` of an `(m + 1)`-simplex. -/
abbrev vEdge {m : ℕ} (z : X _⦋m + 1⦌) (k : Fin (m + 1)) : X _⦋1⦌ :=
  X.map (shiftHom (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)).op z

/-- **Edges of a mapping-space simplex.** If the `0`-th face of `z` is constant at a vertex
and all vertex edges `0 → k + 1` lie in the core, then `z` lies in the core. -/
lemma mem_core_of_vEdge {m : ℕ} (z : X _⦋m + 1⦌) (y : X _⦋0⦌)
    (hd : X.map (SimplexCategory.δ (n := m) 0).op z = X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op y)
    (he : ∀ k, vEdge z k ∈ (core X).obj (op ⦋1⦌)) : z ∈ (core X).obj (op ⦋m + 1⦌) := by
  intro g
  by_cases hg : g.toOrderHom 0 = 0
  · let k : Fin (m + 1) := if h : g.toOrderHom 1 = 0 then 0 else (g.toOrderHom 1).pred h
    let h' : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
      ⟨fun i => if g.toOrderHom i = 0 then 0 else 1, by
        intro i j hij
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact Fin.zero_le _
        · exfalso; apply h1
          exact le_antisymm (h2 ▸ g.toOrderHom.monotone hij) (Fin.zero_le _)
        · exact le_rfl⟩
    have hh1 : h'.toOrderHom 1 = if g.toOrderHom 1 = 0 then 0 else 1 := rfl
    have key : ∀ i, g.toOrderHom i =
        (shiftHom (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)).toOrderHom (h'.toOrderHom i) := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · have hh0 : h'.toOrderHom 0 = 0 := by
          change (if g.toOrderHom 0 = 0 then 0 else 1 : Fin 2) = 0
          rw [if_pos hg]
        rw [hh0]; exact hg
      · by_cases h1 : g.toOrderHom 1 = 0
        · rw [hh1, if_pos h1]; exact h1
        · rw [hh1, if_neg h1]
          change _ = (shiftHom _).toOrderHom (Fin.succ 0)
          rw [shiftHom_succ]
          simp [k, h1]
    have e : g = h' ≫ shiftHom (SimplexCategory.const ⦋0⦌ ⦋m⦌ k) := by
      ext i; exact congrArg Fin.val (key i)
    rw [e, op_comp, Functor.map_comp_apply]
    exact he k h'
  · have hne : ∀ i, g.toOrderHom i ≠ 0 := fun i h => hg (le_antisymm
        (h ▸ g.toOrderHom.monotone (Fin.zero_le i)) (Fin.zero_le _))
    let g' : ⦋1⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom
      ⟨fun i => (g.toOrderHom i).pred (hne i), by
        intro i j hij
        exact (Fin.pred_le_pred_iff).2 (g.toOrderHom.monotone hij)⟩
    have e : g = g' ≫ SimplexCategory.δ 0 := by
      ext i
      simp only [g', SimplexCategory.δ]
      change _ = ((g.toOrderHom i).pred (hne i) : ℕ) + 1
      rw [Fin.val_pred]
      have : (g.toOrderHom i : ℕ) ≠ 0 := fun h => hne i (Fin.ext h)
      omega
    rw [e, op_comp, Functor.map_comp_apply, hd, mapmap]
    have : g' ≫ SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
      ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [this]
    exact isInvEdge_const y


/-- Every boundary sphere extends (the combinatorial form of a contractible Kan complex). -/
def AllSpheresFill (W : SSet.{u}) : Prop :=
  ∀ (m : ℕ) (b : (∂Δ[m] : SSet.{u}) ⟶ W), ∃ σ : Δ[m] ⟶ W, ∂Δ[m].ι ≫ σ = b

/-- The vertex `k` of `Δ[m + 1]`, as a vertex of the boundary. -/
def bdVertex (m : ℕ) (k : Fin (m + 2)) : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k), by
    rw [boundary_obj_eq_univ 0 (m + 1)]; trivial⟩

/-- **Full monomorphisms inherit sphere filling.** If `φ : A ⟶ B` is a monomorphism, every
simplex of `B` whose vertices come from `A` comes from `A`, `B` fills all spheres and `A` has a
vertex, then `A` fills all spheres. -/
theorem allSpheresFill_of_full {A B : SSet.{u}} (φ : A ⟶ B) [Mono φ]
    (hfull : ∀ (m : ℕ) (s : B _⦋m + 1⦌),
      (∀ k : Fin (m + 2), ∃ a, φ.app _ a = B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k).op s) →
        ∃ a, φ.app _ a = s)
    (hB : AllSpheresFill B) (hA : Nonempty (A _⦋0⦌)) : AllSpheresFill A := by
  intro m b
  cases m with
  | zero => obtain ⟨a⟩ := hA; exact ⟨yonedaEquiv.symm a, boundary.hom_ext₀⟩
  | succ m =>
    obtain ⟨σ, hσ⟩ := hB (m + 1) (b ≫ φ)
    obtain ⟨a, ha⟩ := hfull m (yonedaEquiv σ) (fun k => ⟨b.app _ (bdVertex m k), by
      have h1 := congrArg (fun f => f.app (op ⦋0⦌) (bdVertex m k)) hσ
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
      rw [← h1]
      change σ.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k)) = _
      rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]⟩)
    refine ⟨yonedaEquiv.symm a, ?_⟩
    rw [← cancel_mono φ, Category.assoc, yonedaEquiv_symm_comp, ha, Equiv.symm_apply_apply, hσ]


/-- Functoriality of the décalage. -/
def decMap {X Y : SSet.{u}} (φ : X ⟶ Y) : Dec X ⟶ Dec Y where
  app m := φ.app (op ⦋m.unop.len + 1⦌)
  naturality _ _ g := φ.naturality (shiftHom g.unop).op

lemma decMap_app {X Y : SSet.{u}} (φ : X ⟶ Y) {m : SimplexCategoryᵒᵖ} (z : (Dec X).obj m) :
    (decMap φ).app m z = φ.app (op ⦋m.unop.len + 1⦌) z := rfl

lemma lmapMap_aux {X Y : SSet.{u}} (φ : X ⟶ Y) (x y : X _⦋0⦌) (b : SimplexCategory)
    (z : X.obj (op ⦋b.len + 1⦌))
    (h0 : X.map (SimplexCategory.const ⦋0⦌ ⦋b.len + 1⦌ 0).op z = x)
    (h1 : X.map (SimplexCategory.δ (n := b.len) 0).op z = X.map (SimplexCategory.const b ⦋0⦌ 0).op y) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋b.len + 1⦌ 0).op (φ.app _ z) = φ.app _ x ∧
      Y.map (SimplexCategory.δ (n := b.len) 0).op (φ.app _ z) =
        Y.map (SimplexCategory.const b ⦋0⦌ 0).op (φ.app _ y) := by
  refine ⟨?_, ?_⟩
  · rw [← h0]; exact (NatTrans.naturality_apply φ _ z).symm
  · rw [← NatTrans.naturality_apply φ, ← NatTrans.naturality_apply φ, h1]

/-- Functoriality of the left mapping space. -/
def lmapMap {X Y : SSet.{u}} (φ : X ⟶ Y) (x y : X _⦋0⦌) :
    LMap X x y ⟶ LMap Y (φ.app _ x) (φ.app _ y) :=
  Subcomplex.lift ((LMapSub X x y).ι ≫ decMap φ) (by
    rintro m _ ⟨⟨z, hz0, hz1⟩, rfl⟩
    exact lmapMap_aux φ x y m.unop z hz0 hz1)

@[simp] lemma lmapMap_val {X Y : SSet.{u}} (φ : X ⟶ Y) (x y : X _⦋0⦌) {m : SimplexCategoryᵒᵖ}
    (z : (LMap X x y).obj m) :
    ((lmapMap φ x y).app m z).1 = φ.app (op ⦋m.unop.len + 1⦌) z.1 := rfl

lemma lmapMap_mono {X Y : SSet.{u}} (φ : X ⟶ Y) [Mono φ] (x y : X _⦋0⦌) :
    Mono (lmapMap φ x y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [lmapMap_val] at h'
  have hφ : Function.Injective (φ.app (op ⦋m.unop.len + 1⦌)) := by
    rw [← mono_iff_injective]; infer_instance
  exact Subtype.ext (hφ h')

/-- The `0`-simplices of a mapping space are the edges `x → y`. -/
lemma lmap_vertex_val {X : SSet.{u}} {x y : X _⦋0⦌} {m : ℕ} (s : (LMap X x y) _⦋m + 1⦌)
    (k : Fin (m + 2)) :
    ((LMap X x y).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k).op s).1 =
      vEdge (m := m + 1) (s.1 : X _⦋m + 1 + 1⦌) k := rfl

/-- **The core's mapping spaces form the full subcomplex on the invertible vertices.** A simplex
of `Hom^L_X(x, y)` (for `x, y` in the core) comes from `Hom^L_{core X}(x, y)` as soon as its
vertices (edges `x → y`) do, so the inclusion is a full monomorphism. Nothing is claimed about
components. -/
theorem core_lmap_full (x y : (core X : SSet.{u}) _⦋0⦌) (m : ℕ)
    (s : (LMap X x.1 y.1) _⦋m + 1⦌)
    (hs : ∀ k : Fin (m + 2), ∃ a, (lmapMap (core X).ι x y).app _ a =
      (LMap X x.1 y.1).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k).op s) :
    ∃ a, (lmapMap (core X).ι x y).app _ a = s := by
  have hcore : s.1 ∈ (core X).obj (op ⦋m + 1 + 1⦌) := by
    refine mem_core_of_vEdge (m := m + 1) (s.1 : X _⦋m + 1 + 1⦌) y.1 s.2.2 (fun k => ?_)
    obtain ⟨a, ha⟩ := hs k
    have := congrArg Subtype.val ha
    rw [lmap_vertex_val] at this
    rw [← this]
    exact a.1.2
  refine ⟨⟨⟨s.1, hcore⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext s.2.1
  · exact Subtype.ext s.2.2

end

section

open NaturalCoherence NaturalCoherence.Based

variable {K : SSet.{u}}

lemma shiftHom_δ {n : ℕ} (j : Fin (n + 2)) :
    shiftHom (SimplexCategory.δ (n := n) j) = SimplexCategory.δ j.succ := by
  ext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((j.succAbove i).succ : ℕ) = (j.succ.succAbove i.succ : ℕ)
    rw [Fin.succ_succAbove_succ]

lemma yonedaEquiv_symm_const_eq {n : ℕ} (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) = (const x : Δ[n] ⟶ K) :=
  SSet.yonedaEquiv.symm_apply_eq.2 rfl

lemma toZero_eq {a : SimplexCategory} (f g : a ⟶ ⦋0⦌) : f = g := by
  ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

lemma map_const_zero_zero (x : K _⦋0⦌) :
    K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
  rw [toZero_eq (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, K.map_id]; rfl

/-- The base vertex of `Hom^L_K(x, x)`: the degenerate edge at `x`. -/
def baseEdge (x : K _⦋0⦌) : (LMap K x x) _⦋0⦌ :=
  ⟨(K.σ 0 x : K _⦋0 + 1⦌), by
    refine ⟨?_, ?_⟩
    · change K.map _ (K.map _ x) = x
      rw [mapmap]
      rw [toZero_eq (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0 ≫ SimplexCategory.σ 0)
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)]
      exact map_const_zero_zero x
    · change K.map _ (K.map _ x) = _
      rw [mapmap, toZero_eq (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0)]⟩

/-- The constant simplex of `Hom^L_K(x, x)` at the base vertex is the constant simplex of `K`. -/
lemma const_baseEdge_val {n : ℕ} (x : K _⦋0⦌) :
    ((LMap K x x).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (baseEdge x)).1 =
      K.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op x := by
  change K.map _ (K.map _ x) = _
  rw [mapmap, toZero_eq (_ ≫ SimplexCategory.σ 0)]

/-- A pointed `(n + 1)`-simplex of `K` at `x` is an `n`-simplex of `Hom^L_K(x, x)`. -/
def ptToLMap {n : ℕ} {x : K _⦋0⦌} (f : K.PtSimplex (n + 1) x) : (LMap K x x) _⦋n⦌ :=
  ⟨(SSet.yonedaEquiv f.map : K _⦋n + 1⦌), by
    refine ⟨?_, ?_⟩
    · have := allAt_ptSimplex x f (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0))
      rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
      exact this
    · have h := congrArg SSet.yonedaEquiv (PtSimplex.δ_map f 0)
      rw [yonedaEquiv_δ_comp] at h
      exact h⟩

lemma ptToLMap_val {n : ℕ} {x : K _⦋0⦌} (f : K.PtSimplex (n + 1) x) :
    (ptToLMap f).1 = (SSet.yonedaEquiv f.map : K _⦋n + 1⦌) := rfl

/-- The faces of `ptToLMap f` in the mapping space are constant. -/
lemma δ_ptToLMap {n : ℕ} {x : K _⦋0⦌} (f : K.PtSimplex (n + 1 + 1) x) (j : Fin (n + 2)) :
    (LMap K x x).δ j (ptToLMap f) =
      (LMap K x x).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (baseEdge x) := by
  apply Subtype.ext
  rw [const_baseEdge_val]
  change K.map (shiftHom (SimplexCategory.δ j)).op (SSet.yonedaEquiv f.map : K _⦋n + 1 + 1⦌) = _
  rw [shiftHom_δ]
  have h := congrArg SSet.yonedaEquiv (PtSimplex.δ_map f j.succ)
  rw [yonedaEquiv_δ_comp] at h
  exact h

/-- The pointed simplex of the mapping space determined by a pointed simplex of `K`. -/
def ptLMap {x : K _⦋0⦌} (n : ℕ) (f : K.PtSimplex (n + 1) x) :
    (LMap K x x).PtSimplex n (baseEdge x) := by
  cases n with
  | zero => exact { map := SSet.yonedaEquiv.symm (ptToLMap f), comm := boundary.hom_ext₀ }
  | succ n => exact ptSimplexOfδ (SSet.yonedaEquiv.symm (ptToLMap f)) (fun j => by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, δ_ptToLMap, yonedaEquiv_symm_const_eq])

lemma ptLMap_map {x : K _⦋0⦌} (n : ℕ) (f : K.PtSimplex (n + 1) x) :
    (ptLMap n f).map = SSet.yonedaEquiv.symm (ptToLMap f) := by
  cases n <;> rfl

/-- **Positive homotopy from the endomorphism mapping space.** If the pointed sphere of
`ptLMap f` bounds in `Hom^L_K(x, x)`, then `f` is related to the constant simplex. No Kan
hypothesis is used. -/
theorem relStruct₀_of_lmap {n : ℕ} {x : K _⦋0⦌} (f : K.PtSimplex (n + 1) x)
    (ρ : PtSimplex.RelStruct₀ (ptLMap n f) RelativeMorphism.const) :
    Nonempty (PtSimplex.RelStruct₀ (RelativeMorphism.const : K.PtSimplex (n + 1) x) f) := by
  let τ : K _⦋n + 1 + 1⦌ := (SSet.yonedaEquiv ρ.map).1
  have hτ0 : K.δ 0 τ = K.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op x := (SSet.yonedaEquiv ρ.map).2.2
  have hτs : ∀ j : Fin (n + 2), K.δ j.succ τ = ((LMap K x x).δ j (SSet.yonedaEquiv ρ.map)).1 := by
    intro j
    change _ = K.map (shiftHom (SimplexCategory.δ j)).op τ
    rw [shiftHom_δ]; rfl
  have hface : ∀ j : Fin (n + 2), (LMap K x x).δ j (SSet.yonedaEquiv ρ.map) =
      SSet.yonedaEquiv (stdSimplex.δ j ≫ ρ.map) := fun j => (yonedaEquiv_δ_comp j ρ.map).symm
  have hτ1 : K.δ 1 τ = SSet.yonedaEquiv f.map := by
    have := hτs 0
    have e0 : stdSimplex.δ (0 : Fin (n + 2)) ≫ ρ.map = (ptLMap n f).map := ρ.δ_castSucc_map
    rw [hface, e0, ptLMap_map, Equiv.apply_symm_apply] at this
    exact this
  have hτc : ∀ j : Fin (n + 2), j ≠ 0 →
      K.δ j.succ τ = K.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op x := by
    intro j hj
    rw [hτs, hface]
    have : stdSimplex.δ j ≫ ρ.map = const (baseEdge x) := by
      by_cases h1 : j = 1
      · subst h1; exact ρ.δ_succ_map.trans rfl
      · exact ρ.δ_map_of_gt j (by
          rw [Fin.lt_def]
          have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have h1' : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
          simp; omega)
    rw [this]
    exact const_baseEdge_val x
  refine ⟨{
    map := SSet.yonedaEquiv.symm τ
    δ_castSucc_map := ?_
    δ_succ_map := ?_
    δ_map_of_lt := fun j hj => absurd hj (by simp)
    δ_map_of_gt := fun j hj => ?_ }⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, Fin.castSucc_zero, hτ0, yonedaEquiv_symm_const_eq]
    rfl
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, Fin.succ_zero_eq_one, hτ1, Equiv.symm_apply_apply]
  · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hτc j' (by
      rintro rfl; simp at hj), yonedaEquiv_symm_const_eq]

end

section

open NaturalCoherence NaturalCoherence.Based NaturalCoherence.HomotopyDiagonal

variable {X K : SSet.{u}}

lemma allSpheresFill_iff {W : SSet.{u}} : AllSpheresFill W ↔ IsContractibleKan W :=
  isContractibleKan_iff_forall_extends.symm

/-- A mapping space is **empty or contractible in the Kan sense** `IsContractibleKan` (Kan, and
every sphere bounds); no topological contractibility is involved. -/
def EmptyOrContractible (W : SSet.{u}) : Prop := IsEmpty (W _⦋0⦌) ∨ IsContractibleKan W

/-- **The hypothesis.** All left mapping spaces `Hom^L_X(x, y)` are empty or contractible. -/
def EmptyOrContractibleMaps (X : SSet.{u}) : Prop :=
  ∀ x y : X _⦋0⦌, EmptyOrContractible (LMap X x y)

/-- **Theorem A.** The hypothesis passes from `X` to its core. -/
theorem core_emptyOrContractibleMaps (h : EmptyOrContractibleMaps X) :
    EmptyOrContractibleMaps (core X : SSet.{u}) := by
  intro x y
  by_cases hne : Nonempty ((LMap (core X : SSet.{u}) x y) _⦋0⦌)
  · right
    rcases h x.1 y.1 with he | hc
    · exact (he.false ((lmapMap (core X).ι x y).app _ hne.some)).elim
    · have := lmapMap_mono (core X).ι x y
      rw [← allSpheresFill_iff] at hc ⊢
      exact allSpheresFill_of_full (lmapMap (core X).ι x y) (core_lmap_full x y) hc hne
  · left
    exact not_nonempty_iff.1 hne

/-- **Theorem B.** If the endomorphism mapping space at `x` is contractible, every pointed
`(n + 1)`-simplex at `x` is related to the constant one: all positive homotopy classes at `x`
are trivial. No Kan hypothesis on `K`. -/
theorem homotopyClasses_subsingleton_of_lmap {x : K _⦋0⦌} (hx : AllSpheresFill (LMap K x x))
    (n : ℕ) : Subsingleton (HomotopyClasses K (n + 1) x) := by
  have key : ∀ f : K.PtSimplex (n + 1) x, HomotopyClasses.mk f = HomotopyClasses.one := by
    intro f
    obtain ⟨ρ⟩ := (sphere_extends_iff (ptLMap n f)).1 (hx (n + 1) (sphere (ptLMap n f)))
    obtain ⟨τ⟩ := relStruct₀_of_lmap f ρ
    exact (Quot.sound ⟨τ⟩).symm
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  exact (key a).trans (key b).symm

lemma allSpheresFill_lmap_self (h : EmptyOrContractibleMaps K) (x : K _⦋0⦌) :
    AllSpheresFill (LMap K x x) :=
  allSpheresFill_iff.2 ((h x x).resolve_left (fun he => he.false (baseEdge x)))

/-- Positive homotopy classes vanish at every vertex under the hypothesis. -/
theorem homotopyClasses_subsingleton (h : EmptyOrContractibleMaps K) (x : K _⦋0⦌) (n : ℕ) :
    Subsingleton (HomotopyClasses K (n + 1) x) :=
  homotopyClasses_subsingleton_of_lmap (allSpheresFill_lmap_self h x) n

/-- **Main theorem (core, positive homotopy).** For any simplicial set `X` (in particular any
quasicategory) whose mapping spaces are empty or contractible, the core has trivial positive
homotopy classes at every vertex. -/
theorem core_homotopyClasses_subsingleton (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{u}) _⦋0⦌) (n : ℕ) :
    Subsingleton (HomotopyClasses (core X : SSet.{u}) (n + 1) x) :=
  homotopyClasses_subsingleton (core_emptyOrContractibleMaps h) x n

/-! ### Components -/

/-- A vertex of `Hom^L_K(x, y)` is exactly an edge `x → y`. -/
def lmapZeroEquivEdge (x y : K _⦋0⦌) : (LMap K x y) _⦋0⦌ ≃ K.Edge x y where
  toFun e := Edge.mk (e.1 : K _⦋0 + 1⦌)
    (by
      have := e.2.1
      rw [show SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0 = SimplexCategory.δ 1 by
        ext i; fin_cases i; rfl] at this
      exact this)
    (by
      have := e.2.2
      rw [map_const_zero_zero] at this
      exact this)
  invFun e := ⟨(e.edge : K _⦋0 + 1⦌), by
    refine ⟨?_, ?_⟩
    · rw [show SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0 = SimplexCategory.δ 1 by
        ext i; fin_cases i; rfl]
      exact e.src_eq
    · change K.δ 0 e.edge = _
      rw [map_const_zero_zero]; exact e.tgt_eq⟩
  left_inv e := rfl
  right_inv e := rfl

/-- In a Kan complex, two vertices lie in one component iff the mapping space between them is
nonempty. -/
theorem π₀_eq_iff_lmap_nonempty [KanComplex K] (x y : K _⦋0⦌) :
    π₀.mk x = π₀.mk y ↔ Nonempty ((LMap K x y) _⦋0⦌) := by
  constructor
  · intro hxy
    exact ⟨(lmapZeroEquivEdge x y).symm (nonempty_edge_of_π₀_eq hxy).some⟩
  · rintro ⟨e⟩
    exact π₀.sound (lmapZeroEquivEdge x y e)

/-- **Every sphere of dimension `≥ 1` in a Kan core bounds** (the Kan property of the core of a
quasicategory, Joyal's theorem, is a hypothesis here). -/
theorem core_spheres_extend [KanComplex (core X : SSet.{u})] (h : EmptyOrContractibleMaps X)
    (n : ℕ) (b : (∂Δ[n + 2] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ σ : Δ[n + 2] ⟶ (core X : SSet.{u}), ∂Δ[n + 2].ι ≫ σ = b :=
  (forall_extends_iff_subsingleton (n := n + 1)).2
    (fun x => core_homotopyClasses_subsingleton h x n) b

/-- **Connected Kan complexes are contractible (Kan sense).** If a Kan complex `K` satisfying the
hypothesis is connected through edges, it is a contractible Kan complex (`IsContractibleKan`:
every sphere bounds). It applies to a component only once that component is shown to be a Kan
complex satisfying the hypothesis (not done in this file), and to a core only under an explicit
Kan hypothesis. Topological contractibility of `|K|` is not claimed. -/
theorem isContractibleKan_of_connected [KanComplex K] (h : EmptyOrContractibleMaps K)
    (x₀ : K _⦋0⦌) (hconn : ∀ x y : K _⦋0⦌, Nonempty ((LMap K x y) _⦋0⦌)) :
    IsContractibleKan K := by
  rw [isContractibleKan_iff_homotopicallyTrivial]
  refine ⟨⟨x₀⟩, ⟨fun a b => ?_⟩, fun n x => homotopyClasses_subsingleton h x n⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  exact (π₀_eq_iff_lmap_nonempty x y).2 (hconn x y)

/-! ### Comparison sets between parallel edges -/

/-- A comparison `2`-cell between parallel edges `p, q : x → y`: an edge of `Hom^L_K(x, y)`
from `p` to `q`, i.e. a `2`-simplex of `K` with faces `(id_y, q, p)` (the native `Path2`
convention). -/
structure LPath2 {x y : K _⦋0⦌} (p q : (LMap K x y) _⦋0⦌) where
  simplex : (LMap K x y) _⦋1⦌
  face1 : (LMap K x y).δ 1 simplex = p
  face0 : (LMap K x y).δ 0 simplex = q

/-- Two comparison cells are related if a `2`-simplex of the mapping space has faces
`(β, α, s₀ p)` (the native `Path3` convention). -/
def LPath3 {x y : K _⦋0⦌} {p q : (LMap K x y) _⦋0⦌} (α β : LPath2 p q) : Prop :=
  ∃ τ : (LMap K x y) _⦋2⦌, (LMap K x y).δ 0 τ = β.simplex ∧ (LMap K x y).δ 1 τ = α.simplex ∧
    (LMap K x y).δ 2 τ = (LMap K x y).σ 0 p

/-- The comparison set: comparison cells modulo `LPath3`. -/
def Comparison {x y : K _⦋0⦌} (p q : (LMap K x y) _⦋0⦌) : Type u :=
  Quot (fun α β : LPath2 p q => LPath3 α β)

lemma exists_filler_of_faces {W : SSet.{u}} (hW : AllSpheresFill W) {n : ℕ}
    (s : Fin (n + 2) → W _⦋n⦌)
    (hs : boundary.IsCompatible (fun j => SSet.yonedaEquiv.symm (s j))) :
    ∃ τ : W _⦋n + 1⦌, ∀ j, W.δ j τ = s j := by
  obtain ⟨σ, hσ⟩ := hW (n + 1) hs.desc
  refine ⟨SSet.yonedaEquiv σ, fun j => ?_⟩
  rw [← yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, hσ, NaturalCoherence.boundary.IsCompatible.ι_desc,
    Equiv.apply_symm_apply]

/-- **Compatible faces bound in a contractible Kan complex**, with the compatibility stated as the
simplicial identities on the faces (the interface of draft PR #36's `exists_simplex_of_faces`,
here for any universe): in any `W` with `IsContractibleKan W`, every family of `n + 3` faces
`y j` with `δ_{k-1} (y j) = δ_j (y k)` for `j < k` is the boundary of an `(n + 2)`-simplex. -/
theorem exists_simplex_of_faces {W : SSet.{u}} (hW : IsContractibleKan W) {n : ℕ}
    (y : Fin (n + 3) → W _⦋n + 1⦌)
    (hy : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      W.δ (k.pred (Fin.ne_zero_of_lt hjk)) (y j) = W.δ (j.castPred (Fin.ne_last_of_lt hjk)) (y k)) :
    ∃ σ : W _⦋n + 2⦌, ∀ j, W.δ j σ = y j :=
  exists_filler_of_faces (allSpheresFill_iff.2 hW) (n := n + 1) y
    ((NaturalCoherence.boundary.isCompatible_iff _).2 fun j k hjk => by
      simp only [stdSimplex.δ_comp_yonedaEquiv_symm, hy j k hjk])

/-- **Trivial comparison torsor.** If `Hom^L_K(x, y)` is contractible, then between any two
parallel edges `p, q` there is a comparison cell and any two comparison cells are related:
the comparison set is a singleton. -/
theorem comparison_unique {x y : K _⦋0⦌} (hxy : AllSpheresFill (LMap K x y))
    (p q : (LMap K x y) _⦋0⦌) :
    Nonempty (LPath2 p q) ∧ ∀ α β : LPath2 p q, LPath3 α β := by
  refine ⟨?_, fun α β => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_filler_of_faces hxy (n := 0) ![q, p] trivial
    exact ⟨⟨τ, hτ 1, hτ 0⟩⟩
  · obtain ⟨τ, hτ⟩ := exists_filler_of_faces hxy (n := 1)
      ![β.simplex, α.simplex, (LMap K x y).σ 0 p] (by
        rw [boundary.isCompatible_iff]
        intro j k hjk
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
        congr 1
        fin_cases j <;> fin_cases k <;> simp at hjk <;> simp
        · rw [α.face0, β.face0]
        · rw [β.face1]
          exact (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (LMap K x y) (i := 0)) p).symm
        · rw [α.face1]
          exact (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (LMap K x y) (i := 0)) p).symm)
    exact ⟨τ, hτ 0, hτ 1, hτ 2⟩

theorem comparison_subsingleton {x y : K _⦋0⦌} (hxy : AllSpheresFill (LMap K x y))
    (p q : (LMap K x y) _⦋0⦌) : Subsingleton (Comparison p q) :=
  ⟨fun a b => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact Quot.sound ((comparison_unique hxy p q).2 a b)⟩

/-- **Core comparison torsors are trivial**: for parallel invertible edges in the core of `X`,
the comparison set is a singleton. -/
theorem core_comparison_unique (h : EmptyOrContractibleMaps X) {x y : (core X : SSet.{u}) _⦋0⦌}
    (p q : (LMap (core X : SSet.{u}) x y) _⦋0⦌) :
    Nonempty (Comparison p q) ∧ Subsingleton (Comparison p q) := by
  have hc : AllSpheresFill (LMap (core X : SSet.{u}) x y) :=
    allSpheresFill_iff.2 (((core_emptyOrContractibleMaps h) x y).resolve_left
      (fun he => he.false p))
  exact ⟨⟨Quot.mk _ (comparison_unique hc p q).1.some⟩, comparison_subsingleton hc p q⟩

end

section

open NaturalCoherence NaturalCoherence.ActualSpheres NaturalCoherence.SphereQuotient
  NaturalCoherence.Geometric NaturalCoherence.Based NaturalCoherence.PosetCore

/-! ### Conditional sphere incompatibility -/

/-- **No retraction onto a sphere.** If the endomorphism mapping space of `K` at the image of
the south pole is contractible, `K` does not retract onto `Sing Sⁿ⁺¹`. -/
theorem not_retract_sphere {K : SSet.{0}} (n : ℕ) (s : TopCat.toSSet.obj (SphT n) ⟶ K)
    (r : K ⟶ TopCat.toSSet.obj (SphT n)) (hsr : s ≫ r = 𝟙 _)
    (hK : AllSpheresFill (LMap K (s.app _ (pt (south n))) (s.app _ (pt (south n))))) : False := by
  have hx : r.app _ (s.app _ (pt (south n))) = pt (south n) := by
    have := congrArg (fun φ => φ.app (op ⦋0⦌) (pt (south n))) hsr
    simpa using this
  let f := pushPt s (sigma n)
  obtain ⟨ρ⟩ := (sphere_extends_iff (ptLMap n f)).1 (hK (n + 1) (sphere (ptLMap n f)))
  obtain ⟨τ⟩ := relStruct₀_of_lmap f ρ
  have hc : ∀ k : ℕ, (const (s.app _ (pt (south n))) : (Δ[k] : SSet.{0}) ⟶ K) ≫ r =
      const (pt (south n)) := fun k => by rw [const_comp, hx]
  let σ : PtSimplex.RelStruct₀
      (RelativeMorphism.const : (TopCat.toSSet.obj (SphT n)).PtSimplex (n + 1) (pt (south n)))
      (sigma n) := {
    map := τ.map ≫ r
    δ_castSucc_map := by rw [← Category.assoc, τ.δ_castSucc_map]; exact hc _
    δ_succ_map := by
      rw [← Category.assoc, τ.δ_succ_map]
      change ((sigma n).map ≫ s) ≫ r = _
      rw [Category.assoc, hsr, Category.comp_id]
    δ_map_of_lt := fun j hj => absurd hj (by simp)
    δ_map_of_gt := fun j hj => by rw [← Category.assoc, τ.δ_map_of_gt j hj]; exact hc _ }
  exact sigma_class_ne_one' n (Quot.sound ⟨σ⟩).symm

/-- Under the hypothesis, no retraction onto any sphere `Sing Sⁿ⁺¹`. -/
theorem not_retract_sphere_of_maps {K : SSet.{0}} (h : EmptyOrContractibleMaps K) (n : ℕ)
    (s : TopCat.toSSet.obj (SphT n) ⟶ K) (r : K ⟶ TopCat.toSSet.obj (SphT n))
    (hsr : s ≫ r = 𝟙 _) : False :=
  not_retract_sphere n s r hsr (allSpheresFill_lmap_self h _)

/-- **Conditional core/sphere incompatibility.** The core of a simplicial set (e.g. a
quasicategory, or a candidate `K∞`) with empty or contractible mapping spaces never retracts
onto `Sing Sⁿ⁺¹`. -/
theorem core_not_retract_sphere {X : SSet.{0}} (h : EmptyOrContractibleMaps X) (n : ℕ)
    (s : TopCat.toSSet.obj (SphT n) ⟶ (core X : SSet.{0}))
    (r : (core X : SSet.{0}) ⟶ TopCat.toSSet.obj (SphT n)) (hsr : s ≫ r = 𝟙 _) : False :=
  not_retract_sphere_of_maps (core_emptyOrContractibleMaps h) n s r hsr

/-! ### Examples -/

/-- A simplicial set with at most one simplex in each degree and a vertex fills every sphere. -/
theorem allSpheresFill_of_subsingleton {W : SSet.{u}} (hs : ∀ m : ℕ, Subsingleton (W _⦋m⦌))
    (w : W _⦋0⦌) : AllSpheresFill W := by
  intro m b
  refine ⟨SSet.yonedaEquiv.symm (W.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op w), ?_⟩
  ext k x
  exact (hs k.unop.len).elim _ _

lemma emptyOrContractible_of_subsingleton {W : SSet.{u}} (hs : ∀ m : ℕ, Subsingleton (W _⦋m⦌)) :
    EmptyOrContractible W := by
  by_cases h : Nonempty (W _⦋0⦌)
  · exact Or.inr (allSpheresFill_iff.1 (allSpheresFill_of_subsingleton hs h.some))
  · exact Or.inl (not_nonempty_iff.1 h)

/-- Discrete simplicial sets satisfy the hypothesis (mapping spaces are a point or empty). -/
theorem disc_emptyOrContractibleMaps (T : Type u) : EmptyOrContractibleMaps (disc T) :=
  fun _ _ => emptyOrContractible_of_subsingleton fun _ =>
    ⟨fun a b => Subtype.ext (a.2.1.trans b.2.1.symm)⟩

/-- **Nerves of preorders** satisfy the hypothesis: `Hom^L(x, y)` has at most one simplex in
each degree (the chain `x ≤ y = ⋯ = y`). This includes non-antisymmetric preorders. -/
theorem nerve_emptyOrContractibleMaps (P : Type u) [Preorder P] :
    EmptyOrContractibleMaps (nerve P) := by
  intro x y
  refine emptyOrContractible_of_subsingleton fun m => ⟨fun a b => Subtype.ext ?_⟩
  apply nerve_ext
  intro k
  induction k using Fin.cases with
  | zero =>
    have ha := congrArg (fun s : (nerve P) _⦋0⦌ => s.obj 0) a.2.1
    have hb := congrArg (fun s : (nerve P) _⦋0⦌ => s.obj 0) b.2.1
    exact ha.trans hb.symm
  | succ j =>
    have ha := congrArg (fun s : (nerve P) _⦋m⦌ => s.obj j) a.2.2
    have hb := congrArg (fun s : (nerve P) _⦋m⦌ => s.obj j) b.2.2
    exact ha.trans hb.symm

/-- In the nerve of a preorder, an edge `a → b` with `b ≤ a` is invertible. -/
lemma nerve_isInvEdge {P : Type u} [Preorder P] (s : (nerve P) _⦋1⦌)
    (h : s.obj 1 ≤ s.obj 0) : IsInvEdge s := by
  let a := s.obj 0
  let b := s.obj 1
  have hab : a ≤ b := nerve_mono s (by decide)
  let inv : (nerve P).Edge ((nerve P).δ 0 s) ((nerve P).δ 1 s) :=
    Edge.mk (ComposableArrows.mk₁ (homOfLE h)) (nerve_ext (fun k => by fin_cases k; rfl))
      (nerve_ext (fun k => by fin_cases k; rfl))
  let c₁ : Edge.CompStruct (Edge.mk' s) inv (Edge.id _) :=
    Edge.CompStruct.mk (ComposableArrows.mk₂ (homOfLE hab) (homOfLE h))
      (nerve_ext (fun k => by fin_cases k <;> rfl)) (nerve_ext (fun k => by fin_cases k <;> rfl))
      (nerve_ext (fun k => by fin_cases k <;> rfl))
  let c₂ : Edge.CompStruct inv (Edge.mk' s) (Edge.id _) :=
    Edge.CompStruct.mk (ComposableArrows.mk₂ (homOfLE h) (homOfLE hab))
      (nerve_ext (fun k => by fin_cases k <;> rfl)) (nerve_ext (fun k => by fin_cases k <;> rfl))
      (nerve_ext (fun k => by fin_cases k <;> rfl))
  exact ⟨⟨inv, c₁, c₂⟩⟩

/-- The core of the nerve of a preorder: the simplices whose vertices are pairwise equivalent. -/
theorem mem_core_nerve_iff {P : Type u} [Preorder P] {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∈ (core (nerve P)).obj (op ⦋n⦌) ↔ ∀ i j, s.obj i ≤ s.obj j := by
  constructor
  · intro hs i j
    rcases le_total i j with hij | hij
    · exact nerve_mono s hij
    · obtain ⟨I⟩ := hs (SimplexCategory.mkOfLe j i hij)
      have h1 := nerve_mono I.inv.edge (show (0 : Fin 2) ≤ 1 by decide)
      have e0 : I.inv.edge.obj 0 = s.obj i := by
        have := congrArg (fun t : (nerve P) _⦋0⦌ => t.obj 0) I.inv.src_eq; exact this
      have e1 : I.inv.edge.obj 1 = s.obj j := by
        have := congrArg (fun t : (nerve P) _⦋0⦌ => t.obj 0) I.inv.tgt_eq; exact this
      rw [e0, e1] at h1
      exact h1
  · intro hs g
    apply nerve_isInvEdge
    exact hs _ _

/-! ### Precision of the hypothesis -/

/-- `Sing Sⁿ⁺¹` does **not** satisfy the hypothesis (its degree-one class is nontrivial). -/
theorem sphere_not_emptyOrContractibleMaps (n : ℕ) :
    ¬ EmptyOrContractibleMaps (TopCat.toSSet.obj (SphT n)) :=
  fun h => not_subsingleton n (homotopyClasses_subsingleton h _ n)

/-- **Antisymmetry is not enough.** The based singular subcomplex `S(Sⁿ⁺¹, south)` has exactly
one vertex, so its homotopy preorder (`x ≼ y` iff `Hom^L(x, y)` is nonempty) is the one-point
partial order, but its mapping spaces are not all empty or contractible and its positive
homotopy is nontrivial. -/
theorem based_sphere_antisymmetric_not_hypothesis (n : ℕ) :
    Subsingleton ((basedSubcomplex (pt (T := SphT n) (south n)) : SSet.{0}) _⦋0⦌) ∧
      ¬ Subsingleton (HomotopyClasses (basedSubcomplex (pt (T := SphT n) (south n)) : SSet.{0}) (n + 1)
        (basePt (pt (T := SphT n) (south n)))) ∧
      ¬ EmptyOrContractibleMaps (basedSubcomplex (pt (T := SphT n) (south n)) : SSet.{0}) := by
  have hns : ¬ Subsingleton (HomotopyClasses (basedSubcomplex (pt (T := SphT n) (south n)) : SSet.{0}) (n + 1)
      (basePt (pt (T := SphT n) (south n)))) := fun hs =>
    not_subsingleton n ((homotopyClassesEquiv (y₀ := pt (T := SphT n) (south n)) n).symm.subsingleton)
  refine ⟨⟨fun a b => ?_⟩, hns, fun h => hns (homotopyClasses_subsingleton h _ n)⟩
  exact Subtype.ext (((mem_basedSubcomplex_zero_iff a.1).1 a.2).trans
    ((mem_basedSubcomplex_zero_iff b.1).1 b.2).symm)

/-- For a preorder `P` (not necessarily antisymmetric), the core of `nerve P` has trivial
positive homotopy classes at every vertex. -/
theorem nerve_core_homotopyClasses_subsingleton (P : Type u) [Preorder P]
    (x : (core (nerve P) : SSet.{u}) _⦋0⦌) (n : ℕ) :
    Subsingleton (HomotopyClasses (core (nerve P) : SSet.{u}) (n + 1) x) :=
  core_homotopyClasses_subsingleton (nerve_emptyOrContractibleMaps P) x n

end

section

open NaturalCoherence NaturalCoherence.Geometric NaturalCoherence.HomotopyDiagonal
  NaturalCoherence.SingularRelHomotopy NaturalCoherence.SingularLoops

/-! ### Transfer to the geometric realization -/

/-- **Spheres in `Sing |K|`.** If every `(n + 1)`-sphere of a Kan complex `K` bounds, so does every
`(n + 1)`-sphere of `Sing |K|`. This uses the realization–singular homotopy equivalence
`AutomaticCoherence.MainTheorem.realizationUnit_isHomotopyEquivalence`. -/
theorem realization_spheres_extend {K : SSet.{u}} [KanComplex K] {m : ℕ}
    (hK : ∀ b : (∂Δ[m] : SSet.{u}) ⟶ K, ∃ σ : Δ[m] ⟶ K, ∂Δ[m].ι ≫ σ = b)
    (b : (∂Δ[m] : SSet.{u}) ⟶ TopCat.toSSet.obj (SSet.toTop.obj K)) :
    ∃ σ : Δ[m] ⟶ TopCat.toSSet.obj (SSet.toTop.obj K), ∂Δ[m].ι ≫ σ = b := by
  obtain ⟨g, -, ⟨H⟩⟩ := AutomaticCoherence.MainTheorem.realizationUnit_isHomotopyEquivalence K
  obtain ⟨σ, hσ⟩ := hK (b ≫ g)
  rw [extends_iff_freelyNull]
  have h1 : FreelyNull (b ≫ g ≫ sSetTopAdj.unit.app K) := by
    rw [← Category.assoc, ← hσ, Category.assoc]
    exact (freelyNull_stdSimplex (σ ≫ sSetTopAdj.unit.app K)).precomp _
  have h2 := congrArg (mapπ₀ ((MonoidalClosed.pre b).app _)) (π₀_eq_of_homotopy H)
  simp only [mapπ₀_mk, pre_app_vtx, Category.comp_id] at h2
  exact FreelyNull.of_π₀_eq h2 h1

/-- Under the hypothesis, every sphere of dimension `≥ 1` in `Sing |K|` bounds and the positive
homotopy classes of `Sing |K|` vanish at **every** point of the realization. -/
theorem realization_homotopyClasses_subsingleton {K : SSet.{u}} [KanComplex K]
    (h : EmptyOrContractibleMaps K) (n : ℕ)
    (t : (TopCat.toSSet.obj (SSet.toTop.obj K)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SSet.toTop.obj K)) (n + 1) t) :=
  (forall_extends_iff_subsingleton (n := n + 1)).1
    (realization_spheres_extend ((forall_extends_iff_subsingleton (n := n + 1)).2
      (fun x => homotopyClasses_subsingleton h x n))) t

/-- **Realized form.** For a Kan complex `K` with empty or contractible mapping spaces, every
continuous map `Δⁿ⁺¹ → |K|` sending the boundary to a point `t₀` is null-homotopic relative to
the boundary: all positive (relative-simplex) homotopy of the realization vanishes. This is not
topological contractibility of `|K|` or of its components. -/
theorem realization_nullRel {K : SSet.{0}} [KanComplex K] (h : EmptyOrContractibleMaps K)
    (n : ℕ) (t₀ : SSet.toTop.obj K)
    (f : (TopCat.toSSet.obj (SSet.toTop.obj K)).PtSimplex (n + 1) (pt t₀)) :
    Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) :=
  homotopyClasses_mk_eq_one_iff.1
    (@Subsingleton.elim _ (realization_homotopyClasses_subsingleton h n (pt t₀)) _ _)

/-- The same for the core of `X`, assuming the core is Kan (Joyal's theorem for
quasicategories, not formalized here). -/
theorem core_realization_nullRel {X : SSet.{0}} [KanComplex (core X : SSet.{0})]
    (h : EmptyOrContractibleMaps X) (n : ℕ) (t₀ : SSet.toTop.obj (core X : SSet.{0}))
    (f : (TopCat.toSSet.obj (SSet.toTop.obj (core X : SSet.{0}))).PtSimplex (n + 1) (pt t₀)) :
    Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) :=
  realization_nullRel (core_emptyOrContractibleMaps h) n t₀ f

end

end NaturalCoherence.QuasiCore
