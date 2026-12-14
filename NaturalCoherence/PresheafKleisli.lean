import NaturalCoherence.QuasiCore
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm

/-!
# The presheaf Kleisli construction on the point: mapping spaces need not be empty or contractible

For the free presheaf (cocompletion) construction `P(C) = Fun(Cᵒᵖ, S)`, the Kleisli construction
has `Map_Kl(C, D) = core Fun(C, P(D))`. On the terminal one-object category `*`, presheaves are
spaces by evaluation, `P(*) ≃ S`, so `Map_Kl(*, *) ≃ core S`. The loops of `core S` at the
discrete two-point space `2` form `Aut(2) ≃ Σ₂`, which has exactly two points in two different
components. So `Map_Kl(*, *)` is neither empty nor contractible, and the Kleisli construction
does not have empty-or-contractible mapping spaces (`QuasiCore.EmptyOrContractibleMaps`).

The pinned Mathlib has no `∞`-category of spaces and no `∞`-categorical presheaf monad, so this
file proves the following exact pieces, and states the comparison with the full construction as an
explicit assumption.

## Results

* **Evaluation, size-correctly** (`presheafEval`, `kleisliHomEval`, `kleisliHomCoreEquiv`). For
  the terminal category `Pt = Discrete PUnit` (small), set-valued presheaves `Ptᵒᵖ ⥤ Type u`
  (the discrete spaces) are equivalent to `Type u` by evaluation at the point; the Kleisli hom
  category `Pt ⥤ PSh` at the terminal object is equivalent to `Type u`, and so are the cores.
  Everything lives in `Type (u + 1)` with `u`-small hom sets; no universe is collapsed.
* **The full subgroupoid on discrete spaces** is `DiscSpaces := Core (Type u)` (sets and
  bijections), with nerve `nerve DiscSpaces : SSet.{u + 1}`. `two` is the discrete two-point
  space `ULift Bool`. `card_aut_two`: **exactly two self-equivalences**; `swapTwo ≠ 𝟙 two`.
  `lmapAutTwoEquiv`: the vertices of `Hom^L(two, two)` in the nerve are these self-equivalences.
* **General detection lemmas.** `exists_compStruct_id`: in a contractible Kan complex
  (`IsContractibleKan`) any two parallel edges `e₁, e₂ : x → y` bound a `2`-simplex with faces
  `(id_y, e₂, e₁)`. `homEquiv_eq_of_contractible`: hence any simplicial map to a nerve sends them
  to equal morphisms. `not_emptyOrContractible_of_detect`: a simplicial set with a vertex and two
  loops at it that a map to a nerve separates is not empty-or-contractible.
* **The nerve itself** (`nerve_lmap_two_not_emptyOrContractible`,
  `not_emptyOrContractibleMaps_discSpaces`): `Hom^L(two, two)` in `nerve DiscSpaces` is not empty
  or contractible; the nontrivial loop `swapTwo` and `𝟙` lie in different components.
* **Interface theorem with explicit comparison assumption** (`KleisliDiscreteComparison`,
  `KleisliDiscreteComparison.not_emptyOrContractibleMaps`). Let `K : SSet.{u + 1}` be any model of
  the presheaf Kleisli `∞`-category with a vertex `t` (the terminal category). The assumption is
  a map `incl : nerve DiscSpaces ⟶ LMap K t t` (discrete spaces into `Map_Kl(*, *)`) and a map
  `trunc : LMap K t t ⟶ nerve DiscSpaces` (`π₀`-truncation) whose composite is the nerve of a
  faithful functor (e.g. the identity: `ofRetract`). Under it, `Map_Kl(t, t) = LMap K t t` is not
  empty or contractible, so `¬ EmptyOrContractibleMaps K`. The loops used are the images of `𝟙`
  and `swapTwo` at `incl two`.

## Not proved

The `∞`-category of spaces, the space-valued presheaf monad and its Kleisli `∞`-category are not
constructed, and `Map_Kl(*, *) ≃ core S` is not verified: that comparison is exactly the
hypothesis `KleisliDiscreteComparison`. The `1`-categorical statements above concern set-valued
presheaves (discrete spaces) only.
-/

open CategoryTheory Simplicial SSet Opposite

universe u v

namespace NaturalCoherence.PresheafKleisli

open QuasiCore

/-! ### Presheaves on the point and evaluation -/

/-- The terminal one-object category (small). -/
abbrev Pt : Type := Discrete PUnit.{1}

/-- Set-valued presheaves on the point (the discrete spaces among `P(*)`). -/
abbrev PSh : Type (u + 1) := Ptᵒᵖ ⥤ Type u

/-- **Presheaves on the point are sets, by evaluation.** -/
def presheafEval : PSh.{u} ≌ Type u :=
  (Discrete.opposite PUnit.{1}).congrLeft.trans (Functor.equiv (C := Type u))

/-- The equivalence is evaluation at the unique object. -/
lemma presheafEval_functor_obj (F : PSh.{u}) :
    presheafEval.functor.obj F = F.obj (op ⟨⟨⟩⟩) := rfl

/-- The Kleisli hom category `Fun(*, P(*))` at the terminal object. -/
abbrev KlHom : Type (u + 1) := Pt ⥤ PSh.{u}

/-- **The Kleisli hom category at the terminal object is equivalent to sets**, by evaluation. -/
def kleisliHomEval : KlHom.{u} ≌ Type u :=
  (Functor.equiv (C := PSh.{u})).trans presheafEval

lemma kleisliHomEval_functor_obj (F : KlHom.{u}) :
    kleisliHomEval.functor.obj F = (F.obj ⟨⟨⟩⟩).obj (op ⟨⟨⟩⟩) := rfl

/-- The full subgroupoid of discrete spaces: sets and bijections. -/
abbrev DiscSpaces : Type (u + 1) := Core (Type u)

/-- **The core of the Kleisli hom category** at the terminal object is the groupoid of sets. -/
def kleisliHomCoreEquiv : Core KlHom.{u} ≌ DiscSpaces.{u} :=
  kleisliHomEval.core

/-! ### The discrete two-point space and its self-equivalences -/

/-- The discrete two-point space. -/
def two : DiscSpaces.{u} := ⟨ULift.{u} Bool⟩

/-- Self-equivalences of `two` are permutations of `ULift Bool`. -/
def autTwoEquiv : (two.{u} ⟶ two.{u}) ≃ Equiv.Perm (ULift.{u} Bool) where
  toFun f := f.iso.toEquiv
  invFun e := ⟨e.toIso⟩
  left_inv f := by ext x; rfl
  right_inv e := by ext x; rfl

/-- **`two` has exactly two self-equivalences.** -/
theorem card_aut_two : Nat.card (two.{u} ⟶ two.{u}) = 2 := by
  rw [Nat.card_congr (autTwoEquiv.trans (Equiv.permCongr Equiv.ulift)), Nat.card_eq_fintype_card,
    Fintype.card_perm]
  rfl

/-- The nontrivial self-equivalence of `two`. -/
def swapTwo : two.{u} ⟶ two.{u} :=
  autTwoEquiv.symm (Equiv.ulift.trans ((Equiv.swap false true).trans Equiv.ulift.symm))

theorem swapTwo_ne_id : swapTwo.{u} ≠ 𝟙 two := by
  intro h
  have := congrArg (fun f : two.{u} ⟶ two.{u} => f.iso.hom (ULift.up false)) h
  simp [swapTwo, autTwoEquiv] at this
  exact Bool.noConfusion (congrArg ULift.down this)

/-- The two self-equivalences of `two` are `𝟙` and `swapTwo`. -/
theorem aut_two_cases (f : two.{u} ⟶ two.{u}) : f = 𝟙 two ∨ f = swapTwo := by
  have key : ∀ e : Equiv.Perm Bool, e = 1 ∨ e = Equiv.swap false true := by decide
  let e : Equiv.Perm Bool := (Equiv.permCongr Equiv.ulift) (autTwoEquiv f)
  rcases key e with h | h
  · left
    apply autTwoEquiv.injective
    apply (Equiv.permCongr Equiv.ulift).injective
    exact h
  · right
    apply autTwoEquiv.injective
    apply (Equiv.permCongr Equiv.ulift).injective
    refine h.trans ?_
    ext b
    simp [swapTwo, Equiv.permCongr_apply]

/-! ### Detection of non-contractibility through nerves -/

section Detect

variable {C : Type u} [Category.{v} C]

/-- In a contractible Kan complex, two parallel edges `e₁, e₂ : x → y` bound a `2`-simplex with
faces `(id_y, e₂, e₁)`: a composition structure `e₁ ∘ id_y = e₂`. -/
theorem exists_compStruct_id {W : SSet.{u}} (hW : IsContractibleKan W) {x y : W _⦋0⦌} (e₁ e₂ : W.Edge x y) :
    Nonempty (Edge.CompStruct e₁ (Edge.id y) e₂) := by
  obtain ⟨σ, hσ⟩ := exists_simplex_of_faces hW (n := 0) ![W.σ 0 y, e₂.edge, e₁.edge] (by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp at hjk
    · change W.δ 0 (W.σ 0 y) = W.δ 0 e₂.edge
      rw [e₂.tgt_eq]
      exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self W (i := 0)) y
    · change W.δ 1 (W.σ 0 y) = W.δ 0 e₁.edge
      rw [e₁.tgt_eq]
      exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ W (i := 0)) y
    · change W.δ 1 e₂.edge = W.δ 1 e₁.edge
      rw [e₁.src_eq, e₂.src_eq])
  exact ⟨Edge.CompStruct.mk σ (hσ 2) (hσ 0) (hσ 1)⟩

/-- A simplicial map from a contractible Kan complex to a nerve sends any two parallel edges to
the same morphism. -/
theorem homEquiv_eq_of_contractible {W : SSet.{max u v}} (hW : IsContractibleKan W) (r : W ⟶ nerve C)
    {x y : W _⦋0⦌} (e₁ e₂ : W.Edge x y) :
    nerve.homEquiv (e₁.map r) = nerve.homEquiv (e₂.map r) := by
  obtain ⟨c⟩ := exists_compStruct_id.{max u v} hW e₁ e₂
  have h := nerve.homEquiv_comp (c.map r)
  rw [Edge.map_id] at h
  erw [nerve.homEquiv_id, Category.comp_id] at h
  exact h

/-- **Detection.** If a simplicial set `W` has a vertex `x` and two loops `e₁, e₂` at `x` that a
map `r : W ⟶ nerve C` sends to different morphisms, then `W` is not empty or contractible. -/
theorem not_emptyOrContractible_of_detect {W : SSet.{max u v}} (r : W ⟶ nerve C) {x : W _⦋0⦌}
    (e₁ e₂ : W.Edge x x) (hne : nerve.homEquiv (e₁.map r) ≠ nerve.homEquiv (e₂.map r)) :
    ¬ EmptyOrContractible W := by
  rintro (he | hc)
  · exact he.false x
  · exact hne (homEquiv_eq_of_contractible.{u, v} hc r e₁ e₂)

end Detect

/-! ### The nerve of discrete spaces -/

/-- The discrete two-point space as a vertex of the nerve. -/
abbrev twoV : (nerve DiscSpaces.{u}) _⦋0⦌ := nerveEquiv.symm two

/-- The vertices of `Hom^L(two, two)` in the nerve of discrete spaces are the self-equivalences
of `two`; there are exactly two of them. -/
def lmapAutTwoEquiv : (LMap (nerve DiscSpaces.{u}) twoV twoV) _⦋0⦌ ≃ (two.{u} ⟶ two.{u}) :=
  (lmapZeroEquivEdge twoV twoV).trans nerve.homEquiv

theorem card_lmap_two : Nat.card ((LMap (nerve DiscSpaces.{u}) twoV twoV) _⦋0⦌) = 2 :=
  (Nat.card_congr lmapAutTwoEquiv).trans card_aut_two

/-- For a category `C` with two distinct parallel morphisms `f ≠ g : a → b`, the mapping space
`Hom^L(a, b)` of `nerve C` is not empty or contractible (the vertices `f`, `g` are not joined by
an edge). -/
theorem nerve_lmap_not_emptyOrContractible {C : Type u} [Category.{v} C] {a b : C}
    {f g : a ⟶ b} (hfg : f ≠ g) :
    ¬ EmptyOrContractible (LMap (nerve C) (nerveEquiv.symm a) (nerveEquiv.symm b)) := by
  rintro (he | hc)
  · exact he.false ((lmapZeroEquivEdge _ _).symm (nerve.edgeMk f))
  · rw [← allSpheresFill_iff] at hc
    obtain ⟨⟨s, hs1, hs0⟩, -⟩ := comparison_unique hc ((lmapZeroEquivEdge _ _).symm (nerve.edgeMk f))
      ((lmapZeroEquivEdge _ _).symm (nerve.edgeMk g))
    let s' : (nerve C) _⦋2⦌ := s.1
    have h2 : (nerve C).δ 2 s' = (nerve.edgeMk f).edge := by
      refine Eq.trans ?_ (congrArg Subtype.val hs1)
      change (nerve C).map (SimplexCategory.δ 2).op s' =
        (nerve C).map (shiftHom (SimplexCategory.δ (n := 0) 1)).op s'
      rw [shiftHom_δ]; rfl
    have h1 : (nerve C).δ 1 s' = (nerve.edgeMk g).edge := by
      refine Eq.trans ?_ (congrArg Subtype.val hs0)
      change (nerve C).map (SimplexCategory.δ 1).op s' =
        (nerve C).map (shiftHom (SimplexCategory.δ (n := 0) 0)).op s'
      rw [shiftHom_δ]; rfl
    have h0 : (nerve C).δ 0 s' = (Edge.id (X := nerve C) (nerveEquiv.symm b)).edge := by
      refine s.2.2.trans ?_
      change (nerve C).map _ _ = (nerve C).map (SimplexCategory.σ 0).op _
      rw [toZero_eq (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
    have c : Edge.CompStruct (nerve.edgeMk f) (Edge.id (X := nerve C) (nerveEquiv.symm b))
        (nerve.edgeMk g) :=
      Edge.CompStruct.mk (e₁₂ := Edge.id (nerveEquiv.symm b)) s' h2 h0 h1
    have := nerve.homEquiv_comp c
    rw [nerve.homEquiv_id, Category.comp_id, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at this
    exact hfg this

/-- **Loops at the discrete two-point space.** In the nerve of discrete spaces, `Hom^L(two, two)`
(two vertices, `𝟙` and `swapTwo`) is not empty or contractible. -/
theorem nerve_lmap_two_not_emptyOrContractible :
    ¬ EmptyOrContractible (LMap (nerve DiscSpaces.{u}) twoV twoV) :=
  nerve_lmap_not_emptyOrContractible swapTwo_ne_id

/-- The nerve of discrete spaces does not have empty-or-contractible mapping spaces. -/
theorem not_emptyOrContractibleMaps_discSpaces :
    ¬ EmptyOrContractibleMaps (nerve DiscSpaces.{u}) :=
  fun h => nerve_lmap_two_not_emptyOrContractible (h twoV twoV)

/-! ### Interface theorem for the presheaf Kleisli construction -/

/-- **Explicit comparison assumption.** A model `K : SSet.{u + 1}` of the presheaf Kleisli
`∞`-category, with a vertex `t` standing for the terminal category, whose mapping space
`Map_Kl(t, t) = Hom^L_K(t, t)` (which should be `core P(*) ≃ core S`) receives the full
subgroupoid of discrete spaces (`incl`) and maps back to it (`trunc`, e.g. `π₀`-truncation), with
the composite the nerve of a faithful functor. This is an assumption, not a construction. -/
structure KleisliDiscreteComparison (K : SSet.{u + 1}) (t : K _⦋0⦌) where
  /-- Discrete spaces inside the mapping space at the terminal object. -/
  incl : nerve DiscSpaces.{u} ⟶ LMap K t t
  /-- The truncation back to discrete spaces. -/
  trunc : LMap K t t ⟶ nerve DiscSpaces.{u}
  /-- The composite, as a functor of groupoids. -/
  F : DiscSpaces.{u} ⥤ DiscSpaces.{u}
  faithful : F.Faithful
  comp_eq : incl ≫ trunc = nerveMap F

namespace KleisliDiscreteComparison

variable {K : SSet.{u + 1}} {t : K _⦋0⦌}

/-- A strict retraction of the nerve of discrete spaces off the mapping space is a comparison. -/
def ofRetract (incl : nerve DiscSpaces.{u} ⟶ LMap K t t) (trunc : LMap K t t ⟶ nerve DiscSpaces.{u})
    (h : incl ≫ trunc = 𝟙 _) : KleisliDiscreteComparison K t where
  incl := incl
  trunc := trunc
  F := 𝟭 _
  faithful := inferInstance
  comp_eq := h.trans (nerveFunctor.map_id (Cat.of DiscSpaces.{u})).symm

lemma homEquiv_map_of_eq_nerveMap (G : DiscSpaces.{u} ⥤ DiscSpaces.{u})
    (θ : nerve DiscSpaces.{u} ⟶ nerve DiscSpaces.{u}) (h : θ = nerveMap G) {a b : DiscSpaces.{u}}
    (f : a ⟶ b) : HEq (nerve.homEquiv ((nerve.edgeMk f).map θ)) (G.map f) := by
  subst h
  exact heq_of_eq (nerve.homEquiv_edgeMk_map_nerveMap f G)

lemma homEquiv_map_nerveMap_comp {A : SSet.{u + 1}} (φ : nerve DiscSpaces.{u} ⟶ A)
    (ψ : A ⟶ nerve DiscSpaces.{u}) (G : DiscSpaces.{u} ⥤ DiscSpaces.{u})
    (h : φ ≫ ψ = nerveMap G) {a b : DiscSpaces.{u}} (f : a ⟶ b) :
    HEq (nerve.homEquiv (((nerve.edgeMk f).map φ).map ψ)) (G.map f) := by
  have e : ((nerve.edgeMk f).map φ).map ψ = (nerve.edgeMk f).map (φ ≫ ψ) := rfl
  rw [e]
  exact homEquiv_map_of_eq_nerveMap G _ h f

/-- The loops `𝟙` and `swapTwo` at the discrete two-point space, inside `Map_Kl(t, t)`, are
separated by the truncation. -/
theorem trunc_separates (c : KleisliDiscreteComparison K t) :
    nerve.homEquiv (((nerve.edgeMk (𝟙 two.{u})).map c.incl).map c.trunc) ≠
      nerve.homEquiv (((nerve.edgeMk swapTwo.{u}).map c.incl).map c.trunc) := by
  intro h
  have h1 := homEquiv_map_nerveMap_comp c.incl c.trunc c.F c.comp_eq (𝟙 two.{u})
  have h2 := homEquiv_map_nerveMap_comp c.incl c.trunc c.F c.comp_eq swapTwo.{u}
  have h3 : HEq (c.F.map (𝟙 two.{u})) (c.F.map swapTwo.{u}) := h1.symm.trans ((heq_of_eq h).trans h2)
  have := c.faithful
  exact swapTwo_ne_id (c.F.map_injective (eq_of_heq h3)).symm

/-- **The mapping space at the terminal object is neither empty nor contractible**, under the
comparison assumption: its loops at the discrete two-point space include the two
self-equivalences, which lie in different components. -/
theorem lmap_not_emptyOrContractible (c : KleisliDiscreteComparison K t) :
    ¬ EmptyOrContractible (LMap K t t) :=
  not_emptyOrContractible_of_detect c.trunc ((nerve.edgeMk (𝟙 two.{u})).map c.incl)
    ((nerve.edgeMk swapTwo.{u}).map c.incl) c.trunc_separates

/-- **Interface theorem.** A model of the presheaf Kleisli `∞`-category satisfying the comparison
assumption does not have empty-or-contractible mapping spaces. -/
theorem not_emptyOrContractibleMaps (c : KleisliDiscreteComparison K t) :
    ¬ EmptyOrContractibleMaps K :=
  fun h => c.lmap_not_emptyOrContractible (h t t)

end KleisliDiscreteComparison

end NaturalCoherence.PresheafKleisli
