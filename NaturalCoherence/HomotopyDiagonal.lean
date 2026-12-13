import NaturalCoherence.FixedDim
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Logic.Function.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The homotopy diagonal theorem

This is the homotopy analogue of `NaturalCoherence.Lambda.FullRetract.unique`
(`LambdaFullRetract.lean`), stated with the **genuine mapping complex**
`X^X = (ihom X).obj X` of Mathlib's cartesian closed category `SSet` (not with the type of
object-level functions `X → X`).

## Main theorem

`diagonal_contractible`: let `X` be a Kan complex and `e : X ⟶ X^X` a simplicial map that is
surjective on connected components (`Function.Surjective (mapπ₀ e)`). Then there is a vertex `x`
and a simplicial homotopy `SSet.Homotopy (𝟙 X) (const x)`: `X` is **simplicially contractible**
(the identity is homotopic, through `X ⊗ Δ[1] ⟶ X`, to a constant map).

Exact consequences recorded (`diagonal_consequences`):
* `X` is connected (`X.IsConnected`: nonempty with one component);
* `X` is weakly contractible in the repository's Kan-test sense (`WeaklyContractible X`);
* `X ⟶ *` is a trivial Kan fibration (`IsContractibleKan X`: right lifting against all
  monomorphisms), i.e. `X` is a contractible Kan complex;
* `X` is a homotopy retract of `Δ[0]` (`IsHomotopyRetractOfPoint X`).

The proof follows the steps of the set-level argument, each formalized separately:
1. `nonempty_of_surjective`: `X` has a vertex, because the identity is a vertex of `X^X` and
   its component is hit.
2. `subsetMap`: given two distinct components `a ≠ b` (with chosen representatives), every
   subset `S ⊆ π₀ X` is encoded by the self-map `X ⟶ disc (π₀ X) ⟶ X` that factors through the
   **discrete component object** `disc (π₀ X)` (`toDiscπ₀`) and sends `S` to `a` and its
   complement to `b` (`mapπ₀_subsetMap`).
3. `actπ₀`: a component of `X^X` acts on `π₀ X`; this is well defined because an edge of the
   mapping complex evaluates, at every vertex, to an edge of `X` (`evalAt`,
   `mapπ₀_eq_of_edge`). Composing with `mapπ₀ e` gives `π₀ X → Set (π₀ X)`, which is
   surjective by step 2, contradicting Cantor's theorem (`Function.cantor_surjective`). Hence
   `π₀ X` is a subsingleton (`subsingleton_π₀_of_surjective`).
4. Then `π₀ (X^X)` is a subsingleton too, so `vtx (𝟙 X)` and `vtx (const x)` are in one
   component of the Kan complex `X^X` (Mathlib's instance `KanComplex ((ihom A).obj X)`), hence
   joined by a single edge (`nonempty_edge_of_π₀_eq`), and an edge of `X^X` *is* a homotopy
   `X ⊗ Δ[1] ⟶ X` (`homotopyOfEdge`).

The Kan hypothesis is only used in step 4 (to replace a zigzag of edges by one edge).

## Converse and the homotopy retract formulation

* `exists_surjective_of_contractible`: conversely, if `X` is a Kan complex with a homotopy
  `𝟙 X ≃ const x`, then the *constant-map* map `constMap X : X ⟶ X^X` (adjoint to the second
  projection) is surjective on components. Hence `exists_surjective_iff_contractible`.
* `HomotopyFullRetract X`: the homotopy analogue of `Lambda.FullRetract`: maps
  `ev : X ⟶ X^X`, `ab : X^X ⟶ X` and a homotopy `ab ≫ ev ≃ 𝟙`. Such an `ev` is surjective on
  components (`HomotopyFullRetract.surjective`), so the carrier is simplicially contractible
  (`HomotopyFullRetract.contractible`) — the homotopy counterpart of "a full retract is a
  singleton". Conversely (`HomotopyFullRetract.ofContractible`) a contraction of a Kan complex
  `X` contracts `X^X` by postcomposition (`ihomMapHomotopy`, `ihom_map_const`) and yields a
  homotopy full retract with `ev = constMap X`, so `nonempty_homotopyFullRetract_iff`.
* `contractible_iff_isHomotopyRetractOfPoint`: a simplicial contraction is the same as
  exhibiting `X` as a homotopy retract of `Δ[0]` (`Δ[0] ⟶ X ⟶ Δ[0]` is the identity on the nose,
  `X ⟶ Δ[0] ⟶ X` is homotopic to `𝟙 X`).

Nothing is assumed beyond Mathlib (pinned in `lake-manifest.json`) and earlier files of this
library: no `sorry`, no new axioms.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory

universe u

namespace NaturalCoherence

namespace HomotopyDiagonal

/-! ### Evaluating the mapping complex at a vertex -/

section Eval

variable {X Y : SSet.{u}}

/-- Evaluation of the mapping complex `Fun(X, Y)` at a vertex `y` of `X`: the simplicial map
`Fun(X, Y) ⟶ X ⊗ Fun(X, Y) ⟶ Y`. -/
noncomputable def evalAt (y : X _⦋0⦌) : (ihom X).obj Y ⟶ Y :=
  CartesianMonoidalCategory.lift (toPt _ ≫ yonedaEquiv.symm y) (𝟙 _) ≫ (ihom.ev X).app Y

lemma evalAt_vtx (y : X _⦋0⦌) (f : X ⟶ Y) : (evalAt y).app _ (vtx f) = f.app _ y := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, vtx, Equiv.symm_apply_apply, evalAt]
  set k : X ⊗ Δ[0] ⟶ Y := fst X Δ[0] ≫ f
  have h1 : curry k ≫ CartesianMonoidalCategory.lift (toPt _ ≫ yonedaEquiv.symm y) (𝟙 _) =
      CartesianMonoidalCategory.lift (yonedaEquiv.symm y) (𝟙 _) ≫ X ◁ curry k := by
    apply CartesianMonoidalCategory.hom_ext
    · have ht : curry k ≫ toPt _ = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, whiskerLeft_fst]
      rw [← Category.assoc, ht, Category.id_comp]
    · simp
  rw [← Category.assoc, h1, Category.assoc, ← uncurry_eq, uncurry_curry]
  simp [k]

/-- An edge of the mapping complex `Fun(X, Y)` from `vtx f` to `vtx g` induces the same map on
connected components: evaluated at each vertex it is an edge of `Y`. -/
lemma mapπ₀_eq_of_edge {f g : X ⟶ Y} (e : ((ihom X).obj Y).Edge (vtx f) (vtx g)) :
    mapπ₀ f = mapπ₀ g := by
  funext c
  induction c using π₀.rec with | mk y =>
  rw [mapπ₀_mk, mapπ₀_mk]
  exact π₀.sound (Edge.ofEq (e.map (evalAt y)) (evalAt_vtx y f) (evalAt_vtx y g))

/-- The action of components of `Fun(X, Y)` on components: `[v] ↦ π₀(ev v)`. -/
noncomputable def actπ₀ : π₀ ((ihom X).obj Y) → π₀ X → π₀ Y :=
  π₀.lift (fun v => mapπ₀ (ev v)) (fun v w e =>
    mapπ₀_eq_of_edge (Edge.ofEq e (vtx_ev v).symm (vtx_ev w).symm))

@[simp]
lemma actπ₀_mk_vtx (f : X ⟶ Y) : actπ₀ (π₀.mk (vtx f)) = mapπ₀ f := by
  simp [actπ₀, π₀.lift_mk]

/-- Maps in one component of the mapping complex induce the same map on components. -/
lemma mapπ₀_eq_of_π₀_eq {f g : X ⟶ Y} (h : π₀.mk (vtx f) = π₀.mk (vtx g)) :
    mapπ₀ f = mapπ₀ g := by
  rw [← actπ₀_mk_vtx, ← actπ₀_mk_vtx, h]

/-- A simplicial homotopy from its three equations. -/
noncomputable def mkHomotopy {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = f)
    (h₁ : ι₁ ≫ H = g) : SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

lemma cancel_fst {f g : X ⟶ Y} (h : fst X Δ[0] ≫ f = fst X Δ[0] ≫ g) : f = g := by
  have := congrArg (CartesianMonoidalCategory.lift (𝟙 X) (toPt X) ≫ ·) h
  simpa using this

/-- **An edge of the mapping complex is a simplicial homotopy.** -/
noncomputable def homotopyOfEdge {f g : X ⟶ Y} (e : ((ihom X).obj Y).Edge (vtx f) (vtx g)) :
    SSet.Homotopy f g :=
  mkHomotopy (uncurry (yonedaEquiv.symm e.edge))
    (cancel_fst (by
      rw [← Category.assoc, ← whiskerLeft_δ_one, ← uncurry_natural_left,
        stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, vtx, Equiv.symm_apply_apply,
        uncurry_curry]))
    (cancel_fst (by
      rw [← Category.assoc, ← whiskerLeft_δ_zero, ← uncurry_natural_left,
        stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, vtx, Equiv.symm_apply_apply,
        uncurry_curry]))

/-- A simplicial homotopy is an edge of the mapping complex (`edge_of_homotopy`), so homotopic
maps lie in one component of `Fun(X, Y)`. -/
lemma π₀_eq_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    π₀.mk (vtx f) = π₀.mk (vtx g) := by
  have := π₀.sound (edgeOfMap H.h)
  rwa [H.h₀, H.h₁] at this

lemma mapπ₀_eq_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) : mapπ₀ f = mapπ₀ g :=
  mapπ₀_eq_of_π₀_eq (π₀_eq_of_homotopy H)

end Eval

/-! ### Maps through the discrete component object -/

section Discrete

variable {X : SSet.{u}}

/-- The map `disc T ⟶ X` sending `t` to the (totally degenerate simplices on the) vertex
`φ t`. -/
noncomputable def discTo {T : Type u} (φ : T → X _⦋0⦌) : disc T ⟶ X where
  app m := ↾fun t => X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (φ t)
  naturality m m' θ := by
    ext t
    change X.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op (φ t) =
      X.map θ (X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (φ t))
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp]
    congr 2

lemma discTo_app_zero {T : Type u} (φ : T → X _⦋0⦌) (t : T) :
    (discTo φ).app (Opposite.op ⦋0⦌) t = φ t := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (φ t) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext _ _
    (by ext i; fin_cases i; rfl), op_id, Functor.map_id_apply]

open Classical in
/-- **Encoding a subset of components by a self-map.** Given vertices `xa`, `xb`, the self-map
`X ⟶ disc (π₀ X) ⟶ X` that factors through the discrete component object and sends the
components in `S` to `xa` and the others to `xb`. -/
noncomputable def subsetMap (xa xb : X _⦋0⦌) (S : Set (π₀ X)) : X ⟶ X :=
  toDiscπ₀ X ≫ discTo (fun c => if c ∈ S then xa else xb)

/-- `subsetMap` factors through the discrete component object by definition. -/
lemma subsetMap_factors (xa xb : X _⦋0⦌) (S : Set (π₀ X)) :
    ∃ g : disc (π₀ X) ⟶ X, subsetMap xa xb S = toDiscπ₀ X ≫ g :=
  ⟨_, rfl⟩

open Classical in
lemma mapπ₀_subsetMap (xa xb : X _⦋0⦌) (S : Set (π₀ X)) (c : π₀ X) :
    mapπ₀ (subsetMap xa xb S) c = if c ∈ S then π₀.mk xa else π₀.mk xb := by
  induction c using π₀.rec with | mk y =>
  rw [mapπ₀_mk]
  rw [subsetMap, NatTrans.comp_app, ConcreteCategory.comp_apply, toDiscπ₀_app_zero,
    discTo_app_zero]
  split_ifs <;> rfl

end Discrete

/-! ### The diagonal theorem -/

section Diagonal

variable {X : SSet.{u}}

/-- **Step 1.** A component-surjective `e : X ⟶ X^X` forces `X` to have a vertex: the identity is
a vertex of `X^X`. -/
theorem nonempty_of_surjective (e : X ⟶ (ihom X).obj X) (he : Function.Surjective (mapπ₀ e)) :
    Nonempty (X _⦋0⦌) := by
  obtain ⟨c, -⟩ := he (π₀.mk (vtx (𝟙 X)))
  obtain ⟨x, -⟩ := π₀.mk_surjective c
  exact ⟨x⟩

/-- **Steps 2–3 (Cantor).** A component-surjective `e : X ⟶ X^X` forces `X` to have at most one
component. No Kan hypothesis is needed. -/
theorem subsingleton_π₀_of_surjective (e : X ⟶ (ihom X).obj X)
    (he : Function.Surjective (mapπ₀ e)) : Subsingleton (π₀ X) := by
  refine ⟨fun a b => ?_⟩
  by_contra hab
  obtain ⟨xa, rfl⟩ := π₀.mk_surjective a
  obtain ⟨xb, rfl⟩ := π₀.mk_surjective b
  let Φ : π₀ X → Set (π₀ X) := fun c => {d | actπ₀ (mapπ₀ e c) d = π₀.mk xa}
  apply Function.cantor_surjective Φ
  intro S
  obtain ⟨c, hc⟩ := he (π₀.mk (vtx (subsetMap xa xb S)))
  refine ⟨c, ?_⟩
  ext d
  simp only [Φ, Set.mem_ofPred_eq, hc, actπ₀_mk_vtx, mapπ₀_subsetMap]
  by_cases hd : d ∈ S
  · simp [hd]
  · simp only [hd, ite_false, iff_false]
    exact fun h => hab h.symm

/-- Under a component-surjective `e`, the identity and every constant map lie in one component
of the mapping complex. -/
theorem π₀_id_eq_const_of_surjective (e : X ⟶ (ihom X).obj X)
    (he : Function.Surjective (mapπ₀ e)) (x : X _⦋0⦌) :
    π₀.mk (vtx (𝟙 X)) = π₀.mk (vtx (const x : X ⟶ X)) := by
  have := subsingleton_π₀_of_surjective e he
  obtain ⟨c, hc⟩ := he (π₀.mk (vtx (𝟙 X)))
  obtain ⟨c', hc'⟩ := he (π₀.mk (vtx (const x : X ⟶ X)))
  rw [← hc, ← hc', Subsingleton.elim c c']

/-- **The homotopy diagonal theorem.** If `X` is a Kan complex and `e : X ⟶ X^X` (genuine
mapping complex) is surjective on connected components, then `X` is simplicially contractible:
there is a vertex `x` and a simplicial homotopy `X ⊗ Δ[1] ⟶ X` from `𝟙 X` to the constant map
at `x`. -/
theorem diagonal_contractible [KanComplex X] (e : X ⟶ (ihom X).obj X)
    (he : Function.Surjective (mapπ₀ e)) :
    ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (const x)) := by
  obtain ⟨x⟩ := nonempty_of_surjective e he
  exact ⟨x, ⟨homotopyOfEdge
    (nonempty_edge_of_π₀_eq (π₀_id_eq_const_of_surjective e he x)).some⟩⟩

end Diagonal

/-! ### Contractions, consequences and the converse -/

section Contraction

variable {X : SSet.{u}}

/-- `X` is **simplicially contractible**: some simplicial homotopy `X ⊗ Δ[1] ⟶ X` goes from the
identity to a constant map. -/
def SimpliciallyContractible (X : SSet.{u}) : Prop :=
  ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (const x))

/-- `X` is a **homotopy retract of the point**: there are `X ⟶ Δ[0] ⟶ X` whose composite is
homotopic to `𝟙 X` (the other composite `Δ[0] ⟶ X ⟶ Δ[0]` is the identity on the nose,
`retract_point_comp`). -/
def IsHomotopyRetractOfPoint (X : SSet.{u}) : Prop :=
  ∃ r : Δ[0] ⟶ X, Nonempty (SSet.Homotopy (toPt X ≫ r) (𝟙 X))

lemma retract_point_comp (r : Δ[0] ⟶ X) : r ≫ toPt X = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

lemma const_eq_toPt_comp (x : X _⦋0⦌) : (const x : X ⟶ X) = toPt X ≫ yonedaEquiv.symm x := by
  rw [toPt_comp, Equiv.apply_symm_apply]

/-- The theorem's conclusion restated: `diagonal_contractible` proves
`SimpliciallyContractible X`. -/
theorem simpliciallyContractible_of_surjective [KanComplex X] (e : X ⟶ (ihom X).obj X)
    (he : Function.Surjective (mapπ₀ e)) : SimpliciallyContractible X :=
  diagonal_contractible e he

lemma SimpliciallyContractible.π₀_eq (hX : SimpliciallyContractible X) :
    ∃ x : X _⦋0⦌, π₀.mk (vtx (𝟙 X)) = π₀.mk (vtx (const x : X ⟶ X)) := by
  obtain ⟨x, ⟨H⟩⟩ := hX
  exact ⟨x, π₀_eq_of_homotopy H⟩

/-- In a Kan complex, a contraction is the same as exhibiting `X` as a homotopy retract of
`Δ[0]` (the homotopy can be reversed through the Kan mapping complex). -/
theorem simpliciallyContractible_iff_isHomotopyRetractOfPoint [KanComplex X] :
    SimpliciallyContractible X ↔ IsHomotopyRetractOfPoint X := by
  constructor
  · rintro ⟨x, ⟨H⟩⟩
    refine ⟨yonedaEquiv.symm x, ⟨?_⟩⟩
    rw [← const_eq_toPt_comp]
    exact homotopyOfEdge (nonempty_edge_of_π₀_eq (π₀_eq_of_homotopy H).symm).some
  · rintro ⟨r, ⟨H⟩⟩
    refine ⟨yonedaEquiv r, ⟨?_⟩⟩
    rw [← toPt_comp]
    exact homotopyOfEdge (nonempty_edge_of_π₀_eq (π₀_eq_of_homotopy H).symm).some

/-- A contractible simplicial set has exactly one component. -/
theorem SimpliciallyContractible.isConnected (hX : SimpliciallyContractible X) :
    X.IsConnected := by
  obtain ⟨x, ⟨H⟩⟩ := hX
  have hm := mapπ₀_eq_of_homotopy H
  rw [isConnected_iff]
  refine ⟨⟨fun c c' => ?_⟩, ⟨x⟩⟩
  have h₁ := congrFun hm c
  have h₂ := congrFun hm c'
  rw [mapπ₀_id_apply] at h₁ h₂
  rw [h₁, h₂]
  induction c using π₀.rec with | mk y =>
  induction c' using π₀.rec with | mk y' =>
  rfl

/-- A contractible simplicial set is weakly contractible (Kan-test sense of
`WeaklyContractible`). -/
theorem SimpliciallyContractible.weaklyContractible (hX : SimpliciallyContractible X) :
    WeaklyContractible X := by
  obtain ⟨x, hx⟩ := hX.π₀_eq
  exact weaklyContractible_of_contraction (yonedaEquiv.symm x)
    (by rw [toPt_comp, Equiv.apply_symm_apply]; exact hx)

/-- A contractible Kan complex is a contractible Kan complex in the trivial-fibration sense:
`X ⟶ *` has the right lifting property against all monomorphisms. -/
theorem SimpliciallyContractible.isContractibleKan [KanComplex X]
    (hX : SimpliciallyContractible X) : IsContractibleKan X := by
  obtain ⟨x, hx⟩ := hX.π₀_eq
  have hf : FreelyNull (𝟙 X) := ⟨x, hx⟩
  rw [isContractibleKan_iff_forall_extends]
  intro m b
  rw [extends_iff_freelyNull]
  simpa using hf.precomp b

/-- **Exact conclusion of the diagonal theorem**, with its standard consequences. -/
theorem diagonal_consequences [KanComplex X] (e : X ⟶ (ihom X).obj X)
    (he : Function.Surjective (mapπ₀ e)) :
    SimpliciallyContractible X ∧ IsHomotopyRetractOfPoint X ∧ X.IsConnected ∧
      WeaklyContractible X ∧ IsContractibleKan X := by
  have h := simpliciallyContractible_of_surjective e he
  exact ⟨h, simpliciallyContractible_iff_isHomotopyRetractOfPoint.1 h, h.isConnected,
    h.weaklyContractible, h.isContractibleKan⟩

/-- The map `X ⟶ X^X` sending a vertex to the constant map at it: the adjoint of the second
projection `X ⊗ X ⟶ X`. -/
noncomputable def constMap (X : SSet.{u}) : X ⟶ (ihom X).obj X := curry (snd X X)

lemma constMap_app (x : X _⦋0⦌) : (constMap X).app _ x = vtx (const x : X ⟶ X) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, vtx, Equiv.symm_apply_apply, constMap, ← curry_natural_left,
    whiskerLeft_snd, const_eq_toPt_comp, ← Category.assoc]
  congr 2
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Converse.** If `X` is simplicially contractible (no Kan hypothesis needed), the
constant-map map `X ⟶ X^X` is surjective on components. -/
theorem surjective_constMap (hX : SimpliciallyContractible X) :
    Function.Surjective (mapπ₀ (constMap X)) := by
  intro d
  obtain ⟨v, rfl⟩ := π₀.mk_surjective d
  obtain ⟨x, hx⟩ := hX.π₀_eq
  have hf : FreelyNull (𝟙 X) := ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hf.comp (ev v)
  refine ⟨π₀.mk z, ?_⟩
  rw [mapπ₀_mk, constMap_app, ← hz, Category.id_comp, vtx_ev]

/-- **The homotopy diagonal theorem, as an equivalence.** A Kan complex `X` admits a simplicial
map `X ⟶ X^X` surjective on connected components iff it is simplicially contractible. -/
theorem exists_surjective_iff_simpliciallyContractible [KanComplex X] :
    (∃ e : X ⟶ (ihom X).obj X, Function.Surjective (mapπ₀ e)) ↔ SimpliciallyContractible X :=
  ⟨fun ⟨e, he⟩ => diagonal_contractible e he, fun h => ⟨_, surjective_constMap h⟩⟩

end Contraction

/-! ### The homotopy analogue of a full retract -/

/-- The homotopy analogue of `Lambda.FullRetract`: evaluation `ev : X ⟶ X^X` and abstraction
`ab : X^X ⟶ X` with `ab ≫ ev` **homotopic** (not equal) to the identity of the mapping
complex. -/
structure HomotopyFullRetract (X : SSet.{u}) where
  ev : X ⟶ (ihom X).obj X
  ab : (ihom X).obj X ⟶ X
  htpy : SSet.Homotopy (ab ≫ ev) (𝟙 _)

namespace HomotopyFullRetract

variable {X : SSet.{u}}

/-- The evaluation of a homotopy full retract is surjective on components. -/
theorem surjective (R : HomotopyFullRetract X) : Function.Surjective (mapπ₀ R.ev) := fun c =>
  ⟨mapπ₀ R.ab c, by rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy R.htpy, mapπ₀_id_apply]⟩

/-- **A homotopy full retract on a Kan complex is simplicially contractible** (the homotopy
counterpart of `Lambda.FullRetract.unique`). -/
theorem contractible [KanComplex X] (R : HomotopyFullRetract X) : SimpliciallyContractible X :=
  diagonal_contractible R.ev R.surjective

end HomotopyFullRetract

/-! ### Contracting the mapping complex, and the converse for full retracts -/

lemma whiskerLeft_ι₀_inv (A F : SSet.{u}) :
    (A ◁ (ι₀ : F ⟶ F ⊗ Δ[1])) ≫ (α_ A F Δ[1]).inv = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀]
  · simp [ι₀]

lemma whiskerLeft_ι₁_inv (A F : SSet.{u}) :
    (A ◁ (ι₁ : F ⟶ F ⊗ Δ[1])) ≫ (α_ A F Δ[1]).inv = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]
  · simp [ι₁]

/-- Postcomposition with a homotopy is a homotopy of mapping complexes. -/
noncomputable def ihomMapHomotopy (A : SSet.{u}) {Y Z : SSet.{u}} {f g : Y ⟶ Z}
    (K : SSet.Homotopy f g) : SSet.Homotopy ((ihom A).map f) ((ihom A).map g) :=
  mkHomotopy (curry ((α_ A _ Δ[1]).inv ≫ ((ihom.ev A).app Y ▷ Δ[1]) ≫ K.h))
    (by rw [← curry_natural_left, ← Category.assoc, whiskerLeft_ι₀_inv, ι₀_comp_assoc, K.h₀,
      curry_natural_right, ← uncurry_id_eq_ev, curry_uncurry, Category.id_comp])
    (by rw [← curry_natural_left, ← Category.assoc, whiskerLeft_ι₁_inv, ι₁_comp_assoc, K.h₁,
      curry_natural_right, ← uncurry_id_eq_ev, curry_uncurry, Category.id_comp])

lemma ihom_map_const (A : SSet.{u}) {Y : SSet.{u}} (y : Y _⦋0⦌) :
    (ihom A).map (const y : Y ⟶ Y) = const (vtx (const y : A ⟶ Y)) := by
  apply uncurry_injective
  rw [show (ihom A).map (const y : Y ⟶ Y) = 𝟙 _ ≫ (ihom A).map (const y) from
    (Category.id_comp _).symm, uncurry_natural_right, comp_const,
    show (const (vtx (const y : A ⟶ Y)) : (ihom A).obj Y ⟶ _) =
      toPt _ ≫ yonedaEquiv.symm (vtx (const y : A ⟶ Y)) by rw [toPt_comp, Equiv.apply_symm_apply],
    uncurry_natural_left, vtx, Equiv.symm_apply_apply, uncurry_curry, comp_const, comp_const]

/-- **Converse for homotopy full retracts.** A simplicially contractible Kan complex carries a
homotopy full retract: `ev` is the constant-map map and `ab` is constant. -/
noncomputable def HomotopyFullRetract.ofContractible {X : SSet.{u}} [KanComplex X] (x : X _⦋0⦌)
    (K : SSet.Homotopy (𝟙 X) (const x)) : HomotopyFullRetract X where
  ev := constMap X
  ab := toPt _ ≫ yonedaEquiv.symm x
  htpy := by
    have H := ihomMapHomotopy X K
    rw [CategoryTheory.Functor.map_id, ihom_map_const] at H
    have e : toPt ((ihom X).obj X) ≫ yonedaEquiv.symm x ≫ constMap X =
        const (vtx (const x : X ⟶ X)) := by
      rw [yonedaEquiv_symm_comp, constMap_app, toPt_comp, Equiv.apply_symm_apply]
    rw [Category.assoc, e]
    exact homotopyOfEdge (nonempty_edge_of_π₀_eq (π₀_eq_of_homotopy H).symm).some

theorem nonempty_homotopyFullRetract_iff {X : SSet.{u}} [KanComplex X] :
    Nonempty (HomotopyFullRetract X) ↔ SimpliciallyContractible X :=
  ⟨fun ⟨R⟩ => R.contractible, fun ⟨x, ⟨K⟩⟩ => ⟨HomotopyFullRetract.ofContractible x K⟩⟩

end HomotopyDiagonal

end NaturalCoherence
