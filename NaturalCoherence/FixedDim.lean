import NaturalCoherence.Spheres

/-!
# Weak contractibility via homotopy classes, and natural fillers in a fixed dimension

## Bridge with weak contractibility in the homotopy-group sense

The definition `WeaklyContractible A` is the mapping-space `π₀` test. Here it is compared with the
standard notion "`A ⟶ Δ[0]` is a weak homotopy equivalence", in the combinatorial form: some
(equivalently, every) anodyne monomorphism `j : A ⟶ Z` into a Kan complex has `Z` nonempty,
connected, and with trivial homotopy classes `HomotopyClasses Z (n + 1) x` at every vertex `x`
and every `n`.

* `isContractibleKan_iff_homotopicallyTrivial`: for a Kan complex `Z`,
  `Z ⟶ *` lifts against all monomorphisms iff `KanHomotopicallyTrivial Z`.
* `weaklyContractible_iff_isContractibleKan_of_anodyne`: for **any** anodyne monomorphism
  `j : A ⟶ Z` into a Kan complex, `WeaklyContractible A ↔ IsContractibleKan Z`.
* `weaklyContractible_iff_homotopicallyTrivial_of_anodyne`,
  `weaklyContractible_iff_isWeakEquivToPoint`: the bridge.

This is *weak* contractibility. It is not contractibility of a realization, and geometric
realization is not used: the homotopy classes are the combinatorial ones of a Kan fibrant
replacement. The comparison of these with homotopy groups of `|A|` is not formalized.

## Natural fillers in a fixed dimension

For a uniform boundary `b : UniformBoundary A n` (a map `∂Δ[n] ⟶ U F A`), via the universal
instance (`exists_naturalFiller_iff`):

* `exists_naturalFiller_iff_freelyNull`: `b` has a strictly natural filler iff `b` is freely null
  in `Fun(∂Δ[n], U F A)`.
* `exists_naturalFiller_iff_pointed`: for `n + 1`, `b` is freely homotopic to a pointed sphere
  `sphere f` with `f : (U F A).PtSimplex n y`, and `b` has a filler iff `f` is null.
* `forall_exists_naturalFiller_iff_homotopyClasses`: **all** uniform `(n + 1)`-boundaries have
  strictly natural fillers iff `HomotopyClasses (U F A) n x` is trivial at every vertex `x`.
* `exists_naturalFiller_zero_iff`: in dimension `0`, a filler exists iff `A` has a vertex.
* `exists_naturalFiller_one_iff`: in dimension `1`, a filler exists iff the two endpoints of `b`
  lie in one component of `U F A`; `exists_naturalFiller_unit_one_iff` translates this to the
  input: for vertices `a₀ a₁` of `A`, the boundary `(a₀, a₁)` has a filler iff `a₀` and `a₁` lie
  in one component of `A`.

## Translating through the unit

* `mapπ₀_unit_bijective`: the unit `A ⟶ U F A` is a bijection on connected components (via maps to
  discrete chosen Kan complexes, all of which are strict: `toDiscHom`).
* `forall_exists_naturalFiller_one_iff_input`: all uniform `1`-boundaries have fillers iff `A` has
  at most one component.
* `forall_exists_naturalFiller_iff_homotopyClasses_unit`: all uniform `(n + 1)`-boundaries have
  fillers iff `HomotopyClasses (U F A) n (unit a)` is trivial for every vertex `a` of `A`.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra

open modelCategoryQuillen

universe u

namespace NaturalCoherence

/-! ### Contractible Kan complexes via homotopy classes -/

section Contractible

variable {Z : SSet.{u}}

/-- The (unique) map from the empty boundary `∂Δ[0]`. -/
def boundaryZeroTo (Z : SSet.{u}) : (∂Δ[0] : SSet.{u}) ⟶ Z where
  app _ := ↾fun x => False.elim (by obtain ⟨x, hx⟩ := x; simp at hx)
  naturality _ _ _ := by
    ext ⟨x, hx⟩
    simp at hx

lemma isContractibleKan_iff_forall_extends :
    IsContractibleKan Z ↔
      ∀ (m : ℕ) (b : (∂Δ[m] : SSet.{u}) ⟶ Z), ∃ σ : Δ[m] ⟶ Z, ∂Δ[m].ι ≫ σ = b := by
  constructor
  · intro hZ m b
    have sq : CommSq b ∂Δ[m].ι (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    have := hZ _ (inferInstance : Mono ∂Δ[m].ι)
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h
    unfold IsContractibleKan
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {b t} sq => ?_⟩
    obtain ⟨σ, hσ⟩ := h m b
    exact ⟨⟨{ l := σ, fac_left := hσ, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- A Kan complex is *homotopically trivial* if it is nonempty, connected, and all its homotopy
classes `HomotopyClasses Z (n + 1) x` (underlying sets of `πₙ₊₁(Z, x)`) are trivial, at every
vertex `x`. -/
def KanHomotopicallyTrivial (Z : SSet.{u}) : Prop :=
  Nonempty (Z _⦋0⦌) ∧ Subsingleton (π₀ Z) ∧
    ∀ (n : ℕ) (x : Z _⦋0⦌), Subsingleton (HomotopyClasses Z (n + 1) x)

/-- **Contractible Kan complexes are the homotopically trivial ones.** -/
theorem isContractibleKan_iff_homotopicallyTrivial [KanComplex Z] :
    IsContractibleKan Z ↔ KanHomotopicallyTrivial Z := by
  rw [isContractibleKan_iff_forall_extends]
  constructor
  · intro h
    exact ⟨(extends_zero_iff (boundaryZeroTo Z)).1 (h 0 _), forall_extends_one_iff.1 (h 1),
      fun n => forall_extends_iff_subsingleton.1 (h (n + 2))⟩
  · rintro ⟨h0, h1, h2⟩ m
    match m with
    | 0 => exact fun b => (extends_zero_iff b).2 h0
    | 1 => exact forall_extends_one_iff.2 h1
    | n + 2 => exact forall_extends_iff_subsingleton.2 (h2 n)

end Contractible

/-! ### The bridge for an arbitrary anodyne replacement -/

section Bridge

variable {A Z : SSet.{u}} [KanComplex Z] (j : A ⟶ Z) [Mono j] (hj : anodyneExtensions j)

include hj in
/-- Weak contractibility makes every anodyne Kan replacement contractible. -/
theorem isContractibleKan_of_anodyne (hA : WeaklyContractible A) : IsContractibleKan Z := by
  obtain ⟨c, hc⟩ := (hA Z).2 (π₀.mk (vtx j))
  induction c using π₀.rec with | mk c₀ =>
  rw [mapπ₀_mk] at hc
  set constR := ((MonoidalClosed.pre (toPt Z)).app Z).app _ c₀ with hconstR
  have hρ : mapπ₀ ((MonoidalClosed.pre j).app Z) (π₀.mk constR) =
      mapπ₀ ((MonoidalClosed.pre j).app Z) (π₀.mk (vtx (𝟙 Z))) := by
    simp only [mapπ₀_mk, pre_app_vtx, hconstR, ← pre_app_app_comp, Category.comp_id]
    rw [show j ≫ toPt Z = toPt A from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact hc
  have hid := mapπ₀_injective_of_rlp _ (pre_app_rlp_of_anodyne j hj) hρ
  unfold IsContractibleKan
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {b t} sq => ?_⟩
  have hb := congrArg (mapπ₀ ((MonoidalClosed.pre b).app Z)) hid
  simp only [mapπ₀_mk, pre_app_vtx, Category.comp_id, hconstR, ← pre_app_app_comp] at hb
  rw [show b ≫ toPt Z = ∂Δ[n].ι ≫ toPt Δ[n] from stdSimplex.isTerminalObj₀.hom_ext _ _,
    pre_app_app_comp] at hb
  obtain ⟨v, hv, -⟩ := exists_lift_of_π₀_eq ((MonoidalClosed.pre ∂Δ[n].ι).app Z)
    (((MonoidalClosed.pre (toPt Δ[n])).app Z).app _ c₀) hb.symm
  have hfac : ∂Δ[n].ι ≫ ev v = b := by
    rw [← ev_pre_app, hv, ev_vtx]
  exact ⟨⟨{ l := ev v, fac_left := hfac, fac_right := terminal.hom_ext _ _ }⟩⟩

instance kanComplex_emptySSet : KanComplex (Free.emptySSet.{u}) := by
  rw [KanComplex.iff]
  intro n i f _
  exact ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _
    (stdSimplex.const n 0 (Opposite.op ⦋0⦌)) : PEmpty).elim

omit [KanComplex Z] [Mono j] in
include hj in
/-- The source of an anodyne map into a nonempty simplicial set is nonempty. -/
lemma nonempty_vertices_of_anodyne (z : Z _⦋0⦌) : Nonempty (A _⦋0⦌) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hE : Fibration (terminal.from (Free.emptySSet.{u})) := by
    change IsFibrant _
    infer_instance
  have sq : CommSq (toEmptyOfIsEmpty hne) j (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have := hj _ ((HomotopicalAlgebra.fibration_iff _).1 hE)
  exact (sq.lift.app _ z : PEmpty).elim

omit [KanComplex Z] [Mono j] in
include hj in
/-- Conversely, a contractible anodyne Kan replacement makes the input weakly contractible. -/
theorem weaklyContractible_of_isContractibleKan_of_anodyne (hR : IsContractibleKan Z) :
    WeaklyContractible A := by
  obtain ⟨r₀⟩ := hR.nonempty
  obtain ⟨a⟩ := nonempty_vertices_of_anodyne j hj (yonedaEquiv r₀)
  have hcontr : π₀.mk (vtx (𝟙 Z)) = π₀.mk (vtx (toPt Z ≫ r₀)) := by
    obtain ⟨γ⟩ := nonempty_edge_of_rlp _ (ihom_map_toPt_rlp Z hR)
      (e₀ := vtx (𝟙 Z)) (e₁ := vtx (toPt Z ≫ r₀))
      (Edge.ofEq (Edge.id _) rfl (by
        rw [ihom_map_vtx, ihom_map_vtx]
        congr 1))
    exact π₀.sound γ
  intro W _
  have hW : Fibration (terminal.from W) := by
    change IsFibrant W
    infer_instance
  constructor
  · intro c c' h
    induction c using π₀.rec with | mk u =>
    induction c' using π₀.rec with | mk u' =>
    have := congrArg (mapπ₀ ((MonoidalClosed.pre (yonedaEquiv.symm a)).app W)) h
    simp only [mapπ₀_mk] at this
    rw [← vtx_ev u, ← vtx_ev u', pre_app_vtx, pre_app_vtx, pre_app_vtx, pre_app_vtx,
      ← Category.assoc, ← Category.assoc,
      show yonedaEquiv.symm a ≫ toPt A = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp, Category.id_comp] at this
    simpa only [vtx_ev] using this
  · intro c
    induction c using π₀.rec with | mk w =>
    have sq : CommSq (ev w) j (terminal.from W) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have := hj _ ((HomotopicalAlgebra.fibration_iff _).1 hW)
    refine ⟨π₀.mk (vtx (r₀ ≫ sq.lift)), ?_⟩
    have h₁ := congrArg (mapπ₀ ((MonoidalClosed.pre j).app W))
      (congrArg (mapπ₀ ((ihom Z).map sq.lift)) hcontr)
    simp only [mapπ₀_mk, ihom_map_vtx, pre_app_vtx, Category.id_comp, sq.fac_left,
      vtx_ev] at h₁
    rw [mapπ₀_mk, pre_app_vtx, h₁, Category.assoc, ← Category.assoc j (toPt Z),
      show j ≫ toPt Z = toPt A from stdSimplex.isTerminalObj₀.hom_ext _ _]

include hj in
/-- For any anodyne monomorphism `j : A ⟶ Z` into a Kan complex,
`WeaklyContractible A ↔ IsContractibleKan Z`. -/
theorem weaklyContractible_iff_isContractibleKan_of_anodyne :
    WeaklyContractible A ↔ IsContractibleKan Z :=
  ⟨isContractibleKan_of_anodyne j hj, weaklyContractible_of_isContractibleKan_of_anodyne j hj⟩

include hj in
/-- **Bridge with homotopy classes.** For any anodyne monomorphism `j : A ⟶ Z` into a Kan complex,
`A` is weakly contractible iff `Z` is nonempty, connected, and has trivial homotopy classes in
every positive dimension at every vertex. -/
theorem weaklyContractible_iff_homotopicallyTrivial_of_anodyne :
    WeaklyContractible A ↔ KanHomotopicallyTrivial Z :=
  (weaklyContractible_iff_isContractibleKan_of_anodyne j hj).trans
    isContractibleKan_iff_homotopicallyTrivial

end Bridge

/-- **Weak contractibility in the homotopy-group sense**: `A ⟶ Δ[0]` is a weak homotopy
equivalence, i.e. some anodyne monomorphism `A ⟶ Z` into a Kan complex (a Kan fibrant
replacement) has `Z` homotopically trivial. -/
def IsWeakEquivToPoint (A : SSet.{u}) : Prop :=
  ∃ (Z : SSet.{u}) (_ : KanComplex Z) (j : A ⟶ Z) (_ : Mono j),
    anodyneExtensions j ∧ KanHomotopicallyTrivial Z

/-- **The bridge.** The mapping-space `π₀` test `WeaklyContractible A` is equivalent to `A ⟶ Δ[0]`
being a weak homotopy equivalence in the homotopy-group sense. -/
theorem weaklyContractible_iff_isWeakEquivToPoint {A : SSet.{u}} :
    WeaklyContractible A ↔ IsWeakEquivToPoint A :=
  ⟨fun h => ⟨_, inferInstance, unit A, inferInstance, unit_anodyne A,
      (weaklyContractible_iff_homotopicallyTrivial_of_anodyne (unit A) (unit_anodyne A)).1 h⟩,
    fun ⟨_, _, j, _, hj, hZ⟩ =>
      (weaklyContractible_iff_homotopicallyTrivial_of_anodyne j hj).2 hZ⟩

/-- The notion does not depend on the replacement: if `A ⟶ Δ[0]` is a weak equivalence, **every**
anodyne Kan replacement of `A` is homotopically trivial. -/
theorem IsWeakEquivToPoint.homotopicallyTrivial {A Z : SSet.{u}} (hA : IsWeakEquivToPoint A)
    [KanComplex Z] (j : A ⟶ Z) [Mono j] (hj : anodyneExtensions j) :
    KanHomotopicallyTrivial Z :=
  (weaklyContractible_iff_homotopicallyTrivial_of_anodyne j hj).1
    (weaklyContractible_iff_isWeakEquivToPoint.2 hA)

/-! ### Natural fillers in a fixed dimension -/

section NaturalFillers

variable {A : SSet.{u}} {n : ℕ}

/-- **Fixed-`n` lifting statement.** A uniform boundary has a strictly natural filler iff it is
freely null in `Fun(∂Δ[n], U F A)`. -/
theorem exists_naturalFiller_iff_freelyNull (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔ FreelyNull b :=
  (exists_naturalFiller_iff b).trans (extends_iff_freelyNull b)

/-- **All uniform `n`-boundaries at once.** Every uniform boundary of the fixed dimension `n` has
a strictly natural filler iff `U F A ⟶ *` lifts against the single inclusion `∂Δ[n] ⟶ Δ[n]`. -/
theorem forall_exists_naturalFiller_iff_extends :
    (∀ b : UniformBoundary A n, ∃ ω, IsNaturalFiller b ω) ↔
      ∀ b : (∂Δ[n] : SSet.{u}) ⟶ (free A).X, ∃ σ : Δ[n] ⟶ (free A).X, ∂Δ[n].ι ≫ σ = b :=
  forall_congr' fun b => exists_naturalFiller_iff b

/-- **A specified boundary of dimension `n + 1`.** It is freely homotopic in
`Fun(∂Δ[n + 1], U F A)` to a pointed sphere `sphere f`, `f : (U F A).PtSimplex n y`, and it has a
strictly natural filler iff `f` is related to the constant simplex. -/
theorem exists_naturalFiller_iff_pointed (b : UniformBoundary A (n + 1)) :
    ∃ (y : (free A).X _⦋0⦌) (f : (free A).X.PtSimplex n y),
      π₀.mk (vtx (sphere f)) = π₀.mk (vtx b) ∧
        ((∃ ω, IsNaturalFiller b ω) ↔
          Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const)) := by
  obtain ⟨y, f, h, hiff⟩ := extends_iff_pointed b
  exact ⟨y, f, h, (exists_naturalFiller_iff b).trans hiff⟩

/-- **Homotopy-group criterion.** All uniform boundaries of dimension `n + 1` have strictly natural
fillers iff the homotopy classes `HomotopyClasses (U F A) n x` (the underlying set of
`πₙ(U F A, x)`) are trivial at every vertex `x` of `U F A`. -/
theorem forall_exists_naturalFiller_iff_homotopyClasses :
    (∀ b : UniformBoundary A (n + 1), ∃ ω, IsNaturalFiller b ω) ↔
      ∀ x : (free A).X _⦋0⦌, Subsingleton (HomotopyClasses (free A).X n x) :=
  forall_exists_naturalFiller_iff_extends.trans forall_extends_iff_subsingleton

lemma nonempty_vertices_of_free (r : (free A).X _⦋0⦌) : Nonempty (A _⦋0⦌) :=
  nonempty_vertices_of_anodyne (unit A) (unit_anodyne A) r

/-- **Dimension `0`.** A uniform `0`-boundary has a strictly natural filler iff `A` has a vertex. -/
theorem exists_naturalFiller_zero_iff (b : UniformBoundary A 0) :
    (∃ ω, IsNaturalFiller b ω) ↔ Nonempty (A _⦋0⦌) := by
  rw [exists_naturalFiller_iff, extends_zero_iff]
  exact ⟨fun ⟨r⟩ => nonempty_vertices_of_free r, fun ⟨a⟩ => ⟨(unit A).app _ a⟩⟩

/-- **Dimension `1`.** A uniform `1`-boundary has a strictly natural filler iff its two endpoints
lie in the same connected component of `U F A`. -/
theorem exists_naturalFiller_one_iff (b : UniformBoundary A 1) :
    (∃ ω, IsNaturalFiller b ω) ↔ π₀.mk (boundaryOneSrc b) = π₀.mk (boundaryOneTgt b) :=
  (exists_naturalFiller_iff b).trans (extends_one_iff b)

/-- All uniform `1`-boundaries have strictly natural fillers iff `U F A` has at most one
component. -/
theorem forall_exists_naturalFiller_one_iff :
    (∀ b : UniformBoundary A 1, ∃ ω, IsNaturalFiller b ω) ↔ Subsingleton (π₀ (free A).X) :=
  forall_exists_naturalFiller_iff_extends.trans forall_extends_one_iff

end NaturalFillers

/-! ### Components of the input and of its free replacement -/

section Components

/-- Any two vertices of a simplex lie in the same connected component. -/
lemma π₀_mk_map_eq {X : SSet.{u}} {m : SimplexCategory} (x : X.obj (Opposite.op m))
    (a b : ⦋0⦌ ⟶ m) : π₀.mk (X.map a.op x) = π₀.mk (X.map b.op x) := by
  wlog hab : a.toOrderHom 0 ≤ b.toOrderHom 0 generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  let e : ⦋1⦌ ⟶ m := stdSimplex.objEquiv.{0} (stdSimplex.edge.{0} m.len _ _ hab)
  refine π₀.sound (Edge.mk (X.map e.op x) ?_ ?_)
  · change X.map (SimplexCategory.δ 1).op (X.map e.op x) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext i
    fin_cases i
    rfl
  · change X.map (SimplexCategory.δ 0).op (X.map e.op x) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext i
    fin_cases i
    rfl

/-- The map from a simplicial set to the discrete simplicial set on its components. -/
noncomputable def toDiscπ₀ (X : SSet.{u}) : X ⟶ disc (π₀ X) where
  app m := ↾fun x => π₀.mk (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)
  naturality m m' θ := by
    ext x
    change π₀.mk (X.map (SimplexCategory.const ⦋0⦌ m'.unop 0).op (X.map θ x)) =
      π₀.mk (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp]
    exact π₀_mk_map_eq x _ _

lemma toDiscπ₀_app_zero {X : SSet.{u}} (x : X _⦋0⦌) : (toDiscπ₀ X).app _ x = π₀.mk x := by
  change π₀.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext _ _
    (by ext i; fin_cases i; rfl), op_id, Functor.map_id_apply]

/-- In a discrete simplicial set, vertices in one component are equal. -/
lemma disc_eq_of_π₀_eq {T : Type u} {t t' : (disc T) _⦋0⦌} (h : π₀.mk t = π₀.mk t') : t = t' := by
  have := congrArg (π₀.lift (X := disc T) (fun s => (s : T))
    (fun s₀ s₁ e => e.src_eq.symm.trans e.tgt_eq)) h
  simpa only [π₀.lift_mk] using this

variable {A : SSet.{u}}

/-- Components of the input inject into components of `U F A`. -/
theorem mapπ₀_unit_injective : Function.Injective (mapπ₀ (unit A)) := by
  intro c c' h
  induction c using π₀.rec with | mk a =>
  induction c' using π₀.rec with | mk a' =>
  let q := (lift (discKan (π₀ A)) (toDiscπ₀ A)).hom
  have hq := unit_lift (discKan (π₀ A)) (toDiscπ₀ A)
  have := disc_eq_of_π₀_eq (congrArg (mapπ₀ q) h)
  have e₁ := congrArg (fun f => f.app _ a) hq
  have e₂ := congrArg (fun f => f.app _ a') hq
  simp only [comp_app] at e₁ e₂
  rw [← toDiscπ₀_app_zero, ← toDiscπ₀_app_zero]
  exact e₁.symm.trans (this.trans e₂)

/-- **Dimension `1`, translated to the input.** For vertices `a₀ a₁` of `A`, the uniform boundary
`(a₀, a₁)` (the unit applied to the two endpoints) has a strictly natural filler iff `a₀` and `a₁`
lie in the same connected component of `A`. -/
theorem exists_naturalFiller_unit_one_iff (a₀ a₁ : A _⦋0⦌) :
    (∃ ω, IsNaturalFiller (BoundaryOne.desc ((unit A).app _ a₀) ((unit A).app _ a₁)) ω) ↔
      π₀.mk a₀ = π₀.mk a₁ := by
  rw [exists_naturalFiller_one_iff, boundaryOneSrc_desc, boundaryOneTgt_desc]
  constructor
  · intro h
    exact mapπ₀_unit_injective (by simpa only [mapπ₀_mk] using h)
  · intro h
    simpa only [mapπ₀_mk] using congrArg (mapπ₀ (unit A)) h

/-- The map of discrete simplicial sets induced by a function. -/
def discMap {T T' : Type u} (φ : T → T') : disc T ⟶ disc T' where
  app _ := ↾φ

/-- Two maps `Δ[n + 1] ⟶ disc T` that agree on a horn are equal. -/
lemma disc_hom_ext_horn {T : Type u} {n : ℕ} {i : Fin (n + 2)} (f₁ f₂ : Δ[n + 1] ⟶ disc T)
    (h : Λ[n + 1, i].ι ≫ f₁ = Λ[n + 1, i].ι ≫ f₂) : f₁ = f₂ := by
  apply yonedaEquiv.injective
  let y := horn.face.{u} i (i.succAbove 0) (Fin.succAbove_ne i 0)
  have h₁ := congrArg (fun f : Δ[n + 1] ⟶ disc T => f.app _ (Λ[n + 1, i].ι.app _ y))
    (eq_discConst f₁)
  have h₂ := congrArg (fun f : Δ[n + 1] ⟶ disc T => f.app _ (Λ[n + 1, i].ι.app _ y))
    (eq_discConst f₂)
  have := congrArg (fun f : (Λ[n + 1, i] : SSet.{u}) ⟶ disc T => f.app _ y) h
  exact h₁.symm.trans (this.trans h₂)

/-- Every simplicial map into a discrete chosen Kan complex is strict. -/
def toDiscHom (K : ChosenKan.{u}) {T : Type u} (g : K.X ⟶ disc T) : K ⟶ discKan T where
  hom := g
  strict h := disc_hom_ext_horn _ _ (by
    rw [ChosenKan.fill_spec_assoc, (discKan T).fill_spec])

/-- Every component of `U F A` contains the image of a vertex of `A`. -/
theorem mapπ₀_unit_surjective : Function.Surjective (mapπ₀ (unit A)) := by
  intro c
  induction c using π₀.rec with | mk r =>
  let P : π₀ (free A).X → ULift.{u} Prop :=
    fun c => ULift.up (c ∈ Set.range (mapπ₀ (unit A)))
  let χ : (free A).X ⟶ disc (ULift.{u} Prop) := toDiscπ₀ _ ≫ discMap P
  have hχ : toDiscHom (free A) χ = toDiscHom (free A) (discConst _ (ULift.up True)) := by
    apply hom_ext_of_unit
    ext m a
    change P (π₀.mk ((free A).X.map _ ((unit A).app m a))) = ULift.up True
    rw [← NatTrans.naturality_apply (unit A)]
    simp only [P]
    congr 1
    exact eq_true ⟨_, mapπ₀_mk _ _⟩
  have := congrArg (fun f => f.hom.app _ r) hχ
  change P ((toDiscπ₀ _).app _ r) = ULift.up True at this
  rw [toDiscπ₀_app_zero] at this
  have h' : π₀.mk r ∈ Set.range (mapπ₀ (unit A)) := by
    have := congrArg ULift.down this
    simp only [P] at this
    rw [this]
    trivial
  exact h'

/-- The unit induces a bijection on connected components. -/
theorem mapπ₀_unit_bijective : Function.Bijective (mapπ₀ (unit A)) :=
  ⟨mapπ₀_unit_injective, mapπ₀_unit_surjective⟩

/-- **All uniform `1`-boundaries, translated to the input.** Every uniform `1`-boundary has a
strictly natural filler iff `A` has at most one connected component. -/
theorem forall_exists_naturalFiller_one_iff_input :
    (∀ b : UniformBoundary A 1, ∃ ω, IsNaturalFiller b ω) ↔ Subsingleton (π₀ A) := by
  rw [forall_exists_naturalFiller_one_iff]
  exact (Equiv.ofBijective _ mapπ₀_unit_bijective).subsingleton_congr.symm

/-- **Homotopy-group criterion at base points from the input.** All uniform boundaries of
dimension `n + 1` have strictly natural fillers iff `HomotopyClasses (U F A) n (unit a)` is trivial
for every vertex `a` of `A` (the unit reaches every component of `U F A`). -/
theorem forall_exists_naturalFiller_iff_homotopyClasses_unit {n : ℕ} :
    (∀ b : UniformBoundary A (n + 1), ∃ ω, IsNaturalFiller b ω) ↔
      ∀ a : A _⦋0⦌, Subsingleton (HomotopyClasses (free A).X n ((unit A).app _ a)) := by
  rw [forall_exists_naturalFiller_iff_homotopyClasses]
  refine ⟨fun h a => h _, fun h x => ?_⟩
  obtain ⟨c, hc⟩ := mapπ₀_unit_surjective (π₀.mk x)
  induction c using π₀.rec with | mk a =>
  exact subsingleton_homotopyClasses_of_π₀_eq hc (h a)

end Components

end NaturalCoherence
