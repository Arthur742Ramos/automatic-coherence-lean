import NaturalCoherence.Universal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Uniform boundaries and the simplicial set of natural fillers

* `NatOp A S`: operations assigning to every chosen Kan complex `K` and input `x : A ⟶ U K` a map
  `S ⟶ U K`, commuting with **all strict maps**.  `NatOp.equiv`: evaluation at the universal
  input `(F A, ι_A)` is a bijection `NatOp A S ≃ (S ⟶ U F A)` (Yoneda).  In particular two
  natural operations agree iff they agree at the universal input (`NatOp.ext_iff_universal`).
* `UniformBoundary A n := ∂Δ[n] ⟶ U F A`, its value `b.eval K x = b ≫ x̄`, and the
  identification of natural boundary operations with uniform boundaries
  (`uniformBoundaryEquiv`).
* `NaturalFillers b m`: `m`-simplices of natural fillers of `b` — natural families on
  `Δ[n] ⊗ Δ[m]` restricting on `∂Δ[n] ⊗ Δ[m]` to `b.eval K x ∘ pr₁`.
  `naturalFillersEquiv`: they correspond to `m`-simplices of the strict fiber
  `fiber b = Fun(Δ[n], UFA) ×_{Fun(∂Δ[n], UFA)} {b}` (`fiberSimplexEquiv`), compatibly with all
  simplicial operators on the parameter (`naturalFillersEquiv_map`).
* `fiber b` is a Kan complex (possibly empty) for every `A`.
* If `U F A ⟶ *` is a trivial Kan fibration (`IsContractibleKan (free A).X`), then
  `fiber b ⟶ *` is a trivial Kan fibration (`fiber_contractible`); in particular a natural
  filler exists (`exists_naturalFiller`).
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra

open modelCategoryQuillen

universe u

namespace NaturalCoherence

variable {A : SSet.{u}}

lemma lift_self (A : SSet.{u}) : lift (free A) (unit A) = 𝟙 (free A) :=
  (lift_unique _ _ (𝟙 _) (by simp)).symm

/-! ### Natural operations and the Yoneda identification -/

/-- A natural operation with input shape `A` and output shape `S`. -/
structure NatOp (A S : SSet.{u}) : Type (u + 1) where
  /-- The value at a chosen Kan complex and an input. -/
  op : ∀ (K : ChosenKan.{u}) (_ : A ⟶ K.X), S ⟶ K.X
  /-- Strict naturality. -/
  nat : ∀ (K L : ChosenKan.{u}) (f : K ⟶ L) (x : A ⟶ K.X), op L (x ≫ f.hom) = op K x ≫ f.hom

@[ext]
lemma NatOp.ext' {S : SSet.{u}} {φ ψ : NatOp A S} (h : ∀ K x, φ.op K x = ψ.op K x) : φ = ψ := by
  cases φ; cases ψ; congr; funext K x; exact h K x

/-- **Yoneda.** Evaluation at the universal input `(F A, ι_A)`. -/
noncomputable def NatOp.equiv (A S : SSet.{u}) : NatOp A S ≃ (S ⟶ (free A).X) where
  toFun φ := φ.op (free A) (unit A)
  invFun g := ⟨fun K x => g ≫ (lift K x).hom, fun K L f x => by
    rw [← lift_comp_strict, ChosenKan.comp_hom, Category.assoc]⟩
  left_inv φ := by
    refine NatOp.ext' fun K x => ?_
    have := φ.nat (free A) K (lift K x) (unit A)
    rw [unit_lift] at this
    exact this.symm
  right_inv g := by
    change g ≫ (lift (free A) (unit A)).hom = g
    rw [lift_self]; rfl

@[simp]
lemma NatOp.equiv_symm_op (S : SSet.{u}) (g : S ⟶ (free A).X) (K : ChosenKan.{u})
    (x : A ⟶ K.X) : ((NatOp.equiv A S).symm g).op K x = g ≫ (lift K x).hom := rfl

/-- Every natural operation is the universal one pushed along the strict extension. -/
lemma NatOp.op_eq (S : SSet.{u}) (φ : NatOp A S) (K : ChosenKan.{u}) (x : A ⟶ K.X) :
    φ.op K x = φ.op (free A) (unit A) ≫ (lift K x).hom := by
  conv_lhs => rw [← (NatOp.equiv A S).symm_apply_apply φ]
  rfl

/-- **Equality at the universal input is necessary and sufficient.** -/
lemma NatOp.ext_iff_universal {S : SSet.{u}} {φ ψ : NatOp A S} :
    φ = ψ ↔ φ.op (free A) (unit A) = ψ.op (free A) (unit A) :=
  ⟨fun h => h ▸ rfl, fun h => (NatOp.equiv A S).injective h⟩

/-- Precomposition of a natural operation with a map of output shapes. -/
def NatOp.precomp {S S' : SSet.{u}} (θ : S' ⟶ S) (φ : NatOp A S) : NatOp A S' where
  op K x := θ ≫ φ.op K x
  nat K L f x := by rw [φ.nat, Category.assoc]

lemma NatOp.equiv_precomp {S S' : SSet.{u}} (θ : S' ⟶ S) (φ : NatOp A S) :
    NatOp.equiv A S' (φ.precomp θ) = θ ≫ NatOp.equiv A S φ := rfl

/-! ### Uniform boundaries -/

/-- A uniform boundary of dimension `n` and input shape `A`. -/
abbrev UniformBoundary (A : SSet.{u}) (n : ℕ) : Type u := (∂Δ[n] : SSet.{u}) ⟶ (free A).X

/-- The value of a uniform boundary at `x : A ⟶ U K`: postcomposition with the strict
extension. -/
noncomputable def UniformBoundary.eval {n : ℕ} (b : UniformBoundary A n) (K : ChosenKan.{u})
    (x : A ⟶ K.X) : (∂Δ[n] : SSet.{u}) ⟶ K.X :=
  b ≫ (lift K x).hom

lemma UniformBoundary.eval_strict {n : ℕ} (b : UniformBoundary A n) {K L : ChosenKan.{u}}
    (f : K ⟶ L) (x : A ⟶ K.X) : b.eval L (x ≫ f.hom) = b.eval K x ≫ f.hom := by
  simp only [eval, ← lift_comp_strict, ChosenKan.comp_hom, Category.assoc]

@[simp]
lemma UniformBoundary.eval_universal {n : ℕ} (b : UniformBoundary A n) :
    b.eval (free A) (unit A) = b := by
  simp [eval, lift_self]

/-- **Natural boundary operations are exactly uniform boundaries.** -/
noncomputable def uniformBoundaryEquiv (A : SSet.{u}) (n : ℕ) :
    NatOp A (∂Δ[n] : SSet.{u}) ≃ UniformBoundary A n :=
  NatOp.equiv A _

lemma uniformBoundaryEquiv_symm_op {n : ℕ} (b : UniformBoundary A n) (K : ChosenKan.{u})
    (x : A ⟶ K.X) : ((uniformBoundaryEquiv A n).symm b).op K x = b.eval K x := rfl

/-! ### Natural fillers and the strict fiber -/

variable {n : ℕ}

/-- The `m`-simplices of the simplicial set of natural fillers of `b`: natural families on
`Δ[n] ⊗ Δ[m]` restricting on `∂Δ[n] ⊗ Δ[m]` to `b.eval K x ∘ pr₁`. -/
structure NaturalFillers (b : UniformBoundary A n) (m : ℕ) : Type (u + 1) where
  /-- The underlying natural family. -/
  toNatOp : NatOp A (Δ[n] ⊗ Δ[m] : SSet.{u})
  /-- The boundary condition. -/
  bdry : ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X),
    (∂Δ[n].ι ▷ Δ[m]) ≫ toNatOp.op K x = fst _ _ ≫ b.eval K x

/-- The `m`-simplices of the strict fiber, described as maps out of `Δ[n] ⊗ Δ[m]`. -/
def FiberSimplex (b : UniformBoundary A n) (m : ℕ) : Type u :=
  { H : (Δ[n] ⊗ Δ[m] : SSet.{u}) ⟶ (free A).X // (∂Δ[n].ι ▷ Δ[m]) ≫ H = fst _ _ ≫ b }

/-- **Natural fillers are the strict fiber (parametrized Yoneda).** -/
noncomputable def naturalFillersEquiv (b : UniformBoundary A n) (m : ℕ) :
    NaturalFillers b m ≃ FiberSimplex b m where
  toFun F := ⟨F.toNatOp.op (free A) (unit A), by rw [F.bdry, b.eval_universal]⟩
  invFun H := ⟨(NatOp.equiv A _).symm H.1, fun K x => by
    rw [NatOp.equiv_symm_op, ← Category.assoc, H.2, Category.assoc]; rfl⟩
  left_inv F := by
    obtain ⟨φ, _⟩ := F
    dsimp only
    congr 1
    exact (NatOp.equiv A _).symm_apply_apply φ
  right_inv H := Subtype.ext ((NatOp.equiv A _).apply_symm_apply H.1)

/-- Simplicial operators on the parameter, for natural fillers. -/
def NaturalFillers.map {b : UniformBoundary A n} {m m' : ℕ} (θ : Δ[m'] ⟶ Δ[m])
    (F : NaturalFillers b m) : NaturalFillers b m' where
  toNatOp := F.toNatOp.precomp (Δ[n] ◁ θ)
  bdry K x := by
    change (∂Δ[n].ι ▷ Δ[m']) ≫ (Δ[n] ◁ θ) ≫ F.toNatOp.op K x = _
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, F.bdry, ← Category.assoc,
      whiskerLeft_fst]

/-- Simplicial operators on the parameter, for fiber simplices. -/
noncomputable def FiberSimplex.map {b : UniformBoundary A n} {m m' : ℕ} (θ : Δ[m'] ⟶ Δ[m])
    (H : FiberSimplex b m) : FiberSimplex b m' :=
  ⟨(Δ[n] ◁ θ) ≫ H.1, by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, H.2, ← Category.assoc,
      whiskerLeft_fst]⟩

/-- The identification commutes with all simplicial operators on the parameter. -/
lemma naturalFillersEquiv_map {b : UniformBoundary A n} {m m' : ℕ} (θ : Δ[m'] ⟶ Δ[m])
    (F : NaturalFillers b m) :
    naturalFillersEquiv b m' (F.map θ) = (naturalFillersEquiv b m F).map θ := rfl

/-! ### The strict fiber as a simplicial set -/

/-- The point `b` of `Fun(∂Δ[n], U F A)`. -/
noncomputable def fiberPt (b : UniformBoundary A n) :
    ⊤_ SSet.{u} ⟶ (ihom (∂Δ[n] : SSet.{u})).obj (free A).X :=
  curry (fst _ _ ≫ b)

lemma uncurry_fiberPt (b : UniformBoundary A n) : uncurry (fiberPt b) = fst _ _ ≫ b :=
  uncurry_curry _

/-- The strict fiber `Fun(Δ[n], UFA) ×_{Fun(∂Δ[n], UFA)} {b}` of restriction along the boundary
inclusion. -/
noncomputable abbrev fiber (b : UniformBoundary A n) : SSet.{u} :=
  pullback ((MonoidalClosed.pre ∂Δ[n].ι).app (free A).X) (fiberPt b)

/-- Maps `Δ[m] ⟶ fiber b` are exactly the fiber simplices. -/
noncomputable def fiberHomEquiv (b : UniformBoundary A n) (m : ℕ) :
    (Δ[m] ⟶ fiber b) ≃ FiberSimplex b m where
  toFun g := ⟨uncurry (g ≫ pullback.fst _ _), by
    rw [← uncurry_pre_app, Category.assoc, pullback.condition, ← Category.assoc,
      uncurry_natural_left, uncurry_fiberPt, ← Category.assoc, whiskerLeft_fst]⟩
  invFun H := pullback.lift (curry H.1) (terminal.from _) (by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, H.2, uncurry_natural_left, uncurry_fiberPt,
      ← Category.assoc, whiskerLeft_fst])
  left_inv g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · exact terminal.hom_ext _ _
  right_inv H := Subtype.ext (by
    change uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = H.1
    rw [pullback.lift_fst, uncurry_curry])

/-- The `m`-simplices of `fiber b` are the fiber simplices. -/
noncomputable def fiberSimplexEquiv (b : UniformBoundary A n) (m : ℕ) :
    (fiber b) _⦋m⦌ ≃ FiberSimplex b m :=
  SSet.yonedaEquiv.symm.trans (fiberHomEquiv b m)

/-- The fiber is a Kan complex (possibly empty), for every input shape `A`. -/
instance fiber_kanComplex (b : UniformBoundary A n) : KanComplex (fiber b) := by
  have : KanComplex (free A).X := ChosenKan.kanComplex _
  have h₀ : Fibration ((MonoidalClosed.pre ∂Δ[n].ι).app (free A).X) := inferInstance
  have h₁ : Fibration (pullback.snd ((MonoidalClosed.pre ∂Δ[n].ι).app (free A).X) (fiberPt b)) := by
    rw [HomotopicalAlgebra.fibration_iff, fibrations_eq] at h₀ ⊢
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback _ _) h₀
  have : IsFibrant (⊤_ SSet.{u}) := by
    rw [isFibrant_iff]
    have : IsIso (terminal.from (⊤_ SSet.{u})) := isIso_of_isTerminal terminalIsTerminal
      terminalIsTerminal _
    infer_instance
  exact isFibrant_of_fibration (pullback.snd _ _)

/-! ### Contractibility -/

/-- A simplicial set is a contractible Kan complex when its map to the point is a trivial Kan
fibration (right lifting property against all monomorphisms). -/
def IsContractibleKan (W : SSet.{u}) : Prop :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from W)

/-- A contractible Kan complex is a Kan complex. -/
lemma IsContractibleKan.kanComplex {W : SSet.{u}} (hW : IsContractibleKan W) : KanComplex W := by
  change IsFibrant W
  rw [isFibrant_iff, HomotopicalAlgebra.fibration_iff, fibrations_eq]
  exact MorphismProperty.antitone_rlp J_le_monomorphisms _ hW

/-- A contractible Kan complex is inhabited. -/
lemma IsContractibleKan.nonempty {W : SSet.{u}} (hW : IsContractibleKan W) :
    Nonempty (Δ[0] ⟶ W) := by
  have : Mono (Free.emptyTo (Δ[0] : SSet.{u})) := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    intro a; exact (a : PEmpty).elim
  have sq : CommSq (Free.emptyTo W) (Free.emptyTo (Δ[0] : SSet.{u})) (terminal.from W)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have := hW _ this
  exact ⟨sq.lift⟩

/-- Restriction `Fun(Δ[n], X) ⟶ Fun(∂Δ[n], X)` is a trivial Kan fibration when `X ⟶ *` is. -/
lemma pre_boundary_rlp {Z : SSet.{u}} (hX : IsContractibleKan Z) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre ∂Δ[n].ι).app Z) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  have key := (internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} ∂Δ[n] ∂Δ[m])
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom ∂Δ[n].ι (terminal.from Z)
      terminalIsTerminal)).1
  apply key
  rw [Subcomplex.unionProd.pushoutObjObj_ι]
  exact hX _ (inferInstance : Mono (Subcomplex.unionProd ∂Δ[n] ∂Δ[m]).ι)

/-- **Contractibility of the space of natural fillers.** If `U F A ⟶ *` is a trivial Kan
fibration, so is `fiber b ⟶ *`. -/
theorem fiber_contractible (b : UniformBoundary A n) (hX : IsContractibleKan (free A).X) :
    IsContractibleKan (fiber b) := by
  have h := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (IsPullback.of_hasPullback ((MonoidalClosed.pre ∂Δ[n].ι).app (free A).X) (fiberPt b))
    (pre_boundary_rlp hX)
  unfold IsContractibleKan
  convert h
  exact terminal.hom_ext _ _

/-- **Existence of a natural filler.** If `U F A ⟶ *` is a trivial Kan fibration, every uniform
boundary has a strictly natural filler: a natural operation `ω` with `∂ω(K, x) = b(K, x)` for
all chosen Kan complexes `K` and inputs `x`. -/
theorem exists_naturalFiller (b : UniformBoundary A n) (hX : IsContractibleKan (free A).X) :
    ∃ ω : NatOp A (Δ[n] : SSet.{u}), ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X),
      ∂Δ[n].ι ≫ ω.op K x = b.eval K x := by
  have sq : CommSq b ∂Δ[n].ι (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have := hX _ (inferInstance : Mono ∂Δ[n].ι)
  refine ⟨(NatOp.equiv A _).symm sq.lift, fun K x => ?_⟩
  rw [NatOp.equiv_symm_op, ← Category.assoc, sq.fac_left]
  rfl

end NaturalCoherence
