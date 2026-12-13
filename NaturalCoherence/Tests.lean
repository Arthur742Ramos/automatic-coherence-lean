import NaturalCoherence

/-!
# Tests for the natural-coherence tranche

Each `example` instantiates an exported theorem at a concrete input shape, so that a change that
weakens a statement (for instance by adding a hypothesis) breaks this file.  Run with
`lake env lean NaturalCoherence/Tests.lean`.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence.Tests

universe u

/-- Weak contractibility alone (no hypothesis on `U F A`) gives natural fillers. -/
example (A : SSet.{u}) (hA : WeaklyContractible A) (n : ℕ) (b : UniformBoundary A n) :
    ∃ ω : NatOp A (Δ[n] : SSet.{u}), ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X),
      ∂Δ[n].ι ≫ ω.op K x = b.eval K x :=
  exists_naturalFiller_of_weaklyContractible hA b

/-- Over the input `Δ[3]`, every uniform `2`-boundary has a natural filler at degree zero. -/
example (b : UniformBoundary (Δ[3] : SSet.{u}) 2) : Nonempty (NaturalFillers b 0) :=
  nonempty_naturalFillers_zero (weaklyContractible_stdSimplex 3) b

/-- Over the input `Λ[2, 1]`, every `∂Δ[4]`-family of natural fillers of a uniform `1`-boundary
extends to a `Δ[4]`-family. -/
example (b : UniformBoundary (Λ[2, 1] : SSet.{u}) 1) (σ : (∂Δ[4] : SSet.{u}) ⟶ fiber b) :
    ∃ τ : Δ[4] ⟶ fiber b, ∂Δ[4].ι ≫ τ = σ :=
  fiber_extend weaklyContractible_horn_two_one b σ

/-- Any two natural fillers over the input `Δ[1]` are joined by a natural homotopy. -/
example (b : UniformBoundary (Δ[1] : SSet.{u}) 2) (F₀ F₁ : NaturalFillers b 0) :
    ∃ H : NaturalFillers b 1, H.map (stdSimplex.δ 1) = F₀ ∧ H.map (stdSimplex.δ 0) = F₁ :=
  exists_naturalFillers_one (weaklyContractible_stdSimplex 1) b F₀ F₁

/-- The bridge is an equivalence. -/
example (A : SSet.{u}) : WeaklyContractible A ↔ IsContractibleKan (free A).X :=
  weaklyContractible_iff_isContractibleKan_free

/-- The obstruction is genuine: two points are not weakly contractible. -/
example : ¬ WeaklyContractible (∂Δ[1] : SSet.{u}) := not_weaklyContractible_boundaryOne

/-- … and for them some uniform boundary has no natural filler. -/
example : ∃ (n : ℕ) (b : UniformBoundary (∂Δ[1] : SSet.{u}) n),
    ∀ ω, ¬ IsNaturalFiller b ω :=
  exists_boundary_without_naturalFiller not_weaklyContractible_boundaryOne

/-- The discrete chosen Kan complex fills horns by constants. -/
example (n : ℕ) (i : Fin (n + 2)) (h : (Λ[n + 1, i] : SSet.{u}) ⟶ disc (ULift.{u} Bool)) :
    ∃ t, (discKan (ULift.{u} Bool)).fill h = discConst _ t :=
  ⟨_, rfl⟩

/-- Ordinary naturality forces factorization through the input. -/
example (A S : SSet.{u}) (s : S ⟶ A) : OrdNatOp.equiv A S (OrdNatOp.ofHom s) = s :=
  (OrdNatOp.equiv A S).right_inv s

/-- The inner `2`-horn: strict natural fillers everywhere, no ordinary filler. -/
example : (∀ (n : ℕ) (b : UniformBoundary (Λ[2, 1] : SSet.{u}) n), IsContractibleKan (fiber b)) ∧
    ¬ ∃ ω : OrdNatOp (Λ[2, 1] : SSet.{u}) Δ[2], ∀ K x, Λ[2, 1].ι ≫ ω.op K x = x :=
  horn_two_one_strict_vs_ordinary

/-- The chosen-filler operation is a strictly natural filler of the inner horn that is not
ordinarily natural. -/
example : ¬ ∃ ω' : OrdNatOp (Λ[2, 1] : SSet.{u}) Δ[2], ω'.toNatOp = strictHornFiller 1 1 :=
  strict_not_ordinary_horn_two_one.2 _ (strictHornFiller_spec 1 1)

/-! ### Fixed-dimension obstruction -/

/-- A specified uniform `2`-boundary over `∂Δ[1]` has a filler iff it is freely null. -/
example (b : UniformBoundary (∂Δ[1] : SSet.{u}) 2) :
    (∃ ω, IsNaturalFiller b ω) ↔ FreelyNull b :=
  exists_naturalFiller_iff_freelyNull b

/-- The fixed-dimension homotopy-group criterion in the Kan complex `BZ`, for `∂Δ[2]`. -/
example : (∀ b : (∂Δ[2] : SSet.{u}) ⟶ BZ.{u}, ∃ σ : Δ[2] ⟶ BZ, ∂Δ[2].ι ≫ σ = b) ↔
    ∀ x : BZ.{u} _⦋0⦌, Subsingleton (HomotopyClasses BZ.{u} 1 x) :=
  forall_extends_iff_subsingleton

/-- Dimension `1` over two points: the boundary `(a₀, a₁)` fills iff `a₀ ∼ a₁` in the input. -/
example (a₀ a₁ : (∂Δ[1] : SSet.{u}) _⦋0⦌) :
    (∃ ω, IsNaturalFiller (BoundaryOne.desc ((unit _).app _ a₀) ((unit _).app _ a₁)) ω) ↔
      π₀.mk a₀ = π₀.mk a₁ :=
  exists_naturalFiller_unit_one_iff a₀ a₁

/-- All uniform `3`-boundaries over `Λ[2, 1]` fill, so `π₂` of `U F Λ[2, 1]` vanishes at every
base point coming from the input. -/
example (a : (Λ[2, 1] : SSet.{u}) _⦋0⦌) :
    Subsingleton (HomotopyClasses (free (Λ[2, 1] : SSet.{u})).X 2 ((unit _).app _ a)) :=
  forall_exists_naturalFiller_iff_homotopyClasses_unit.1
    (fun _ => exists_naturalFiller_of_weaklyContractible weaklyContractible_horn_two_one _) a

/-- The bridge: `Δ[3] ⟶ Δ[0]` is a weak homotopy equivalence in the homotopy-group sense. -/
example : IsWeakEquivToPoint (Δ[3] : SSet.{u}) :=
  weaklyContractible_iff_isWeakEquivToPoint.1 (weaklyContractible_stdSimplex 3)

/-- … and so the free replacement of `Δ[3]` is homotopically trivial. -/
example : KanHomotopicallyTrivial (free (Δ[3] : SSet.{u})).X :=
  (weaklyContractible_iff_homotopicallyTrivial_of_anodyne _ (unit_anodyne _)).1
    (weaklyContractible_stdSimplex 3)

/-! ### The circle -/

/-- The boundary `(e, e, ℓ)` over the circle has no strictly natural filler. -/
example : ¬ ∃ ω, IsNaturalFiller circleBoundary.{u} ω :=
  not_exists_naturalFiller_circleBoundary

/-- Its faces are the constant edge twice and the loop. -/
example : SSet.boundary.ι 2 ≫ circleBoundary.{u} = circle.loop ≫ unit _ :=
  boundary.IsCompatible.ι_desc _ 2

/-- The circle is not weakly contractible, so not every uniform boundary over it fills. -/
example : ¬ IsWeakEquivToPoint circle.{u} :=
  fun h => not_weaklyContractible_circle (weaklyContractible_iff_isWeakEquivToPoint.2 h)

/-- **Circle, dimension 3.** Every uniform 3-boundary over the circle has a strictly natural
filler, with no hypothesis. -/
example (b : UniformBoundary circle.{u} 3) :
    ∃ ω : NatOp circle.{u} (Δ[3] : SSet.{u}), ∀ (K : ChosenKan.{u}) (x : circle.{u} ⟶ K.X),
      ∂Δ[3].ι ≫ ω.op K x = b.eval K x :=
  forall_exists_naturalFiller_circle_three b

/-- … and `π₂ (U F circle)` vanishes at every input vertex. -/
example (a : circle.{u} _⦋0⦌) :
    Subsingleton (HomotopyClasses (free circle.{u}).X 2 ((unit _).app _ a)) :=
  subsingleton_homotopyClasses_two_circle a

/-! ### Natural fixed-recipe tetrahedra -/

section Recipes

open HigherLambdaModel.Lambda ChosenKan

/-- The mixed-whiskering tetrahedron at the circle's base point with reflexive data: its `d₁`
face is the chosen `symmPath2 (associatorPath2 _ _ _)` of `K`, and it is strictly natural. -/
example (K L : ChosenKan.{0}) (f : K ⟶ L) (x : circle.{0} ⟶ K.X) :
    let a : (free circle.{0}).toNKan.Obj := (unit circle).app _ (yonedaEquiv circle.base)
    let ρ := (free circle.{0}).toNKan.reflPath a
    K.toNKan.face 2 1 (mixedFiller ρ ((free circle).toNKan.reflPath2 ρ) ρ K x).simplex =
        (K.toNKan.symmPath2 (K.toNKan.associatorPath2 ((liftN K x).path ρ) ((liftN K x).path ρ)
          ((liftN K x).path ρ))).simplex ∧
      f.hom.app _ (mixedFiller ρ ((free circle).toNKan.reflPath2 ρ) ρ K x).simplex =
        (mixedFiller ρ ((free circle).toNKan.reflPath2 ρ) ρ L (x ≫ f.hom)).simplex :=
  ⟨(mixedFiller _ _ _ K x).face1, mixedFiller_strict _ _ _ f x⟩

/-- The mixed and pentagon uniform boundaries have strictly natural fillers for any data in
`U F A`. -/
example (A : SSet.{0}) {a b c d e : (free A).toNKan.Obj}
    (p : (free A).toNKan.PathSpace a b) (q q' : (free A).toNKan.PathSpace b c)
    (η : (free A).toNKan.Path2 q q') (r : (free A).toNKan.PathSpace c d)
    (s : (free A).toNKan.PathSpace d e) :
    (∃ ω, IsNaturalFiller (mixedBoundary p η r) ω) ∧
      ∃ ω, IsNaturalFiller (pentagonBoundary p q r s) ω :=
  ⟨(mixedBoundary_naturalFiller p η r).imp fun _ h => h.1,
    (pentagonBoundary_naturalFiller p q r s).imp fun _ h => h.1⟩

end Recipes

/-! ### Closing gaps -/

/-- No horn of dimension `≥ 2` has an ordinarily natural filler; `Λ[1, i]` does. -/
example (n : ℕ) (i : Fin (n + 2)) :
    (∃ ω : OrdNatOp (Λ[n + 1, i] : SSet.{u}) Δ[n + 1], ∀ K x, Λ[n + 1, i].ι ≫ ω.op K x = x) ↔
      n = 0 :=
  exists_ordinaryHornFiller_iff_eq_zero n i

/-- `π₁` of the free circle is `ℤ` at every vertex; `circleCoc` is a weak equivalence. -/
example (x : (free circle.{u}).X _⦋0⦌) :
    Function.Bijective (Cover.windClass circleCoc.{u} (x := x)) ∧
      Function.Bijective (Cover.mapπ₁ circleCoc.{u} (x := x)) :=
  ⟨windClass_bijective_circle x, circleCoc_weakEquiv.2.1 x⟩

section Shapes

open HigherLambdaModel.Lambda

/-- The mixed tetrahedron on arbitrary data of any `K`, with exact faces, strictly natural. -/
example (K L : ChosenKan.{0}) (g : K ⟶ L) {a b c d : K.toNKan.Obj}
    (α : K.toNKan.PathSpace a b) {β γ : K.toNKan.PathSpace b c} (η : K.toNKan.Path2 β γ)
    (δ : K.toNKan.PathSpace c d) :
    K.toNKan.face 2 1 (MixedData.filler α η δ).simplex =
        (K.toNKan.symmPath2 (K.toNKan.associatorPath2 α γ δ)).simplex ∧
      g.hom.app _ (MixedData.filler α η δ).simplex =
        (MixedData.filler ((ChosenKan.Hom.toN g).path α) ((ChosenKan.Hom.toN g).path2 η)
          ((ChosenKan.Hom.toN g).path δ)).simplex :=
  ⟨(MixedData.filler α η δ).face1, MixedData.filler_strict g α η δ⟩

/-- The pentagon 3-cell on arbitrary paths of any `K`. -/
example (K : ChosenKan.{0}) {a b c d e : K.toNKan.Obj} (p : K.toNKan.PathSpace a b)
    (q : K.toNKan.PathSpace b c) (r : K.toNKan.PathSpace c d) (s : K.toNKan.PathSpace d e) :
    K.toNKan.face 2 2 (PathData.filler p q r s).simplex =
      (K.toNKan.pentagonInnerRightFrontPath2 p q r s).simplex :=
  (PathData.filler p q r s).face2

end Shapes

section UnitalStructural

open HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital

/-- A strict map sends the selected 2-cell of a decorated route with formal units interleaved
with two leaf actions (actions, then unit deletion and an associator) to the selected 2-cell
of the transported route. -/
example (K L : ChosenKan.{0}) (g : K ⟶ L) {a b c : K.toNKan.Obj}
    {p p' : K.toNKan.PathSpace a b} {q q' : K.toNKan.PathSpace b c}
    (H : K.toNKan.Path2 p p') (G : K.toNKan.Path2 q q') :
    let D : Decorated (Expr.node (.node (.leaf p) .unit) (.leaf q)) (.node (.leaf p') (.leaf q')) :=
      .trans (.leaves (.node (.node (.leaf H) .unit) (.leaf G)))
        (.structural (.trans (.assoc _ _ _) (.right _ (.unitL _))))
    (selectedDecorated ((ChosenKan.Hom.toN g).mapDecorated D)).simplex =
      g.hom.app _ (selectedDecorated D).simplex :=
  ChosenKan.selectedDecorated_strict g _

end UnitalStructural

end NaturalCoherence.Tests
