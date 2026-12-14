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
/-! ### Representing shapes, natural tetrahedra at arbitrary data, tracks -/

section Shapes

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan ChosenKan Shape

/-- Both representing shapes are weakly contractible, so every uniform boundary over them, of
every dimension, has a strictly natural filler. -/
example (n : ℕ) (b : UniformBoundary Mixed n) (b' : UniformBoundary Spine n) :
    (∃ ω : NatOp Mixed (Δ[n] : SSet.{0}), IsNaturalFiller b ω) ∧
      ∃ ω : NatOp Spine (Δ[n] : SSet.{0}), IsNaturalFiller b' ω :=
  ⟨exists_naturalFiller_of_weaklyContractible Mixed.weaklyContractible b,
    exists_naturalFiller_of_weaklyContractible Spine.weaklyContractible b'⟩

/-- The mixed shape classifies native data: the classifying map of `D` reads back `α`, `η`, `δ`
on the left edge, the pinched triangle and the right edge. -/
example (K : ChosenKan.{0}) (D : ChosenKan.MixedData K) :
    SSet.yonedaEquiv (Mixed.left ≫ K.mixedEquiv.symm D) = D.α.simplex ∧
      SSet.yonedaEquiv (Mixed.tri ≫ K.mixedEquiv.symm D) = D.η.simplex ∧
      SSet.yonedaEquiv (Mixed.right ≫ K.mixedEquiv.symm D) = D.δ.simplex := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mixedEquiv_α, Equiv.apply_symm_apply]
  · rw [← mixedEquiv_η, Equiv.apply_symm_apply]
  · rw [← mixedEquiv_δ, Equiv.apply_symm_apply]

/-- The four spine edges of `Δ[4]`, as native data in `U F Δ[4]`: the classified paths are the
images of the edges `{0,1}, {1,2}, {2,3}, {3,4}` under the unit. -/
example :
    let D := (free (Δ[4] : SSet.{0})).spineEquiv (Spine.toStdSimplex ≫ unit _)
    D.p.simplex = (unit _).app _ (stdSimplex.edge 4 0 1 (by decide)) ∧
      D.s.simplex = (unit _).app _ (stdSimplex.edge 4 3 4 (by decide)) := by
  refine ⟨?_, ?_⟩
  · rw [spineEquiv_p, ← Category.assoc, SSet.yonedaEquiv_comp, Spine.toStdSimplex,
      Spine.e₀_desc]
  · rw [spineEquiv_s, ← Category.assoc, SSet.yonedaEquiv_comp, Spine.toStdSimplex,
      Spine.e₃_desc]

/-- The glued mixed boundary has, as its face `d₁`, exactly the recipe track at the universal
data, and its value at `(K, x)` is the glued boundary at the data classified by `x`. -/
example (K : ChosenKan.{0}) (x : Mixed ⟶ K.X) :
    SSet.boundary.ι 1 ≫ mixedGlued = SSet.yonedaEquiv.symm mixedUniv.track.simplex ∧
      mixedGlued.eval K x = (K.mixedEquiv x).boundary :=
  ⟨mixedUniv.boundary_face1, mixedGlued_eval K x⟩

/-- **Pentagon at the spine of `Δ[4]`.** For any natural filler of the glued pentagon boundary,
its value at the spine of `Δ[4]` (in `U F Δ[4]`) is a `Path3` whose face `d₂` is the chosen front
`2`-cell of those four edges, and it is carried by any strict map to the value at the transported
edges. -/
example {ω : NatOp Spine (Δ[3] : SSet.{0})} (hω : IsNaturalFiller pentagonGlued ω)
    (L : ChosenKan.{0}) (f : free (Δ[4] : SSet.{0}) ⟶ L) :
    let D := (free (Δ[4] : SSet.{0})).spineEquiv (Spine.toStdSimplex ≫ unit _)
    (free _).toNKan.face 2 2 (pentagonCellOf hω _ D).simplex =
        ((free _).toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s).simplex ∧
      f.hom.app _ (pentagonCellOf hω _ D).simplex = (pentagonCellOf hω L (D.map f)).simplex :=
  ⟨(pentagonCellOf hω _ _).face2, pentagonCellOf_strict hω f _⟩

/-- **Mixed tetrahedra at arbitrary data**, any natural filler: exact faces and strictness. -/
example {ω : NatOp Mixed (Δ[3] : SSet.{0})} (hω : IsNaturalFiller mixedGlued ω)
    (K L : ChosenKan.{0}) (f : K ⟶ L) (D : ChosenKan.MixedData K) :
    K.toNKan.face 2 1 (mixedTetOf hω K D).simplex = D.track.simplex ∧
      K.toNKan.face 2 3 (mixedTetOf hω K D).simplex =
        (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).simplex ∧
      f.hom.app _ (mixedTetOf hω K D).simplex = (mixedTetOf hω L (D.map f)).simplex :=
  ⟨(mixedTetOf hω K D).face1, (mixedTetOf hω K D).face3, mixedTetOf_strict hω f D⟩

/-- **Track criterion, positive and negative directions.** The prescribed tetrahedron with face
`d₁ = θ` exists exactly when `θ` has the recipe track; e.g. for `θ` the recipe track itself, and,
conversely, any such tetrahedron forces a `3`-cell from the recipe track to `θ`. -/
example (K : ChosenKan.{0}) (D : ChosenKan.MixedData K)
    (θ : K.toNKan.Path2 (K.toNKan.compPath D.α (K.toNKan.compPath D.γ D.δ))
      (K.toNKan.compPath (K.toNKan.compPath D.α D.γ) D.δ))
    (T : K.toNKan.Tetrahedron (K.toNKan.reflPath2 (K.toNKan.reflPath D.d)).toTriangle
      θ.toTriangle
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).toTriangle
      (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).toTriangle) :
    Nonempty (MixedTet D) ∧ Nonempty (K.toNKan.Path3 D.track θ) :=
  ⟨(D.track_criterion D.track).2 rfl,
    (VerticalClasses.equal_iff_path3 _ _ _).1 ((D.track_criterion θ).1 ⟨T⟩)⟩

/-- Track criterion after transport (a restatement of the criterion at `D.map f` through
`vmap_track`): the transported recipe track is the recipe track at the transported data. -/
example (K L : ChosenKan.{0}) (f : K ⟶ L) (D : ChosenKan.MixedData K) :
    Nonempty (MixedTet (D.map f)) :=
  (D.track_criterion_map f (D.map f).track).2 (D.vmap_track f)

/-- Transport of tracks is a functor on local groupoids: identities, composites and inverses. -/
example (K L : ChosenKan.{0}) (f : K ⟶ L) {a b : K.toNKan.Obj}
    {p q r : K.toNKan.PathSpace a b} (α : VerticalClasses.Hom _ p q)
    (β : VerticalClasses.Hom _ q r) :
    (Hom.toN f).vmap (VerticalClasses.identity _ p) = VerticalClasses.identity _ _ ∧
      (Hom.toN f).vmap (VerticalClasses.compose _ α β) =
        VerticalClasses.compose _ ((Hom.toN f).vmap α) ((Hom.toN f).vmap β) ∧
      (Hom.toN f).vmap (VerticalClasses.inverse _ α) =
        VerticalClasses.inverse _ ((Hom.toN f).vmap α) :=
  ⟨NKan.Hom.vmap_identity _ p, NKan.Hom.vmap_compose _ α β, NKan.Hom.vmap_inverse _ α⟩

/-- **Pentagon track criterion**: a `3`-cell from the front `2`-cell to `θ` exists iff `θ` has the
identity track; in particular to `reflPath2`. -/
example (K : ChosenKan.{0}) (D : ChosenKan.PentagonData K) : Nonempty (PentagonCell D) :=
  (D.track_criterion _).2 rfl

/-- **Reference-free track criterion.** At any native Kan complex, the outer-horn tetrahedron
realises the track read off from `d₀, d₂, d₃`; and any tetrahedron with `d₁ = β` forces a `3`-cell
from that track to `β`, while one with a different track is excluded. -/
example (K : NKan) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    (γ : K.Path2 p12 p13) (β : K.Path2 p02 p03)
    (τ2 : K.Triangle p01 p03 p13) (τ3 : K.Triangle p01 p02 p12) :
    Nonempty (K.Tetrahedron γ.toTriangle (TrackCriterion.hornTrack K γ τ2 τ3).toTriangle τ2 τ3) ∧
      (Nonempty (K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) →
        Nonempty (K.Path3 (TrackCriterion.hornTrack K γ τ2 τ3) β)) ∧
      (IsEmpty (K.Path3 (TrackCriterion.hornTrack K γ τ2 τ3) β) →
        IsEmpty (K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3)) := by
  refine ⟨⟨TrackCriterion.hornTetrahedron K γ τ2 τ3⟩, fun h => ?_, fun h => ?_⟩
  · exact (VerticalClasses.equal_iff_path3 _ _ _).1
      ((TrackCriterion.nonempty_tetrahedron_iff_hornTrack K).1 h)
  · refine ⟨fun T => h.false (Classical.choice ?_)⟩
    exact (VerticalClasses.equal_iff_path3 _ _ _).1
      ((TrackCriterion.nonempty_tetrahedron_iff_hornTrack K).1 ⟨T⟩)

/-- **The mixed recipe tracks agree**: the track read off from the mixed faces `d₀, d₂, d₃` is
joined by a `3`-cell to the recipe track `symmPath2 (associatorPath2 α γ δ)`. -/
example (K : ChosenKan.{0}) (D : ChosenKan.MixedData K) :
    Nonempty (K.toNKan.Path3 (TrackCriterion.hornTrack _
      (K.toNKan.reflPath2 (K.toNKan.reflPath D.d))
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).toTriangle
      (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).toTriangle) D.track) :=
  (VerticalClasses.equal_iff_path3 _ _ _).1 D.hornTrack_eq

/-- **The pentagon front tracks agree**: the track read off from `d₀, d₂, d₃` is trivial. -/
example (K : ChosenKan.{0}) (D : ChosenKan.PentagonData K) :
    Nonempty (K.toNKan.Path3 (TrackCriterion.hornTrack _
      (K.toNKan.reflPath2 (K.toNKan.reflPath D.e))
      (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s).toTriangle
      (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s))).toTriangle)
      (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s)))) :=
  (VerticalClasses.equal_iff_path3 _ _ _).1 D.hornTrack_eq

end Shapes

/-! ### Bridges between the two representing-shape interfaces -/

section Bridges

open HigherLambdaModel.Lambda ChosenKan

/-- Both raw representing shapes are isomorphic to the canonical ones and weakly contractible. -/
example : Nonempty (MixedData.shape ≅ Shape.Mixed) ∧ Nonempty (PathData.shape ≅ Shape.Spine) ∧
    WeaklyContractible MixedData.shape ∧ WeaklyContractible PathData.shape :=
  ⟨⟨MixedData.shapeIso⟩, ⟨PathData.shapeIso⟩, MixedData.shape_weaklyContractible,
    PathData.shape_weaklyContractible⟩

/-- The raw classification factors through the canonical one along the isomorphism. -/
example (X : SSet.{0}) (f : MixedData.shape ⟶ X) :
    MixedData.equiv X f = MixedData.classify X (MixedData.shapeIso.inv ≫ f) :=
  MixedData.equiv_eq_classify f

/-- The fillers of `Shapes.lean` are natural fillers of the glued boundaries of
`ShapeTetrahedra.lean`, and `mixedTetOf` / `pentagonCellOf` at them return those fillers. -/
example (K : ChosenKan.{0}) (D : ChosenKan.MixedData K) (E : ChosenKan.PentagonData K) :
    IsNaturalFiller mixedGlued mixedFillerOp ∧ IsNaturalFiller pentagonGlued pentagonFillerOp ∧
      (mixedTetOf isNaturalFiller_mixedFillerOp K D).simplex =
        (NaturalCoherence.MixedData.filler D.α D.η D.δ).simplex ∧
      (pentagonCellOf isNaturalFiller_pentagonFillerOp K E).simplex =
        (NaturalCoherence.PathData.filler E.p E.q E.r E.s).simplex :=
  ⟨isNaturalFiller_mixedFillerOp, isNaturalFiller_pentagonFillerOp, mixedTetOf_fillerOp K D,
    pentagonCellOf_fillerOp K E⟩

/-- The `_simplex_` recipe lemmas are literally the canonical ones. -/
example : @NKan.Hom.transPath2_simplex_map = @NKan.Hom.transPath2_map := rfl
example : @NKan.Hom.invPath_simplex_map = @NKan.Hom.invPath_map := rfl
example : @NKan.Hom.rightInverseTriangle_simplex_map = @NKan.Hom.rightInverseTriangle_map := rfl

end Bridges

/-! ### `K(ℤ, 2)`: unequal tracks and `π₂` of the carrier -/

section KZ2

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open scoped Topology

/-- `KZ2` is a Kan complex (Mathlib sense). -/
example : KanComplex KZ2.{0} := inferInstance

/-- An explicit unequal pair of parallel `2`-tracks at the vertex of `KZ2Kan`. -/
example : IsEmpty (KZ2Kan.Path3 (KZ2Kan.reflPath2 (KZ2Kan.reflPath KZ2Kan.vertex))
    (KZ2Kan.mkPath2 _ _ 1)) :=
  KZ2Kan.isEmpty_path3_reflPath2_one _

/-- `Path3` existence is equality of the carried integers. -/
example (p q : KZ2Kan.PathSpace KZ2Kan.vertex KZ2Kan.vertex) (m n : ℤ) :
    Nonempty (KZ2Kan.Path3 (KZ2Kan.mkPath2 p q m) (KZ2Kan.mkPath2 p q n)) ↔ m = n := by
  rw [KZ2Kan.nonempty_path3_iff, KZ2Kan.val_mkPath2, KZ2Kan.val_mkPath2]

/-- Mathlib's `π_ 2` of the carrier is `ℤ`, as a group, and is nontrivial. -/
noncomputable example : π_ 2 _ (KZ2Kan.toSimplicialSet.realizedVertex KZ2Kan.vertex) ≃*
    Multiplicative ℤ :=
  KZ2Kan.pi2MulEquivInt _

example : Nontrivial (π_ 2 _ (KZ2Kan.toSimplicialSet.realizedVertex KZ2Kan.vertex)) :=
  KZ2Kan.nontrivial_pi2 _

/-- The `π₂`-difference of the unequal pair is `1 ∈ ℤ`, in particular not the identity. -/
example : KZ2Kan.pi2EquivInt KZ2Kan.vertex
    (KZ2Kan.trackDiffPi2
      (VerticalClasses.ofPath2 KZ2Kan (KZ2Kan.mkPath2 (KZ2Kan.reflPath KZ2Kan.vertex) _ 1))
      (VerticalClasses.ofPath2 KZ2Kan (KZ2Kan.reflPath2 (KZ2Kan.reflPath KZ2Kan.vertex)))) =
    1 := by
  rw [KZ2Kan.pi2EquivInt_trackDiffPi2, KZ2Kan.trackVal_ofPath2, KZ2Kan.trackVal_ofPath2,
    KZ2Kan.val_mkPath2, KZ2Kan.val_reflPath2]
  rfl

/-- The negative decorated-route test of `EqualDurationUnitalDecoratedTests` holds
unconditionally in `KZ2Kan`. -/
example : IsEmpty (KZ2Kan.Path3
    (EqualDuration.Unital.selectedDecorated
      (EqualDuration.Unital.Tests.withLoop
        (KZ2Kan.mkPath2 (KZ2Kan.reflPath KZ2Kan.vertex) (KZ2Kan.reflPath KZ2Kan.vertex) 1)))
    (EqualDuration.Unital.selectedDecorated
      (EqualDuration.Unital.Tests.withoutLoop (KZ2Kan.reflPath KZ2Kan.vertex)))) :=
  EqualDuration.Unital.Tests.loop_no_path3 _ (KZ2Kan.classOf_realizedPath2_ne _ one_ne_zero)

end KZ2

section KA2

open HigherLambdaModel.Lambda.ExtensionalKan
open scoped Topology

/-- `K(A, 2)` for `A = ZMod 2` (with `2`-torsion) is a Kan complex. -/
example : KanComplex (KA2.{0} (ZMod 2)) := inferInstance

/-- `Path3` existence is equality of labels, for any `A`. -/
example (A : Type) [AddCommGroup A] (p q : (KA2Kan A).PathSpace (KA2Kan.vertex A) (KA2Kan.vertex A))
    (m n : A) :
    Nonempty ((KA2Kan A).Path3 (KA2Kan.mkPath2 p q m) (KA2Kan.mkPath2 p q n)) ↔ m = n := by
  rw [KA2Kan.nonempty_path3_iff, KA2Kan.val_mkPath2, KA2Kan.val_mkPath2]

/-- `π₂` of the carrier of `K(ZMod 2, 2)` is `ZMod 2`, as a group. -/
noncomputable example : π_ 2 _ ((KA2Kan (ZMod 2)).toSimplicialSet.realizedVertex
    (KA2Kan.vertex (ZMod 2))) ≃* Multiplicative (ZMod 2) :=
  KA2Kan.pi2MulEquiv _

/-- An unequal pair with a `2`-torsion label. -/
example : IsEmpty ((KA2Kan (ZMod 2)).Path3
    ((KA2Kan (ZMod 2)).reflPath2 ((KA2Kan (ZMod 2)).reflPath (KA2Kan.vertex _)))
    (KA2Kan.mkPath2 _ _ (1 : ZMod 2))) :=
  KA2Kan.isEmpty_path3_reflPath2 _ one_ne_zero

/-- The specialization to `ℤ` is `KZ2`, and its `π₂` isomorphism is the `KZ2Kan` one. -/
example : KA2Kan ℤ = KZ2Kan := KA2Kan.int_eq
example (a : KZ2Kan.Obj) : KA2Kan.pi2MulEquiv (A := ℤ) a = KZ2Kan.pi2MulEquivInt a :=
  KA2Kan.pi2MulEquiv_int a

end KA2

section GNerveProduct

open HigherLambdaModel.Lambda.ExtensionalKan GAKan

/-- The product is a Kan complex for a nonabelian group. -/
example : KanComplex (GA (Equiv.Perm (Fin 3)) ℤ) := inferInstance

/-- For an arbitrary `b`, the chosen comparison triangle of `g, h` carries `b g h`, and the
associator carries `δb`. -/
example (G A : Type) [Group G] [AddCommGroup A] (b : G → G → A) {u v w x : (GAKan b).Obj}
    (p : (GAKan b).PathSpace u v) (q : (GAKan b).PathSpace v w) (r : (GAKan b).PathSpace w x) :
    lab b ((GAKan b).associatorPath2 p q r).simplex =
      b (gv b q.simplex) (gv b r.simplex) - b (gv b p.simplex * gv b q.simplex) (gv b r.simplex) +
        b (gv b p.simplex) (gv b q.simplex * gv b r.simplex) -
          b (gv b p.simplex) (gv b q.simplex) :=
  lab_associatorPath2 p q r

/-- The integer example: the associator at `(1, 1, 1)` carries `2`. -/
example : lab Example.b ((Example.K).associatorPath2 (Example.edge 1) (Example.edge 1)
    (Example.edge 1)).simplex = 2 :=
  Example.lab_associator_one

end GNerveProduct

section SemanticLambda

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan NaturalCoherence.Lambda
open HigherLambdaModel.Lambda.Term

/-- A full retract on `ℕ` is impossible (it would make `ℕ` a singleton). -/
example (R : FullRetract ℕ) : False := by
  haveI := R.subsingleton
  exact absurd (Subsingleton.elim (0 : ℕ) 1) (by decide)

/-- Converse: `Unit` carries a full extensional retract; `Bool` carries none. -/
example : Nonempty (FullExtRetract Unit) := (nonempty_fullExtRetract_iff Unit).2 ⟨inferInstance⟩
example : ¬ Nonempty (FullRetract Bool) := fun h => by
  obtain ⟨u⟩ := (nonempty_fullRetract_iff Bool).1 h
  exact absurd (u.uniq true ▸ u.uniq false ▸ rfl : true = false) (by decide)

/-- Every reflexive Kan complex has exactly one object; the point is extensional. -/
example (K : ReflexiveKanComplex) : Nonempty (Unique K.Obj) := ⟨reflexiveObjUnique K⟩
example : ∃ E : ExtensionalKanComplex, E.toKanComplex = pointKan :=
  (exists_extensional_iff pointKan).2 ⟨inferInstance⟩

/-- The repository's `M[N]` is the clean β-instantiation. -/
example (M N : Term) : M[N] = inst (cons N var) M := subst0_eq_inst N M

/-- Church–Rosser and separation, for the repository's relations. -/
example (M N : Term) (h : BetaEtaConv M N) : ∃ P, BetaEtaClosure M P ∧ BetaEtaClosure N P :=
  church_rosser h
example : ¬ BetaEtaConv Term.tru Term.fls := tru_not_conv_fls
example : ¬ BetaEtaConv Term.I Term.K := I_not_conv_K
example : ¬ BetaEtaConv Term.zero Term.one := zero_not_conv_one

/-- A concrete common reduct: `I K` and `K` meet at `K`. -/
example : ∃ P, BetaEtaClosure (Term.app Term.I Term.K) P ∧ BetaEtaClosure Term.K P := by
  have h : BetaEtaConv (Term.app Term.I Term.K) Term.K :=
    BetaEtaConv.step (BetaEtaStep.beta (BetaStep.beta (var 0) Term.K)) (BetaEtaConv.refl _)
  exact church_rosser h

/-- The full semantics identifies `tru` and `fls` (here in the point), which are not
convertible; completeness fails. -/
example : TheoryEq pointExtensional Term.tru Term.fls ∧ ¬ BetaEtaConv Term.tru Term.fls :=
  full_not_separating _
example : ¬ ∀ M N : Term, TheoryEq pointExtensional M N → BetaEtaConv M N :=
  full_not_complete _

/-- Lawvere, and the conditional order obstruction for the path order of a Kan complex. -/
example {X : Type} (R : AdmRetract X) (g : X → X) (hg : R.Adm fun x => g (R.ev x x)) :
    ∃ x, g x = x := R.lawvere g hg
example (K : KanComplex) (R : OrderedAdmRetract K.Obj) (h : R.le = pathRel K) :
    Subsingleton K.Obj := kan_pathRel_collapse K R h
example : ¬ ∀ f, constRetract.Adm f := constRetract_not_forall_adm

/-- Restricted models: β-soundness for the repository's `BetaStep` in any model, βη-soundness
in extensional ones, and the full instance is the repository's `interpret`. -/
example {X : Type} (𝓜 : AdmLambdaModel X) (M N : Term) (ρ : ℕ → X) :
    𝓜.den (Term.app (Term.lam M) N) ρ = 𝓜.den (M[N]) ρ :=
  𝓜.betaStep_sound (BetaStep.beta M N) ρ
example {X : Type} (𝓜 : ExtAdmLambdaModel X) (M N : Term) (h : BetaEtaConv M N)
    (ρ : ℕ → X) : 𝓜.den M ρ = 𝓜.den N ρ := 𝓜.conv_sound h ρ
example (K : ReflexiveKanComplex) (M : Term) (ρ : ℕ → K.Obj) :
    (fullModel K).den M ρ = interpret K ρ M := den_fullModel K M ρ

/-- The βη term model is complete and separating, and its admissible class is proper. -/
example (M N : Term) :
    termModel.den M generic = termModel.den N generic ↔ BetaEtaConv M N :=
  termModel_complete M N
example : termModel.den Term.tru generic ≠ termModel.den Term.fls generic :=
  termModel_separates generic
example : termModel.den (Term.app Term.I Term.K) generic = termModel.den Term.K generic :=
  (termModel_complete _ _).2
    (BetaEtaConv.step (BetaEtaStep.beta (BetaStep.beta (var 0) Term.K)) (BetaEtaConv.refl _))
example : ¬ ∀ f, termModel.Adm f := termModel_not_forall_adm

end SemanticLambda

section LambdaKanBridge

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open HigherLambdaModel.Lambda.HigherTerms NaturalCoherence.Lambda NaturalCoherence.LambdaKan

/-- A root β-step, interpreted in any extensional Kan complex, is the degenerate edge. -/
example (X : ExtensionalKanComplex) (M N : Term) (ρ : Valuation X.toReflexiveKanComplex) :
    (betaEtaStep_in_Theory1 X _ _ (BetaEtaStep.beta (BetaStep.beta M N)) ρ).simplex =
      (X.reflPath (pt X)).simplex :=
  betaStep_root_simplex X M N ρ

/-- The actual two-step list is interpreted by `e ⋆ (e ⋆ e)` (reflexive recursion, step edge on
the left, terminal reflexivity innermost). -/
example (X : ExtensionalKanComplex) (ρ : Valuation X.toReflexiveKanComplex) :
    (reductionSeq_in_Theory1 X Diamond.route₂ ρ).simplex =
      (X.compPath (X.reflPath (pt X))
        (X.compPath (X.reflPath (pt X)) (X.reflPath (pt X)))).simplex :=
  reductionSeq_simplex X _ ρ

example : Diamond.route₁ ≠ Diamond.route₂ := Diamond.route₁_ne_route₂

/-- With `A = ℤ` and constant choice `1`, the structural-versus-one-shot comparison of an actual
two-step list carries `-2`. -/
example (ρ : Valuation (KA2E ℤ 1).toReflexiveKanComplex) :
    KA2c.val ((reductionSeq_in_eq_in_Theory2 (KA2E ℤ 1) Diamond.route₁) ρ).simplex = -2 := by
  erw [val_reductionSeq_in_eq]
  rfl

/-- The balanced diamond carries `0` whatever the choice; the unbalanced one carries `c`. -/
example (ρ : Valuation (KA2E ℤ 5).toReflexiveKanComplex) :
    KA2c.val ((homotopy2_in_Theory2 (KA2E ℤ 5) Diamond.cell) ρ).simplex = 0 := by
  erw [val_diamond]
  rfl
example (ρ : Valuation (KA2E ℤ 5).toReflexiveKanComplex) :
    KA2c.val ((homotopy2_in_Theory2 (KA2E ℤ 5) Unbalanced.cellI) ρ).simplex = 5 := by
  erw [val_diamond]
  rfl

/-- `A = ℤ`, `c = 1`: the unbalanced diamond is not trivial; with the normalized `c = 0` it is. -/
example (ρ : Valuation (KA2E ℤ 1).toReflexiveKanComplex) :
    ¬ Nonempty ((KA2E ℤ 1).Path3 ((homotopy2_in_Theory2 (KA2E ℤ 1) Unbalanced.cellI) ρ)
      (eqPath2 (Y := KA2c ℤ 1) (KA2c.path_eq _ _))) :=
  fun h => one_ne_zero ((Unbalanced.cellI_trivial_iff ρ).1 h)
example (ρ : Valuation (KA2E ℤ 0).toReflexiveKanComplex) :
    Nonempty ((KA2E ℤ 0).Path3 ((homotopy2_in_Theory2 (KA2E ℤ 0) Unbalanced.cellK) ρ)
      (eqPath2 (Y := KA2c ℤ 0) (KA2c.path_eq _ _))) :=
  (Unbalanced.cellK_trivial_iff ρ).2 rfl

/-- `A = ZMod 2`: the balanced diamond is trivial; the unbalanced one is not for `c = 1`. -/
example (ρ : Valuation (KA2E (ZMod 2) 1).toReflexiveKanComplex) :
    ¬ Nonempty ((KA2E (ZMod 2) 1).Path3
      ((homotopy2_in_Theory2 (KA2E (ZMod 2) 1) Unbalanced.cellI) ρ)
      (eqPath2 (Y := KA2c (ZMod 2) 1) (KA2c.path_eq _ _))) :=
  fun h => absurd ((Unbalanced.cellI_trivial_iff ρ).1 h) (by decide)

/-- The classical filler choice of `K(ℤ, 2)` is a constant choice. -/
example : KA2Kan ℤ = KA2c ℤ (classicalChoice ℤ) := KA2Kan_eq_KA2c ℤ

/-- A `1`-horn in the term-indexed disjoint union is filled, in the component of its vertex. -/
example (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d) (d : TM) :
    let Λ : Horn (TKan A c).toSimplicialSet 0 0 :=
      { missing_le := by omega, facet := fun _ _ => vertex A c d, compatibility := trivial }
    (TKan A c).face 0 1 ((TKan A c).fill Λ) = vertex A c d ∧ ((TKan A c).fill Λ).1 = d :=
  ⟨sigmaKan_fill_spec _ (by omega) (by omega), rfl⟩

/-- Vertices are βη-classes, compatibly with the term model. -/
example (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d) (M N : Term) :
    termVertex A c M = termVertex A c N ↔ BetaEtaConv M N := termVertex_eq_iff A c M N
example (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d) (M : Term) :
    tVertexEquiv A c (termVertex A c M) = cls M := vertexEquiv_termVertex A c M
example : termVertex IK.A IK.c1 Term.I ≠ termVertex IK.A IK.c1 Term.K := termVertex_I_ne_K _ _

/-- `I` versus `K` in the total space, constant choice `1`. -/
example (ρ : Valuation (KA2E (IK.A (cls Term.I)) (IK.c1 (cls Term.I))).toReflexiveKanComplex) :=
  IK.not_trivial_I ρ
example (ρ : Valuation (KA2E (IK.A (cls Term.K)) (IK.c1 (cls Term.K))).toReflexiveKanComplex) :=
  IK.trivial_K ρ
example (ρ : Valuation (KA2E (IK.A (cls Term.I)) (IK.c0 (cls Term.I))).toReflexiveKanComplex) :=
  IK.trivial_I_normalized ρ
example : Subsingleton (IK.A (cls Term.K)) := inferInstance
noncomputable example : IK.A (cls Term.I) ≃+* ℤ := IK.eI

end LambdaKanBridge

section GNerveGauge

open HigherLambdaModel.Lambda.ExtensionalKan GAKan

/-- Unitor labels and the triangle law, for an arbitrary `b`. -/
example (G A : Type) [Group G] [AddCommGroup A] (b : G → G → A) {u v w : (GAKan b).Obj}
    (p : (GAKan b).PathSpace u v) (q : (GAKan b).PathSpace v w) :
    lab b ((GAKan b).leftUnitorPath2 p).simplex = -b 1 (gv b p.simplex) ∧
      lab b ((GAKan b).rightUnitorPath2 p).simplex = -b (gv b p.simplex) 1 ∧
      Nonempty ((GAKan b).Path3
        ((GAKan b).whiskerRightPath2 ((GAKan b).rightUnitorPath2 p) q)
        ((GAKan b).transPath2 ((GAKan b).associatorPath2 p ((GAKan b).reflPath v) q)
          ((GAKan b).whiskerLeftPath2 p ((GAKan b).leftUnitorPath2 q)))) :=
  ⟨lab_leftUnitorPath2 p, lab_rightUnitorPath2 p, triangle p q⟩

/-- A non-normalized `b` (`b g h = g`): the right unitor at the edge `1` is not trivial. -/
example : ¬ Nonempty ((GAKan (fun g _ : Multiplicative ℤ => g.toAdd)).Path3
    ((GAKan _).rightUnitorPath2 (Example.edge' _ 1)) (eqPath2 (compPath_reflPath_right _))) := by
  rw [rightUnitor_trivial_iff, Example.gv_edge']
  decide

/-- The canonical pentagon is the label `3`-cell. -/
example (G A : Type) [Group G] [AddCommGroup A] (b : G → G → A) {t u v w x : (GAKan b).Obj}
    (p : (GAKan b).PathSpace t u) (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w)
    (s : (GAKan b).PathSpace w x)
    (h : lab b (pentagonShort p q r s).simplex = lab b (pentagonLong p q r s).simplex) :
    (canonicalPentagon b p q r s).simplex = (path3OfLab _ _ h).simplex :=
  canonicalPentagon_eq_path3OfLab p q r s h

/-- The gauge cochain `c(g) = g³` on `ℤ`. -/
def cubeGauge : GaugeCochain (Multiplicative ℤ) ℤ where
  toFun g := g.toAdd ^ 3
  map_one := rfl
  map_inv g := by simp [Odd.neg_pow (by decide : Odd 3)]

/-- The gauge `b ↦ b + δc` for `c(g) = g³` changes the composition labels: over `(1, 1)` from
`b 1 1 = 1` to `1 + 1 - 8 + 1 = -5`, but carries the associator and the canonical pentagon of
`b` to those of `b + δc`. -/
example :
    gaugeCochain Example.b cubeGauge (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -5 ∧
      gmap cubeGauge Example.b 2
          ((GAKan Example.b).associatorPath2 (Example.edge 1) (Example.edge 1)
            (Example.edge 1)).simplex =
        ((GAKan (gaugeCochain Example.b cubeGauge)).associatorPath2
          (tPath cubeGauge (Example.edge 1)) (tPath cubeGauge (Example.edge 1))
          (tPath cubeGauge (Example.edge 1))).simplex ∧
      gmap cubeGauge Example.b 3
          (canonicalPentagon Example.b (Example.edge 1) (Example.edge 2) (Example.edge 3)
            (Example.edge 4)).simplex =
        (canonicalPentagon (gaugeCochain Example.b cubeGauge) (tPath cubeGauge (Example.edge 1))
          (tPath cubeGauge (Example.edge 2)) (tPath cubeGauge (Example.edge 3))
          (tPath cubeGauge (Example.edge 4))).simplex :=
  ⟨rfl, gauge_associatorPath2 _ _ _ _, gauge_canonicalPentagon _ _ _ _ _⟩

/-- The gauge is an isomorphism of simplicial sets, and it commutes with the chosen fillers of
horns of dimension `≥ 3` and with the chosen composition fillers. -/
example (G A : Type) [Group G] [AddCommGroup A] (b : G → G → A) (c : GaugeCochain G A)
    (Λ : Horn (GAKan b).toSimplicialSet 2 1) (Λ' : Horn (GAKan b).toSimplicialSet 1 1) :
    (gaugeIso c).hom = gaugeHom c ∧
      gmap c b 3 ((GAKan b).fill Λ) = (GAKan (gaugeCochain b c)).fill (gaugeHorn c Λ) ∧
      gmap c b 2 ((GAKan b).fill Λ') = (GAKan (gaugeCochain b c)).fill (gaugeHorn c Λ') :=
  ⟨rfl, gauge_fill c Λ, gauge_fill_inner c Λ'⟩

end GNerveGauge

section LambdaRouteWeights

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.HigherTerms NaturalCoherence.LambdaKan

/-- The two routes of the balanced diamond: same endpoints, same length `2`, and their
interpretations by redex positions in `⊔_{TM} N(F₂) × K(ℤ, 2)` are not joined by any `2`-cell. -/
example :
    Diamond.route₁.length = Diamond.route₂.length ∧
      IsEmpty ((WKan (fun _ _ : FreeGroup Bool => (0 : ℤ))).Path2
        (routePath _ redexWeight Diamond.route₁) (routePath _ redexWeight Diamond.route₂)) :=
  ⟨rfl, Diamond.not_path2 _⟩

/-- For any group, coefficients, labels and weights: the interpretation is multiplicative and
`2`-cells exist exactly between lists of equal weight. -/
example (G A : Type) [Group G] [AddCommGroup A] (b : G → G → A) (w : Term → Term → G)
    {M N P : Term} (p : ReductionSeq M N) (q : ReductionSeq N P) (p' : ReductionSeq M N) :
    fibrePath b w (ReductionSeq.concat p q) =
        (GAKan b).compPath (fibrePath b w p) (fibrePath b w q) ∧
      (Nonempty ((WKan b).Path2 (routePath b w p) (routePath b w p')) ↔
        routeWeight w p = routeWeight w p') :=
  ⟨fibrePath_concat b w p q, nonempty_path2_routePath_iff b w p p'⟩

/-- The length weight is the archived length invariant. -/
example : routeWeight lengthWeight Diamond.route₁ = Multiplicative.ofAdd 2 :=
  routeWeight_lengthWeight Diamond.route₁

/-- The classical composition constant is `0` for the trivial group. -/
example : classicalChoice (ZMod 1) = 0 := classicalChoice_eq_zero_of_subsingleton _

end LambdaRouteWeights

section FaithfulWhisker

open HigherLambdaModel.Lambda ExtensionalKan CategoryTheory Bicategory

/-- Faithful left and right whiskering for an arbitrary Kan complex with native recipes. -/
example (K : KanComplex) {a b c : K.Obj} (r : K.PathSpace a b) {p q : K.PathSpace b c}
    (α β : K.Path2 p q) :
    Nonempty (K.Path3 (K.whiskerLeftPath2 r α) (K.whiskerLeftPath2 r β)) ↔
      Nonempty (K.Path3 α β) :=
  nonempty_path3_whiskerLeft_iff K r α β

/-- In `N(G) × K(A, 2)` with a nontrivial labelling, whiskering still reflects `3`-cells. -/
example (G A : Type) [Group G] [AddCommGroup A] (b : G → G → A)
    {x y z : (GAKan b).Obj} (r : (GAKan b).PathSpace y z) {p q : (GAKan b).PathSpace x y}
    (α β : (GAKan b).Path2 p q)
    (h : Nonempty ((GAKan b).Path3 ((GAKan b).whiskerRightPath2 α r)
      ((GAKan b).whiskerRightPath2 β r))) :
    Nonempty ((GAKan b).Path3 α β) :=
  (nonempty_path3_whiskerRight_iff (GAKan b) r α β).1 h

/-- Track comparison: a common left whiskering and a common continuation cancel. -/
example (K : KanComplex) {a b c : K.Obj} (r : K.PathSpace a b) {p q : K.PathSpace b c}
    (α β : K.Path2 p q) :
    Nonempty (K.Path3 (K.transPath2 (K.whiskerLeftPath2 r α) (K.reflPath2 _))
      (K.transPath2 (K.whiskerLeftPath2 r β) (K.reflPath2 _))) →
      Nonempty (K.Path3 α β) :=
  nonempty_path3_of_whiskerLeft_trans K r α β _

/-- The generic bicategory statement: any bicategory and any left-invertible `1`-morphism. -/
example {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b) (g : b ⟶ a) (e : g ≫ f ≅ 𝟙 b)
    {p q : b ⟶ c} (θ θ' : p ⟶ q) (h : f ◁ θ = f ◁ θ') : θ = θ' :=
  Bicategory.whiskerLeft_injective_of_iso f g e h

end FaithfulWhisker

section BareOrdinary

open CategoryTheory Simplicial SSet

/-- Over bare Kan complexes, the inner `2`-horn still has no ordinarily natural filler, and
`Λ[1, 0]` has one. -/
example : ¬ ∃ ω : BareOrdNatOp (Λ[2, 1] : SSet.{0}) Δ[2],
    ∀ (X : SSet.{0}) [KanComplex X] (x : (Λ[2, 1] : SSet.{0}) ⟶ X), Λ[2, 1].ι ≫ ω.op X x = x :=
  fun h => absurd ((BareOrdNatOp.exists_hornFiller_iff_eq_zero 1 1).1 h) (by decide)

example : ∃ ω : BareOrdNatOp (Λ[1, 0] : SSet.{0}) Δ[1],
    ∀ (X : SSet.{0}) [KanComplex X] (x : (Λ[1, 0] : SSet.{0}) ⟶ X), Λ[1, 0].ι ≫ ω.op X x = x :=
  (BareOrdNatOp.exists_hornFiller_iff_eq_zero 0 0).2 rfl

/-- The identity of the input is the operation corresponding to `𝟙 A`. -/
example (A : SSet.{0}) (X : SSet.{0}) [KanComplex X] (x : A ⟶ X) :
    ((BareOrdNatOp.equiv A A).symm (𝟙 A)).op X x = x := by
  rw [BareOrdNatOp.equiv_symm_apply, CategoryTheory.Category.id_comp]

end BareOrdinary

section CircleGroup

open CategoryTheory Simplicial SSet NaturalCoherence.Cover

/-- In `BZ`, the winding number of a composite of loop classes is the sum. -/
example (x : BZ.{0} _⦋0⦌) (a b : HomotopyClasses BZ.{0} 1 x) :
    windClass (𝟙 BZ.{0}) (mulClass (𝟙 BZ.{0}) (windClass_bijective_BZ x).1 a b) =
      windClass (𝟙 BZ.{0}) a + windClass (𝟙 BZ.{0}) b :=
  windClass_mulClass _ _ a b

/-- The group law on `π₁` of the free circle is the composition of loops, and the winding
number is a group isomorphism onto `ℤ`. -/
example (x : (free circle.{0}).X _⦋0⦌) (a b : HomotopyClasses (free circle.{0}).X 1 x) :
    (π₁Group circleCoc.{0} (windClass_bijective_circle x)).mul a b =
        mulClass circleCoc.{0} (windClass_bijective_circle x).1 a b ∧
      windMulEquiv_circle x a = Multiplicative.ofAdd (windClass circleCoc.{0} a) :=
  ⟨π₁Group_mul _ _ a b, rfl⟩

/-- Any `2`-simplex composing two loops gives the same class. -/
example (x : BZ.{0} _⦋0⦌) {f g fg : BZ.{0}.PtSimplex 1 x} (h : PtSimplex.MulStruct f g fg 0) :
    mulClass (𝟙 BZ.{0}) (windClass_bijective_BZ x).1 (HomotopyClasses.mk f)
      (HomotopyClasses.mk g) = HomotopyClasses.mk fg :=
  mulClass_mk _ _ h

end CircleGroup

section SpineMono

open CategoryTheory Simplicial SSet NaturalCoherence.Shape

/-- The spine of `Δ[4]` embeds in `Δ[4]`. -/
example : Mono Spine.toStdSimplex := Spine.toStdSimplex_mono

/-- Two maps into the spine agreeing after the inclusion agree. -/
example {W : SSet.{0}} (g h : W ⟶ Spine) (e : g ≫ Spine.toStdSimplex = h ≫ Spine.toStdSimplex) :
    g = h :=
  (cancel_mono _).1 e

/-- The retraction used for the last edge. -/
example : SSet.yonedaEquiv.symm (stdSimplex.edge 4 3 4 (by decide)) ≫ Spine.retr 3 = 𝟙 _ :=
  Spine.edge_retr₃

end SpineMono

section Decorated

open CategoryTheory Limits Simplicial SSet NaturalCoherence.Decorated
  NaturalCoherence.NativeDecorated HigherLambdaModel.Lambda.ExtensionalKan

/-- Countably decorated horn inclusions are anodyne monomorphisms, for every dimension. -/
example (n : ℕ) (i : Fin (n + 2)) : anodyneExtensions (hornι n i ℕ) ∧ Mono (hornι n i ℕ) :=
  ⟨anodyne_hornι n i ℕ, inferInstance⟩

/-- Exact extension: extensions along a decorated inclusion are fillers of the horn part. -/
noncomputable example {X : SSet.{0}} (g : dom 2 1 ℕ ⟶ X) :
    { f : cod 2 ℕ ⟶ X // hornι 2 1 ℕ ≫ f = g } ≃
      { σ : (Δ[3] : SSet.{0}) ⟶ X // (SSet.horn.{0} 3 1).ι ≫ σ = coprod.inl ≫ g } :=
  extensionEquiv g

/-- `ω₁` smallness: a decorated horn into an `ω₁`-indexed colimit factors through a stage. -/
example {D : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType ⥤ SSet.{0}} {c : Cocone D}
    (hc : IsColimit c) (g : dom 1 0 ℕ ⟶ c.pt) :
    ∃ j, ∃ g' : dom 1 0 ℕ ⟶ D.obj j, g' ≫ c.ι.app j = g :=
  exists_factor_dom_aleph_one hc g

/-- A native horn is an ordinary horn plus countably many extras. -/
noncomputable example (S : SimplicialSet) : Horn S 1 2 ≃
    ((Λ[2, 2] : SSet.{0}) ⟶ S.ordinary) × (ℕ → S.Simplex 1) :=
  nativeHornEquiv S 1 2

/-- Native fillers are exactly extensions along the decorated horn inclusion. -/
noncomputable example (S : SimplicialSet) (H : Horn S 1 (0 : Fin 3).val) :
    { σ : S.Simplex 2 // IsNativeFiller H σ } ≃
      { f : cod 1 ℕ ⟶ S.ordinary // hornι 1 0 ℕ ≫ f = nativeHornDomEquiv S 1 0 H } :=
  nativeFillerEquiv H

/-- The strict data bridge, and strictness of a native map. -/
example (S T : SimplicialSet) (p : NativeSimplicialMap S T) (F : NativeFill S)
    (G : NativeFill T) :
    NativeStrict p F G ↔ DecoratedStrict p.ordinary (fillEquiv S F) (fillEquiv T G) :=
  strict_iff p F G

/-- A native Kan complex whose chosen `1`-horn filler reads an extra facet. -/
example : ∃ H H' : Horn indiscTwisted.toSimplicialSet 0 0,
    (∀ (i : ℕ) (_ : i ≤ 1) (hi : i ≠ 0), H.facet i hi = H'.facet i hi) ∧
      indiscTwisted.fill H ≠ indiscTwisted.fill H' :=
  indisc_fill_depends_on_extra

/-- The `ℵ₁` small object argument: an anodyne unit into a simplicial set with chosen fillers
for every countably decorated horn. -/
example (X : SSet.{0}) : anodyneExtensions (replacementι X) ∧
    Nonempty (DecoratedFill (replacement X)) ∧ SSet.KanComplex (replacement X) :=
  ⟨anodyne_replacementι X, ⟨replacementFill X⟩, kanComplex_replacement X⟩

end Decorated
/-! ### Homotopy diagonal theorem, based subcomplex, geometric examples -/

namespace HomotopyDiagonalTests

open MonoidalCategory MonoidalClosed HomotopyDiagonal Based Geometric

/-- The diagonal theorem with no extra hypothesis beyond Kan and component surjectivity. -/
example (X : SSet.{u}) [KanComplex X] (e : X ⟶ (ihom X).obj X)
    (he : Function.Surjective (mapπ₀ e)) :
    ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (const x)) :=
  diagonal_contractible e he

/-- Nonemptiness and Cantor need no Kan hypothesis. -/
example (X : SSet.{u}) (e : X ⟶ (ihom X).obj X) (he : Function.Surjective (mapπ₀ e)) :
    Nonempty (X _⦋0⦌) ∧ Subsingleton (π₀ X) :=
  ⟨nonempty_of_surjective e he, subsingleton_π₀_of_surjective e he⟩

example (X : SSet.{u}) [KanComplex X] :
    (∃ e : X ⟶ (ihom X).obj X, Function.Surjective (mapπ₀ e)) ↔ SimpliciallyContractible X :=
  exists_surjective_iff_simpliciallyContractible

example (X : SSet.{u}) [KanComplex X] :
    Nonempty (HomotopyFullRetract X) ↔ SimpliciallyContractible X :=
  nonempty_homotopyFullRetract_iff

/-- Negative test: the two-point discrete Kan complex admits no component-surjective map to its
mapping complex. -/
example (e : disc (ULift.{u} Bool) ⟶ (ihom (disc (ULift.{u} Bool))).obj (disc (ULift.{u} Bool))) :
    ¬ Function.Surjective (mapπ₀ e) := fun he => by
  have := @Subsingleton.elim _ (subsingleton_π₀_of_surjective e he)
    (π₀.mk (discPt (ULift.up true))) (π₀.mk (discPt (ULift.up false)))
  have h := congrArg ULift.down (disc_eq_of_π₀_eq this)
  exact Bool.noConfusion h

/-- Positive test: the point. -/
example : ∃ e : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[0]).obj Δ[0], Function.Surjective (mapπ₀ e) :=
  ⟨_, surjective_constMap ⟨yonedaEquiv (𝟙 _), ⟨mkHomotopy (CartesianMonoidalCategory.fst _ _)
    (SSet.ι₀_fst _) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩⟩

/-- Based subcomplex of a Kan complex: Kan, one vertex, same `πₙ` for `n ≥ 1`. -/
example (Y : SSet.{u}) [KanComplex Y] (y₀ : Y _⦋0⦌) :
    KanComplex (basedSubcomplex y₀ : SSet.{u}) := inferInstance
example (Y : SSet.{u}) (y₀ : Y _⦋0⦌) : Unique ((basedSubcomplex y₀ : SSet.{u}) _⦋0⦌) :=
  inferInstance
noncomputable example (Y : SSet.{u}) (y₀ : Y _⦋0⦌) (n : ℕ) :
    HomotopyClasses (basedSubcomplex y₀ : SSet.{u}) (n + 1) (basePt y₀) ≃
      HomotopyClasses Y (n + 1) y₀ :=
  homotopyClassesEquiv y₀ n

/-- Geometric: singular complexes are Kan; based singular subcomplexes are Kan. -/
example (T : TopCat.{u}) : KanComplex (TopCat.toSSet.obj T) := inferInstance
example (T : TopCat.{u}) (t₀ : T) : KanComplex (basedSingular T t₀) := inferInstance

/-- Geometric: interval (positive), `S⁰` (negative), empty space (negative). -/
example : ∃ e : TopCat.toSSet.obj (TopCat.of unitInterval) ⟶
      (ihom (TopCat.toSSet.obj (TopCat.of unitInterval))).obj
        (TopCat.toSSet.obj (TopCat.of unitInterval)),
      Function.Surjective (mapπ₀ e) := interval_exists_surjective
example (e : TopCat.toSSet.obj S0 ⟶ (ihom (TopCat.toSSet.obj S0)).obj (TopCat.toSSet.obj S0)) :
    ¬ Function.Surjective (mapπ₀ e) := sphereZero_not_surjective e
example (e : TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1}) ⟶
      (ihom (TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1}))).obj
        (TopCat.toSSet.obj (TopCat.of PEmpty))) :
    ¬ Function.Surjective (mapπ₀ e) := not_surjective_empty e
example : SimpliciallyContractible ((ihom (TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1}))).obj
    (TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1}))) :=
  simpliciallyContractible_ihom_of_isEmpty _

end HomotopyDiagonalTests

/-! ### Appendix A track calculation (`AppendixATracks.lean`) -/

namespace AppendixATests

open HigherLambdaModel.Lambda.ExtensionalKan GeometricTrackClasses AppendixA AppendixA.SplitDuration

/-- `JF = id` at arbitrary paths of an arbitrary native Kan complex, and its two consequences. -/
example (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) :=
  innerRightFront_refl K p q r s

example (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    classOf (K.realizedPath2 (K.pentagonInnerRightFrontPath2 p q r s)) = 𝟙 _ ∧
      tri K (K.pentagonInnerBackTriangle p q r s) = tri K (K.pentagonRightBackTriangle p q r s) :=
  ⟨realized_front_class_eq_id K p q r s, realized_innerBack_eq_rightBack K p q r s⟩

/-- The repeated-path instance `p = q = r = s` (a loop) is covered with no extra hypothesis. -/
example (K : KanComplex) {a : K.Obj} (l : K.PathSpace a a) :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 l l l l)
      (K.reflPath2 (K.compPath l (K.compPath l l)))) ∧
    Nonempty (K.Path3
      (K.trianglePath2 (K.pentagonInnerBackTriangle l l l l) (K.pentagonRightBackTriangle l l l l))
      (K.reflPath2 (K.compPath (K.compPath (K.compPath l l) l) l))) :=
  ⟨innerRightFront_refl K l l l l, backComparison_refl K l l l l⟩

/-- Faithful whiskering by a fixed path, in the real line. -/
example (p : Path (0 : ℝ) 1) {q r : Path (1 : ℝ) 2} (f g : PObj q ⟶ PObj r)
    (h : horizontal (𝟙 (PObj p)) f = horizontal (𝟙 (PObj p)) g) : f = g :=
  horizontal_left_injective p h

/-- The normalized defect vanishes and the transport composes, for a split-duration word in
the plane `ℝ × ℝ`. -/
example (γ : Path ((0 : ℝ), (0 : ℝ)) (1, 0)) (δ : Path ((1 : ℝ), (0 : ℝ)) (1, 1)) :
    splitTransport γ δ (by norm_num : 0 < 1) (by norm_num : 0 < 3) (by norm_num : 0 < 2)
        (by norm_num : 0 < 2) ≫
      splitTransport γ δ (by norm_num : 0 < 2) (by norm_num : 0 < 2) (by norm_num : 0 < 5)
        (by norm_num : 0 < 1) =
      splitTransport γ δ (by norm_num : 0 < 1) (by norm_num : 0 < 3) (by norm_num : 0 < 5)
        (by norm_num : 0 < 1) ∧
    defect (γ.trans δ) assocWarp idWarp transReflWarp = 𝟙 _ :=
  ⟨splitTransport_trans _ _ _ _ _ _ _ _, defect_eq_id _ _ _ _⟩

/-- Word compatibility: the Mathlib associator is the split-duration transport of its word. -/
example {X : Type} [TopologicalSpace X] {x y z w : X} (p : Path x y) (q : Path y z)
    (r : Path z w) :
    classOf (Path.Homotopy.transAssoc p q r) =
      eqToHom (congrArg PObj (Path.Homotopy.trans_assoc_reparam p q r)) ≫
        transport (p.trans (q.trans r)) assocWarp idWarp ≫
          eqToHom (congrArg PObj (along_idWarp _)) :=
  transAssoc_eq_transport p q r

/-! Independence from the explicit and chosen back tetrahedra. `usedConsts` is the closure of
constants reachable from a declaration's type and value, as visible to this importing file. -/

open Lean in
/-- Closure of constants reachable from `n` (types and values). -/
partial def usedConsts (env : Environment) (n : Name) : NameSet :=
  go {} [n]
where
  go (seen : NameSet) (todo : List Name) : NameSet :=
    match todo with
    | [] => seen
    | m :: rest =>
      if seen.contains m then go seen rest
      else
        let next := match env.find? m with
          | some ci => ci.getUsedConstantsAsSet.toList
          | none => []
        go (seen.insert m) (next ++ rest)

open Lean Elab Command in
/-- `#uses d n` reports whether the closure of `d` contains `n`. -/
elab "#uses " d:ident n:ident : command => do
  let b := (usedConsts (← getEnv) d.getId).contains n.getId
  logInfo m!"{b}"

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl
  HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.pentagonWitness_native

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl
  HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.pentagonReflexiveBackTetrahedron

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.pentagon_path3 NaturalCoherence.NKan.pentagonBackExplicit

-- Positive controls: the closure does see the explicit witness and the chosen one where they
-- are used.
/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.NKan.pentagonWitnessExplicit NaturalCoherence.NKan.pentagonBackExplicit

/-- info: true -/
#guard_msgs in
#uses HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.pentagonWitness_native
  HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.pentagonReflexiveBackTetrahedron

-- Positive control through a theorem proof (the closure does not stop at proof bodies).
/-- info: true -/
#guard_msgs in
#uses HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses.pentagonClass
  HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.pentagonWitness_native

-- The Appendix A faithfulness lemma and section 22's `whiskerLeft_injective_of_iso` are
-- interderivable (same hypotheses, same conclusion).
open CategoryTheory.Bicategory in
example {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b) (g : b ⟶ a) (e₀ : g ≫ f ≅ 𝟙 b)
    {h k : b ⟶ c} {η θ : h ⟶ k} (e : f ◁ η = f ◁ θ) : η = θ :=
  Bicategory.whiskerLeft_injective_of_iso f g e₀ e
open CategoryTheory.Bicategory in
example {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b) (g : b ⟶ a) (e₀ : g ≫ f ≅ 𝟙 b)
    {h k : b ⟶ c} : Function.Injective (fun θ : h ⟶ k => f ◁ θ) :=
  fun _ _ e => NaturalCoherence.AppendixA.whiskerLeft_injective_of_reversal f g e₀ e

end AppendixATests

/-! ### Appendix A: left unitor word compatibility and the derived pentagon
(`AppendixAWordPentagon.lean`) -/

namespace AppendixAWordPentagonTests

open HigherLambdaModel.Lambda.ExtensionalKan GeometricTrack GeometricTrackClasses AppendixA
  AppendixA.SplitDuration AppendixA.WordPentagon AppendixATests

/-- Left unitor word compatibility, at arbitrary paths. -/
example {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    classOf (Path.Homotopy.reflTrans p) =
      eqToHom (congrArg PObj (along_reflTransWarp p).symm) ≫
        transport p reflTransWarp idWarp ≫ eqToHom (congrArg PObj (along_idWarp _)) :=
  reflTrans_eq_transport p

/-- The pentagon loop of transports of any five warps is trivial. -/
example {X : Type} [TopologicalSpace X] {x y : X} (Γ : Path x y) (w₁ w₂ w₃ w₄ w₅ : Path (0 : unitInterval) 1) :
    transport Γ w₁ w₂ ≫ transport Γ w₂ w₃ ≫ transport Γ w₃ w₄ ≫ transport Γ w₄ w₅ ≫
      transport Γ w₅ w₁ = 𝟙 _ :=
  pentagonLoop_eq_id Γ w₁ w₂ w₃ w₄ w₅

/-- The derived pentagon has exactly the statement of `ambientPentagon_classes`. -/
example {X : Type} [TopologicalSpace X] {a b c d e : X} (p : Path a b) (q : Path b c)
    (r : Path c d) (s : Path d e) :
    horizontal (classOf (Path.Homotopy.transAssoc p q r)) (𝟙 (PObj s)) ≫
      classOf (Path.Homotopy.transAssoc p (q.trans r) s) ≫
        horizontal (𝟙 (PObj p)) (classOf (Path.Homotopy.transAssoc q r s)) =
    classOf (Path.Homotopy.transAssoc (p.trans q) r s) ≫
      classOf (Path.Homotopy.transAssoc p q (r.trans s)) :=
  pentagon_classes_of_wordTransport p q r s

/-- Repeated paths in the plane. -/
example (p : Path (0 : ℝ × ℝ) 0) :
    horizontal (classOf (Path.Homotopy.transAssoc p p p)) (𝟙 (PObj p)) ≫
      classOf (Path.Homotopy.transAssoc p (p.trans p) p) ≫
        horizontal (𝟙 (PObj p)) (classOf (Path.Homotopy.transAssoc p p p)) =
    classOf (Path.Homotopy.transAssoc (p.trans p) p p) ≫
      classOf (Path.Homotopy.transAssoc p p (p.trans p)) :=
  pentagon_classes_of_wordTransport p p p p

/-- `JF = id` and its consequences through the derived pentagon, at arbitrary paths. -/
example (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) :=
  innerRightFront_refl_word K p q r s

example (K : KanComplex) {a : K.Obj} (p : K.PathSpace a a) :
    Nonempty (K.Path3
      (K.transPath2 (K.associatorPath2 (K.compPath p p) p p)
        (K.associatorPath2 p p (K.compPath p p)))
      (K.transPath2
        (K.transPath2 (K.whiskerRightPath2 (K.associatorPath2 p p p) p)
          (K.associatorPath2 p (K.compPath p p) p))
        (K.whiskerLeftPath2 p (K.associatorPath2 p p p)))) :=
  pentagon_path3_word K p p p p

/-! Dependency guards. Negative: the derived pentagon, the bicategory built on it and the
re-derived Appendix A conclusions never reach `ambientPentagon_classes`, `ambientPentagon` or
`pathBicategory`, nor the explicit/chosen back tetrahedra. -/

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.WordPentagon.pentagon_classes_of_wordTransport
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon_classes

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.WordPentagon.pentagon_classes_of_wordTransport
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.wordPathBicategory
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon_classes

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl_word
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon_classes

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl_word
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrackClasses.pathBicategory

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.pentagon_path3_word
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon_classes

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.backComparison_refl_word
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon_classes

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl_word
  HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.pentagonWitness_native

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.pentagon_path3_word NaturalCoherence.NKan.pentagonBackExplicit

-- Positive controls: the same closure does reach `ambientPentagon_classes` from the original
-- route and from `pathBicategory`, and reaches the derivation's own ingredients.
/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon_classes

/-- info: true -/
#guard_msgs in
#uses HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrackClasses.pathBicategory
  HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack.ambientPentagon_classes

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.WordPentagon.pentagon_classes_of_wordTransport
  NaturalCoherence.AppendixA.SplitDuration.defect_cocycle

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.WordPentagon.pentagon_classes_of_wordTransport
  NaturalCoherence.AppendixA.SplitDuration.warpTrack_eq_transport'

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl_word
  NaturalCoherence.AppendixA.WordPentagon.pentagon_classes_of_wordTransport

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl_word
  NaturalCoherence.AppendixA.backTracks_agree

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.AppendixA.innerRightFront_refl_word
  NaturalCoherence.AppendixA.realized_innerBack_eq_whisker_front

end AppendixAWordPentagonTests
/-! ### Geometric/topological tranche -/

namespace GeometricSphereTests

open Geometric Based IntervalExample CoveringLift SingularLoops SingularCircle PosetCore

/-- The interval: exact faces of the chosen triangle and `e ⋆ e ≠ e`, `e` nonconstant. -/
example : SI.δ 0 tB = eB ∧ SI.δ 2 tB = eB ∧ SI.δ 1 tB = eeB ∧ eeB ≠ eB ∧ eB ≠ SI.σ 0 default :=
  ⟨δ₀_tB, δ₂_tB, δ₁_tB, eeB_ne_eB, eB_ne_degenerate⟩

/-- The literal filler `x₀ x₂`: faces `(c, e, c)`, and the chosen `c ⋆ c` is `e ≠ c`. -/
example : SI.δ 0 pB = cB ∧ SI.δ 2 pB = cB ∧ SI.δ 1 pB = eB ∧
    stdSimplex.δ 1 ≫ chosenKanP.fill hornCC = SSet.yonedaEquiv.symm eB ∧ eB ≠ cB :=
  ⟨δ₀_pB, δ₂_pB, δ₁_pB, chosenKanP_composite⟩

/-- The chosen Kan structure on `S([0, 1], 0)` fills the horn `(e, e)` by `σ`. -/
example : chosenKan.fill hornEE = triMap := chosenKan_fill_hornEE

/-- Overriding one `(2, 1)`-horn keeps a chosen Kan structure (on any chosen Kan complex). -/
example (K : ChosenKan.{0}) (h₀ : (Λ[2, 1] : SSet.{0}) ⟶ K.X) (τ : Δ[2] ⟶ K.X)
    (hτ : Λ[2, 1].ι ≫ τ = h₀) : (overrideKan K h₀ τ hτ).fill h₀ = τ :=
  overrideKan_fill_self K h₀ τ hτ

/-- `π₂ (Sing S¹)` (and `π₃`) vanish at every vertex; also for the based subcomplex. -/
example (x : (TopCat.toSSet.obj S1) _⦋0⦌) :
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj S1) 2 x) :=
  CoveringLift.subsingleton_homotopyClasses_circle 0 x
example (x : (TopCat.toSSet.obj S1) _⦋0⦌) :
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj S1) 3 x) :=
  CoveringLift.subsingleton_homotopyClasses_circle 1 x
example (z : S1) : Subsingleton (HomotopyClasses (basedSingular S1 z) 2 (basePt (pt z))) :=
  subsingleton_homotopyClasses_basedCircle 0 z

/-- Singular loops are loops; `π₁ (Sing S¹) ≃ π₁ (S¹)`. -/
noncomputable example (T : TopCat.{0}) (t₀ : T) :
    (TopCat.toSSet.obj T).PtSimplex 1 (pt t₀) ≃ Path t₀ t₀ := loopEquiv T t₀
example (T : TopCat.{0}) (t₀ : T) : Function.Surjective (toFundamentalGroup T t₀) :=
  toFundamentalGroup_surjective T t₀
example (t₀ : S1) : Function.Bijective (toFundamentalGroup S1 t₀) :=
  toFundamentalGroup_circle_bijective t₀

/-- Poset cores: any Kan complex sees only constant chains; a strict inequality is never
realized by an edge of a Kan complex. -/
example (K : SSet.{0}) [KanComplex K] (g : K ⟶ nerve ℕ) (e : K _⦋1⦌) (h0 : (g.app _ e).obj 0 = 0)
    (h1 : (g.app _ e).obj 1 = 1) : False :=
  not_kan_realizes_lt g (show (0 : ℕ) < 1 by decide) e h0 h1
example : KanComplex (disc Bool) := inferInstance

end GeometricSphereTests

/-! ### The free decorated chosen Kan complex (`DecoratedFree.lean`) -/

section DecoratedFreeTests

open CategoryTheory Limits Simplicial SSet NaturalCoherence.Decorated
  NaturalCoherence.NativeDecorated NaturalCoherence.DecoratedFree

/-- The unit of the free object is an anodyne monomorphism and the free object is Kan. -/
example (A : SSet.{0}) :
    anodyneExtensions (DecoratedFree.unit A) ∧ Mono (DecoratedFree.unit A) ∧
      SSet.KanComplex (DecoratedFree.obj A) :=
  ⟨anodyne_unit A, inferInstance, kanComplex_obj A⟩

/-- Exactly one cell per decorated horn: cells and decorated horns of `obj A` are in bijection,
and the chosen filler of each new horn is its cell. -/
example (A : SSet.{0}) : Function.Bijective (cellEquiv A) := (cellEquiv A).bijective

example (A : SSet.{0}) {j : DecoratedFree.J} (g : NewAt A j) :
    fillDom A (g.1.map ≫ ιs A j) = cellObj A ⟨j, g⟩ := fill_cell A g

/-- The chosen filler of a decorated horn of `obj A` is attached at the least stage through
which the horn factors, and that horn is new there (no filler equation on old horns). -/
example (A : SSet.{0}) {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ DecoratedFree.obj A) :
    ¬ Step.Filled ((St A).obj (least A g)) ⟨n, i, atLeast A g⟩ := atLeast_new A g

/-- Strict universal property: existence, preservation of chosen fillers, uniqueness. -/
example (A K : SSet.{0}) (DK : DecoratedFill K) (x : A ⟶ K) :
    DecoratedFree.unit A ≫ DecoratedFree.lift A DK x = x ∧
      DecoratedStrict (DecoratedFree.lift A DK x) (freeFill A) DK ∧
      ∀ f : DecoratedFree.obj A ⟶ K, DecoratedStrict f (freeFill A) DK →
        DecoratedFree.unit A ≫ f = x → f = DecoratedFree.lift A DK x :=
  ⟨DecoratedFree.unit_lift A DK x, lift_strict A DK x,
    fun f hf hu => DecoratedFree.lift_unique A DK x f hf hu⟩

noncomputable example (A K : SSet.{0}) (DK : DecoratedFill K) :
    { f : DecoratedFree.obj A ⟶ K // DecoratedStrict f (freeFill A) DK } ≃ (A ⟶ K) :=
  DecoratedFree.homEquiv A DK

/-- Comparison with the algebraic replacement of `DecoratedSmallObject.lean`. -/
example (A : SSet.{0}) :
    DecoratedFree.unit A ≫ toReplacement A = replacementι A ∧
      DecoratedStrict (toReplacement A) (freeFill A) (replacementFill A) :=
  ⟨unit_toReplacement A, toReplacement_strict A⟩

/-- The free fillers genuinely depend on the extras. -/
example : ∃ (A : SSet.{0}) (h : (Λ[1, 0] : SSet.{0}) ⟶ DecoratedFree.obj A)
    (e e' : ℕ → DecoratedFree.obj A _⦋0⦌), (freeFill A).fill h e ≠ (freeFill A).fill h e' :=
  free_fill_depends_on_extra

end DecoratedFreeTests

section NativeDecoratedFreeTests

open CategoryTheory Limits Simplicial SSet NaturalCoherence.NativeDecorated
  NaturalCoherence.NativeFree HigherLambdaModel.Lambda.ExtensionalKan

/-- Native maps and ordinary maps: both round trips are identities, and strictness is reflected. -/
example (S T : SimplicialSet) (f : S.ordinary ⟶ T.ordinary) (p : NativeSimplicialMap S T)
    (F : NativeFill S) (G : NativeFill T) :
    (ofOrdinary f).ordinary = f ∧ ofOrdinary p.ordinary = p ∧
      (NativeStrict (ofOrdinary f) F G ↔ DecoratedStrict f (fillEquiv S F) (fillEquiv T G)) :=
  ⟨ordinary_ofOrdinary f, ofOrdinary_ordinary p, nativeStrict_ofOrdinary_iff f F G⟩

/-- `ordinaryNativeMap` is a bijection onto native maps between native views. -/
example (X Y : SSet.{0}) : Function.Bijective (ordinaryNativeMap (X := X) (Y := Y)) :=
  (ordinaryNativeMapEquiv X Y).bijective

/-- The native strict universal property, for an arbitrary native Kan complex. -/
example (A : SSet.{0}) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    NativeStrict (nativeLift A T x) (DecoratedFree.nativeFree A).nativeFill T.nativeFill ∧
      (nativeLift A T x).comp (DecoratedFree.nativeFreeUnit A) = x ∧
      ∀ p : NativeSimplicialMap (DecoratedFree.nativeFree A).toSimplicialSet T.toSimplicialSet,
        NativeStrict p (DecoratedFree.nativeFree A).nativeFill T.nativeFill →
          p.comp (DecoratedFree.nativeFreeUnit A) = x → p = nativeLift A T x :=
  ⟨nativeLift_strict T x, nativeLift_unit T x, fun p hp hu => nativeLift_unique T x p hp hu⟩

noncomputable example (A : SSet.{0}) (T : KanComplex) :
    { p : NativeSimplicialMap (DecoratedFree.nativeFree A).toSimplicialSet T.toSimplicialSet //
        NativeStrict p (DecoratedFree.nativeFree A).nativeFill T.nativeFill } ≃
      NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet :=
  nativeFreeHomEquiv A T

/-- Native natural operations are maps into the free object. -/
noncomputable example (A S : SSet.{0}) : NativeNatOp A S ≃ (S ⟶ DecoratedFree.obj A) :=
  NativeNatOp.equiv A S

/-- Weak contractibility alone gives native natural fillers, in every dimension. -/
example (A : SSet.{0}) (hA : WeaklyContractible A) (n : ℕ) (b : NativeUniformBoundary A n) :
    ∃ ω, IsNativeNaturalFiller b ω :=
  nativeUniformNaturalFilling hA b

example (A : SSet.{0}) :
    (∀ (n : ℕ) (b : NativeUniformBoundary A n), ∃ ω, IsNativeNaturalFiller b ω) ↔
      WeaklyContractible A :=
  forall_exists_nativeNaturalFiller_iff A

/-- Over `Δ[2]` (weakly contractible), a concrete native natural filler of a `1`-boundary. -/
example (b : NativeUniformBoundary (Δ[2] : SSet.{0}) 1) : ∃ ω, IsNativeNaturalFiller b ω :=
  nativeUniformNaturalFilling (weaklyContractible_stdSimplex 2) b

/-- Generated vertices lie in components of input vertices. -/
example (A : SSet.{0}) : Function.Bijective (mapπ₀ (DecoratedFree.unit A)) :=
  NativeFree.mapπ₀_unit_bijective A

/-- The pointed comparison class, based at an input vertex. -/
example (A : SSet.{0}) (n : ℕ) (b : NativeUniformBoundary A (n + 1)) :
    ∃ (a : A _⦋0⦌) (f : (DecoratedFree.obj A).PtSimplex n ((DecoratedFree.unit A).app _ a)),
      π₀.mk (vtx (sphere f)) = π₀.mk (vtx b) ∧
        ((∃ ω, IsNativeNaturalFiller b ω) ↔ HomotopyClasses.mk f = HomotopyClasses.one) :=
  nativePointedComparison b

/-- Naturality of the evaluated comparison class in strict native maps. -/
example (A : SSet.{0}) (n : ℕ) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) {y : (DecoratedFree.obj A) _⦋0⦌}
    (c : HomotopyClasses (DecoratedFree.obj A) n y) :
    HomotopyClasses.mapOf g.ordinary rfl (evalClass T x c) =
      HomotopyClasses.mapOf (evalMap A T' (g.comp x)) (evalMap_app_comp_strict g hg x y) c :=
  evalClass_natural g hg x c _

end NativeDecoratedFreeTests

namespace ActualSphereTests

open SingularRelHomotopy SphereQuotient ActualSpheres Geometric SingularLoops

/-- The comparison, at an arbitrary space and dimension: simplicial relation to the constant
simplex ⇔ null-homotopy relative to the boundary. -/
example (T : TopCat.{0}) (t₀ : T) (n : ℕ) (f : (TopCat.toSSet.obj T).PtSimplex (n + 1) (pt t₀)) :
    HomotopyClasses.mk f = HomotopyClasses.one ↔
      Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) :=
  homotopyClasses_mk_eq_one_iff

/-- The quotient maps: fibres, surjectivity, and `Δⁿ⁺¹/∂Δⁿ⁺¹ ≃ₜ Sⁿ⁺¹`, in dimensions 2 and 3. -/
example (x y : Simp 1) :
    q 1 x = q 1 y ↔ x = y ∨ (x ∈ boundarySet 2 ∧ y ∈ boundarySet 2) := q_eq_iff x y
example : Function.Surjective (q 2) := q_surjective
noncomputable example : Quotient (boundarySetoid 1) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  quotientHomeomorph 1
noncomputable example : Quotient (boundarySetoid 2) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  quotientHomeomorph 2
example : q 2 (bary 2) = north 2 ∧ north 2 ≠ south 2 := ⟨q_bary, north_ne_south⟩

/-- The exact equivalence, for every sphere. -/
example (n : ℕ) :
    HomotopyClasses.mk (sigma n) = HomotopyClasses.one ↔ ContractibleSpace (Sph n) :=
  sigma_class_eq_one_iff

/-- `S¹`: unconditional. -/
example : HomotopyClasses.mk (sigma 0) ≠ HomotopyClasses.one := S1.sigma_class_ne_one
example : ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  sphereNotContractible_zero

/-- `S²`: distinct triangles unconditionally; the obstruction is exactly the open criterion. -/
example : sigma 1 ≠ RelativeMorphism.const := S2.degreeOne_ne_degreeZero
example : HomotopyClasses.mk (sigma 1) ≠ HomotopyClasses.one ↔
    ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := S2.class_ne_iff
example (h : SphereNotContractible 1) :
    ¬ ∃ τ : Δ[3] ⟶ TopCat.toSSet.obj (SphT 1), ∂Δ[3].ι ≫ τ = NaturalCoherence.sphere (sigma 1) :=
  S2.not_extends h

/-- `S³`: two distinct tetrahedra with one boundary; relative homotopy ⇔ contractible. -/
example : (sigma 2).map ≠ (RelativeMorphism.const :
    (TopCat.toSSet.obj (SphT 2)).PtSimplex 3 (pt (south 2))).map := S3.tetrahedra_ne
example : Nonempty ((q 2).HomotopyRel (ContinuousMap.const _ (south 2)) (boundarySet 3)) ↔
    ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := S3.homotopyRel_iff

-- The negative `S²`/`S³` statements take the criterion as an explicit hypothesis; their proofs
-- use only the standard axioms (no `sorryAx`, no added axiom).
/--
info: 'NaturalCoherence.ActualSpheres.S2.not_relStruct₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S2.not_relStruct₀
/--
info: 'NaturalCoherence.ActualSpheres.S1.sigma_class_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S1.sigma_class_ne_one

end ActualSphereTests


section FreePointComparisonTests

open CategoryTheory Simplicial HigherLambdaModel.Lambda.ExtensionalKan
  NaturalCoherence.NativeDecorated NaturalCoherence.FreePoint

/-- Unique universal comparison class of two uniform loops at the generator of the free chosen
Kan complex on `Δ[0]`, and it is the class of every witness. -/
example (p q : UniformLoop) :
    (∀ c : VerticalClasses.Hom K0 p q, c = universalClass p q) ∧
      ∀ α : K0.Path2 p q, universalClass p q = VerticalClasses.ofPath2 K0 α :=
  ⟨universalClass_unique p q, fun α => universalClass_eq_ofPath2 α⟩

/-- Classes are unique; witnesses are only joined by one exact `Path3`. -/
example {p q : UniformLoop} (α β : K0.Path2 p q) : Nonempty (K0.Path3 α β) :=
  witnesses_joined α β

/-- Generated vertices are not identified with the generator, only joined to it. -/
example (v : K0.Obj) : Nonempty (K0.PathSpace gen v) := exists_path_gen v

/-- The same statements at arbitrary vertices of the free object of any weakly contractible
input. -/
example (A : SSet.{0}) (hA : WeaklyContractible A) {a b : (NativeFree.univKan A).Obj}
    (p q : (NativeFree.univKan A).PathSpace a b) :
    Subsingleton (VerticalClasses.Hom (NativeFree.univKan A) p q) ∧
      Nonempty ((NativeFree.univKan A).Path2 p q) :=
  ⟨hom_subsingleton hA p q, nonempty_path2 hA p q⟩

/-- The track torsor collapses: `π₂` of the carrier is trivial at the generator. -/
example : Subsingleton (K0.carrierPi2 gen) := carrierPi2_subsingleton weaklyContractible_pt gen

/-- Natural transport along strict pointed maps. -/
example {T T' : KanComplex} (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T) (p q : UniformLoop) :
    HEq (mapHom g (evClass T x p q)) (evClass T' (g.comp x) p q) ∧
      g.simplex 0 (basept x) = basept (g.comp x) ∧ (FreePoint.ev T x).simplex 0 gen = basept x :=
  ⟨evClass_natural g hg x _ rfl p q, basept_natural g x _ rfl, ev_gen T x⟩

/-! Dependency audit: uniqueness of classes goes through the anodyne unit and contractibility,
not through the geometric torsor; the `π₂` collapse goes through the torsor's freeness. -/

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.universalClass_unique NaturalCoherence.DecoratedFree.anodyne_unit

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.universalClass_unique NaturalCoherence.isContractibleKan_iff_forall_extends

/-- info: false -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.universalClass_unique
  HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackSmul_free

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.pi2_gen_subsingleton
  HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackSmul_free

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.evClass_natural NaturalCoherence.NativeFree.nativeLift_comp_strict

end FreePointComparisonTests

namespace SphereNonContractibleTests

open SingularRelHomotopy SphereQuotient ActualSpheres Geometric SingularLoops BallNoRetraction

/-- Brouwer, no-retraction and non-contractibility in an arbitrary dimension. -/
example (N : ℕ) (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hh : Continuous h)
    (hm : ∀ x, ‖x‖ ≤ 1 → ‖h x‖ ≤ 1) : ∃ x, ‖x‖ ≤ 1 ∧ h x = x := exists_fixedPoint hh hm
example (N : ℕ) (r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hr : ContinuousOn r (Metric.closedBall 0 1)) (hS : ∀ x, ‖x‖ ≤ 1 → ‖r x‖ = 1)
    (hid : ∀ x, ‖x‖ = 1 → r x = x) : False := no_retraction hr hS hid
example (N : ℕ) : ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  not_contractibleSpace_sphere

/-- `S²` and `S³` (the very spheres of `ActualSpheres`) are not contractible. -/
example : ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  sphereNotContractible_one
example : ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  sphereNotContractible_two
example : SphereNotContractible 1 ∧ SphereNotContractible 2 :=
  ⟨sphereNotContractible_one, sphereNotContractible_two⟩
/-- The independent proof agrees with the `π₁` proof for `S¹`. -/
example : SphereNotContractible 0 := sphereNotContractible 0

/-- The `S²` obstruction, unconditionally. -/
example : HomotopyClasses.mk (sigma 1) ≠ HomotopyClasses.one := S2.class_ne_one
example : IsEmpty (PtSimplex.RelStruct₀ (sigma 1) RelativeMorphism.const) := S2.isEmpty_relStruct₀
example : ¬ ∃ τ : Δ[3] ⟶ TopCat.toSSet.obj (SphT 1), ∂Δ[3].ι ≫ τ = NaturalCoherence.sphere (sigma 1) :=
  S2.no_filler

/-- The `S³` obstruction, unconditionally. -/
example : IsEmpty ((q 2).HomotopyRel (ContinuousMap.const _ (south 2)) (boundarySet 3)) :=
  S3.isEmpty_homotopyRel
example : IsEmpty (PtSimplex.RelStruct₀ (sigma 2) RelativeMorphism.const) := S3.isEmpty_relStruct₀
example : HomotopyClasses.mk (sigma 2) ≠ HomotopyClasses.one := S3.class_ne_one

/--
info: 'NaturalCoherence.BallNoRetraction.no_C1_retraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_C1_retraction
/--
info: 'NaturalCoherence.BallNoRetraction.not_contractibleSpace_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_contractibleSpace_sphere
/--
info: 'NaturalCoherence.ActualSpheres.S2.class_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S2.class_ne_one
/--
info: 'NaturalCoherence.ActualSpheres.S2.isEmpty_relStruct₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S2.isEmpty_relStruct₀
/--
info: 'NaturalCoherence.ActualSpheres.S3.isEmpty_homotopyRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S3.isEmpty_homotopyRel
/--
info: 'NaturalCoherence.ActualSpheres.S3.isEmpty_relStruct₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S3.isEmpty_relStruct₀

end SphereNonContractibleTests

namespace SphereLowHomotopyTests

open SingularRelHomotopy SphereQuotient ActualSpheres Geometric SingularLoops

/-- The generic theorem with target `S³ ⊆ ℝ⁴`, for any compact space `X` with a continuous
injection into `ℝ²` (not a specific square). -/
example (X : Type) [TopologicalSpace X] [CompactSpace X] (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : Continuous π) (hinj : Function.Injective π)
    (f : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (t₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (B : Set X) (hB : ∀ x ∈ B, f x = t₀) :
    Nonempty (f.HomotopyRel (ContinuousMap.const X t₀) B) :=
  SphereApprox.nullHomotopyRel_of_finrank_lt π hπ hinj (by simp) f t₀ B hB

/-- The sets of pointed classes underlying `π₂ (Sing S³)`, `π₁ (Sing S³)` and `π₁ (Sing S²)` are
singletons at every vertex (no group law is constructed). -/
example (x : (TopCat.toSSet.obj (SphT 2)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 2)) 2 x) := S3.pi2_trivial x
example (x : (TopCat.toSSet.obj (SphT 2)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 2)) 1 x) := S3.pi1_trivial x
example (x : (TopCat.toSSet.obj (SphT 1)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 1)) 1 x) := S2.pi1_trivial x
/-- In every dimension below the top. -/
example (x : (TopCat.toSSet.obj (SphT 7)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 7)) 5 x) :=
  subsingleton_homotopyClasses_of_lt (k := 4) (by norm_num) x

/-- At the south pole, the pointed sphere set in degree 2 of `S³` is a singleton, while in degree 3
it is not (section 36): the dimension bound is sharp for `S³`. -/
example : Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 2)) 2 (pt (south 2))) ∧
    ¬ Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 2)) 3 (pt (south 2))) :=
  ⟨S3.pi2_trivial _, not_subsingleton 2⟩

/-- The set of pointed `2`-classes of `Sing S²` is not a singleton, while that of `Sing S³` is. -/
example : ¬ Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 1)) 2 (pt (south 1))) ∧
    Subsingleton (HomotopyClasses (TopCat.toSSet.obj (SphT 2)) 2 (pt (south 2))) :=
  ⟨S2.not_subsingleton, S3.pi2_trivial _⟩

/-- Every `∂Δ[3] ⟶ Sing S³` fills. -/
example (b : (∂Δ[3] : SSet.{0}) ⟶ TopCat.toSSet.obj (SphT 2)) :
    ∃ τ : Δ[3] ⟶ TopCat.toSSet.obj (SphT 2), ∂Δ[3].ι ≫ τ = b := S3.every_boundary_three_extends b

/-- A pointed tetrahedron of `S³` that misses a point (not necessarily a constant tetrahedron) lies
in the constant class and not in the class of `sigma 2`. -/
example (f : (TopCat.toSSet.obj (SphT 2)).PtSimplex 3 (pt (south 2)))
    (hf : ¬ Function.Surjective (cont f.map)) :
    HomotopyClasses.mk f = HomotopyClasses.one ∧ HomotopyClasses.mk f ≠ HomotopyClasses.mk (sigma 2) :=
  ⟨S3.tetrahedron_class_eq_one_of_missed _ f hf, S3.class_ne_sigma_of_missed f hf⟩
example (f : (TopCat.toSSet.obj (SphT 1)).PtSimplex 2 (pt (south 1)))
    (hf : HomotopyClasses.mk f = HomotopyClasses.mk (sigma 1)) : Function.Surjective (cont f.map) :=
  S2.surjective_of_class_eq_sigma f hf

/--
info: 'NaturalCoherence.SphereApprox.nullHomotopyRel_of_finrank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SphereApprox.nullHomotopyRel_of_finrank_lt
/--
info: 'NaturalCoherence.ActualSpheres.S3.pi2_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S3.pi2_trivial
/--
info: 'NaturalCoherence.ActualSpheres.S2.pi1_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S2.pi1_trivial
/--
info: 'NaturalCoherence.ActualSpheres.homotopyClasses_eq_one_of_not_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms homotopyClasses_eq_one_of_not_surjective
/--
info: 'NaturalCoherence.ActualSpheres.S3.class_ne_sigma_of_missed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S3.class_ne_sigma_of_missed

end SphereLowHomotopyTests

section NaturalLoopComparisonTests

open CategoryTheory Simplicial HigherLambdaModel.Lambda.ExtensionalKan
  NaturalCoherence.NativeDecorated NaturalCoherence.FreePoint

/-- Strict native maps preserve the chosen vertical composite and inverse, as `2`-cells. -/
example {K L : KanComplex} (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)
    (hf : NativeStrict f K.nativeFill L.nativeFill) {a b : K.Obj} {p q r : K.PathSpace a b}
    (α : K.Path2 p q) (β : K.Path2 q r) :
    mapPath2 f (K.transPath2 α β) = L.transPath2 (mapPath2 f α) (mapPath2 f β) ∧
      mapPath2 f (K.symmPath2 α) = L.symmPath2 (mapPath2 f α) :=
  ⟨mapPath2_transPath2 f hf α β, mapPath2_symmPath2 f hf α⟩

/-- ... and hence the class-level composite and inverse. -/
example {K L : KanComplex} (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)
    (hf : NativeStrict f K.nativeFill L.nativeFill) {a b : K.Obj} {p q r : K.PathSpace a b}
    (c : VerticalClasses.Hom K p q) (d : VerticalClasses.Hom K q r) :
    mapHom f (VerticalClasses.compose K c d) =
        VerticalClasses.compose L (mapHom f c) (mapHom f d) ∧
      mapHom f (VerticalClasses.inverse K c) = VerticalClasses.inverse L (mapHom f c) :=
  ⟨mapHom_compose f hf c d, mapHom_inverse f hf c⟩

/-- Natural pointed loops are the uniform loops at the generator. -/
noncomputable example : NaturalLoop ≃ UniformLoop := NaturalLoop.equiv

/-- A pointing is a base point. -/
example (T : KanComplex) (t : T.Obj) : basept (pointInput T t) = t := basept_pointInput T t

/-- Naturality of the comparison class, as an equality after explicit transport. -/
example (ℓ ℓ' : NaturalLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (t : T.Obj) :
    pushAt ℓ ℓ' g hg (pointInput T t) (classAt ℓ ℓ' T (pointInput T t)) =
      classAt ℓ ℓ' T' (g.comp (pointInput T t)) :=
  classAt_natural ℓ ℓ' g hg _

/-- Uniqueness of natural comparison families. -/
example (ℓ ℓ' : NaturalLoop)
    (c : ∀ (T : KanComplex) (x : Pointing T), VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x))
    (hc : ∀ {T T' : KanComplex} (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
      (hg : NativeStrict g T.nativeFill T'.nativeFill) x,
      pushAt ℓ ℓ' g hg x (c T x) = c T' (g.comp x)) :
    c = classAt ℓ ℓ' :=
  funext fun T => funext fun x => natural_family_unique ℓ ℓ' c hc T x

/-- The constant natural loop compared with itself gives the identity class. -/
example (T : KanComplex) (t : T.Obj) :
    classAt (NaturalLoop.equiv.symm (K0.reflPath gen)) (NaturalLoop.equiv.symm (K0.reflPath gen))
        T (pointInput T t) =
      VerticalClasses.identity T
        ((NaturalLoop.equiv.symm (K0.reflPath gen)).loop T (pointInput T t)) :=
  classAt_self _ T _

/-- Coherence: the natural comparison classes compose and invert, at every pointed target. -/
example (ℓ ℓ' ℓ'' : NaturalLoop) (T : KanComplex) (t : T.Obj) :
    VerticalClasses.compose T (classAt ℓ ℓ' T (pointInput T t)) (classAt ℓ' ℓ'' T (pointInput T t)) =
        classAt ℓ ℓ'' T (pointInput T t) ∧
      VerticalClasses.inverse T (classAt ℓ ℓ' T (pointInput T t)) =
        classAt ℓ' ℓ T (pointInput T t) :=
  ⟨classAt_compose ℓ ℓ' ℓ'' T _, classAt_inverse ℓ ℓ' T _⟩

/-- The naturality transport commutes with composition and inverses. -/
example (ℓ ℓ' ℓ'' : NaturalLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T)
    (c : VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x))
    (d : VerticalClasses.Hom T (ℓ'.loop T x) (ℓ''.loop T x)) :
    pushAt ℓ ℓ'' g hg x (VerticalClasses.compose T c d) =
        VerticalClasses.compose T' (pushAt ℓ ℓ' g hg x c) (pushAt ℓ' ℓ'' g hg x d) ∧
      pushAt ℓ' ℓ g hg x (VerticalClasses.inverse T c) =
        VerticalClasses.inverse T' (pushAt ℓ ℓ' g hg x c) :=
  ⟨pushAt_compose ℓ ℓ' ℓ'' g hg x c d, pushAt_inverse ℓ ℓ' g hg x c⟩

/-! Dependency audit: composition coherence of the natural classes goes through strict
preservation of `transPath2`; the inverse through strict preservation of `symmPath2`. -/

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.classAt_compose NaturalCoherence.FreePoint.mapPath2_transPath2

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.classAt_inverse NaturalCoherence.FreePoint.mapPath2_symmPath2

/-- info: true -/
#guard_msgs in
#uses NaturalCoherence.FreePoint.classAt_compose NaturalCoherence.NativeFree.nativeLift_strict

end NaturalLoopComparisonTests

/-! ### Section 39: the core (simplices with invertible edges) of a simplicial set with
empty-or-contractible mapping spaces; neither Kan-ness nor maximality of the core is proved -/

section QuasiCoreTests

open QuasiCore ActualSpheres SphereQuotient Geometric Based

/-- The core inherits the hypothesis, for every simplicial set (no quasicategory hypothesis). -/
example (X : SSet.{u}) (h : EmptyOrContractibleMaps X) :
    EmptyOrContractibleMaps (core X : SSet.{u}) :=
  core_emptyOrContractibleMaps h

/-- Main theorem: trivial positive homotopy classes of the core, in every degree. -/
example (X : SSet.{u}) [Quasicategory X] (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{u}) _⦋0⦌) : Subsingleton (HomotopyClasses (core X : SSet.{u}) 3 x) :=
  core_homotopyClasses_subsingleton h x 2

/-- With `[KanComplex (core X)]` as an explicit hypothesis (Joyal's theorem is not proved), every
`3`-sphere in the core bounds. -/
example (X : SSet.{u}) [KanComplex (core X : SSet.{u})] (h : EmptyOrContractibleMaps X)
    (b : (∂Δ[4] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ σ : Δ[4] ⟶ (core X : SSet.{u}), ∂Δ[4].ι ≫ σ = b :=
  core_spheres_extend h 2 b

/-- Trivial comparison torsor between parallel invertible edges of the core. -/
example (X : SSet.{u}) (h : EmptyOrContractibleMaps X) {x y : (core X : SSet.{u}) _⦋0⦌}
    (p q : (LMap (core X : SSet.{u}) x y) _⦋0⦌) :
    Nonempty (Comparison p q) ∧ Subsingleton (Comparison p q) :=
  core_comparison_unique h p q

/-- Contractible Kan complexes fill compatible boundaries, faces given by simplicial identities
(the interface of draft PR #36, ported generically). -/
example (W : SSet.{u}) (hW : IsContractibleKan W) (y : Fin 4 → W _⦋2⦌)
    (hy : ∀ (j k : Fin 4) (hjk : j < k),
      W.δ (k.pred (Fin.ne_zero_of_lt hjk)) (y j) = W.δ (j.castPred (Fin.ne_last_of_lt hjk)) (y k)) :
    ∃ σ : W _⦋3⦌, ∀ j, W.δ j σ = y j :=
  exists_simplex_of_faces (n := 1) hW y hy

/-- A connected Kan complex satisfying the hypothesis satisfies `IsContractibleKan` (every sphere
bounds; not topological contractibility). -/
example (K : SSet.{u}) [KanComplex K] (h : EmptyOrContractibleMaps K) (x₀ : K _⦋0⦌)
    (hc : ∀ x y : K _⦋0⦌, Nonempty ((LMap K x y) _⦋0⦌)) : IsContractibleKan K :=
  isContractibleKan_of_connected h x₀ hc

/-! Nerves of preorders: a poset and a non-antisymmetric preorder. -/

example : EmptyOrContractibleMaps (nerve (Fin 3)) := nerve_emptyOrContractibleMaps _

example (x : (core (nerve (Fin 3)) : SSet.{0}) _⦋0⦌) :
    Subsingleton (HomotopyClasses (core (nerve (Fin 3)) : SSet.{0}) 1 x) :=
  nerve_core_homotopyClasses_subsingleton _ x 0

/-- The indiscrete preorder on two points: every pair is comparable both ways. -/
structure Indisc : Type where
  b : Bool

instance : Preorder Indisc where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- The edge `false → true` of `nerve Indisc` lies in the core, between distinct vertices: the
core is **not** discrete, unlike the poset case of section 31. -/
example : ∃ s : (nerve Indisc) _⦋1⦌, s ∈ (core (nerve Indisc)).obj (Opposite.op ⦋1⦌) ∧
    s.obj 0 ≠ s.obj 1 :=
  ⟨ComposableArrows.mk₁ (homOfLE (show (⟨false⟩ : Indisc) ≤ ⟨true⟩ from trivial)),
    (mem_core_nerve_iff _).2 (fun _ _ => trivial), fun h => Bool.false_ne_true (congrArg Indisc.b h)⟩

example (x : (core (nerve Indisc) : SSet.{0}) _⦋0⦌) (n : ℕ) :
    Subsingleton (HomotopyClasses (core (nerve Indisc) : SSet.{0}) (n + 1) x) :=
  nerve_core_homotopyClasses_subsingleton _ x n

/-- Discrete simplicial sets (mapping spaces empty or a point). -/
example (T : Type u) (x : disc T _⦋0⦌) (n : ℕ) :
    Subsingleton (HomotopyClasses (disc T) (n + 1) x) :=
  homotopyClasses_subsingleton (disc_emptyOrContractibleMaps T) x n

/-! Precision: the hypothesis fails for spheres, and antisymmetry is not enough. -/

example : ¬ EmptyOrContractibleMaps (TopCat.toSSet.obj (SphT 0)) :=
  sphere_not_emptyOrContractibleMaps 0

example : ¬ EmptyOrContractibleMaps (TopCat.toSSet.obj (SphT 1)) :=
  sphere_not_emptyOrContractibleMaps 1

/-- One vertex (one-point homotopy poset), yet `π₂` is nontrivial and the hypothesis fails. -/
example : Subsingleton ((basedSubcomplex (pt (T := SphT 1) (south 1)) : SSet.{0}) _⦋0⦌) ∧
    ¬ EmptyOrContractibleMaps (basedSubcomplex (pt (T := SphT 1) (south 1)) : SSet.{0}) :=
  ⟨(based_sphere_antisymmetric_not_hypothesis 1).1,
    (based_sphere_antisymmetric_not_hypothesis 1).2.2⟩

/-! Conditional sphere incompatibility. -/

example (X : SSet.{0}) (h : EmptyOrContractibleMaps X)
    (s : TopCat.toSSet.obj (SphT 1) ⟶ (core X : SSet.{0}))
    (r : (core X : SSet.{0}) ⟶ TopCat.toSSet.obj (SphT 1)) (hsr : s ≫ r = 𝟙 _) : False :=
  core_not_retract_sphere h 1 s r hsr

/-! Realization. -/

example (K : SSet.{0}) [KanComplex K] (h : EmptyOrContractibleMaps K) (t₀ : SSet.toTop.obj K)
    (f : (TopCat.toSSet.obj (SSet.toTop.obj K)).PtSimplex 2 (pt t₀)) :
    Nonempty ((SingularLoops.cont f.map).HomotopyRel (ContinuousMap.const _ t₀)
      (SingularRelHomotopy.boundarySet 2)) :=
  realization_nullRel h 1 t₀ f

/--
info: 'NaturalCoherence.QuasiCore.core_homotopyClasses_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms core_homotopyClasses_subsingleton

/--
info: 'NaturalCoherence.QuasiCore.core_not_retract_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms core_not_retract_sphere

/--
info: 'NaturalCoherence.QuasiCore.core_realization_nullRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms core_realization_nullRel

end QuasiCoreTests

/-! ### Section 40: `π₂ (Sing S²) ≃ ℤ` as pointed sets through the Hopf fibration -/

namespace SphereTwoPiTests

open SingularRelHomotopy SphereQuotient ActualSpheres Geometric SingularLoops SphereTwoPi

/-- `π₂ (Sing S², y) ≃ ℤ` at every vertex `y` of the actual sphere, sending the base class to `0`
(a bijection of pointed sets). -/
example (y : Sph 1) :
    ∃ e : HomotopyClasses (TopCat.toSSet.obj (SphT 1)) 2 (pt y) ≃ ℤ, e HomotopyClasses.one = 0 :=
  exists_pi2Equiv y

/-- At the south pole, the class of the quotient simplex `sigma 1` goes to `1`. -/
example : pi2EquivS (HomotopyClasses.mk (sigma 1)) = 1 ∧ pi2EquivS HomotopyClasses.one = 0 :=
  ⟨pi2EquivS_sigma, pi2EquivS_one⟩

/-- The Hopf degree of the quotient simplex for the explicit south frame is `-1`. -/
example : deg sigmaS = -1 := deg_sigmaS

/-- Two pointed triangles of `Sing S²` of the same Hopf degree are homotopic rel `∂Δ²`. -/
example (b : OrthonormalBasis (Fin 3) ℝ (E 1)) (f g : Pt2 b) (h : deg f = deg g) :
    HomotopyClasses.mk f = HomotopyClasses.mk g := mk_eq_of_deg_eq h

/-- Relative Hopf lifting along a contraction, on the concrete compact space `Δ²`. -/
example (b : OrthonormalBasis (Fin 3) ℝ (E 1)) (h : C(D2, Sph 1)) (v : Sph 2)
    (hv : HopfBundle.hopfS b v = h v0) :
    ∃ L : C(D2, Sph 2), (∀ x, HopfBundle.hopfS b (L x) = h x) ∧ L v0 = v :=
  HopfBundle.exists_lift b ctrC v0 ctr_zero ctr_one ctr_v0 h v hv

/--
info: 'NaturalCoherence.SphereTwoPi.exists_pi2Equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_pi2Equiv
/--
info: 'NaturalCoherence.SphereTwoPi.pi2EquivS_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pi2EquivS_sigma
/--
info: 'NaturalCoherence.SphereTwoPi.degClass_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms degClass_injective
/--
info: 'NaturalCoherence.SphereTwoPi.degClass_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms degClass_surjective
/--
info: 'NaturalCoherence.HopfBundle.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HopfBundle.exists_lift
/--
info: 'NaturalCoherence.SingularRelHomotopy.homotopyClasses_mk_eq_mk_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms homotopyClasses_mk_eq_mk_iff

end SphereTwoPiTests

/-! ### Section 41: core of a quasicategory; Kan reduction to `CoreOuterHornsFill` (no Joyal) -/

section QuasiCoreKanTests

open QuasiCore ActualSpheres SphereQuotient Geometric Based

/-! Two-out-of-three and special `2`-horns in a quasicategory (unconditional). -/

example (X : SSet.{u}) [Quasicategory X] {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (c : Edge.CompStruct f g h) (hf : IsInvEdge f.edge) (hh : IsInvEdge h.edge) :
    IsInvEdge g.edge :=
  isInvEdge_right c hf hh

example (X : SSet.{u}) [Quasicategory X] {x₀ x₁ x₂ : X _⦋0⦌} (f : Edge x₀ x₁)
    (hf : IsInvEdge f.edge) (g : Edge x₀ x₂) : ∃ h : Edge x₁ x₂, Nonempty (Edge.CompStruct f h g) :=
  exists_compStruct_of_left f hf g

/-- The core of a quasicategory is a quasicategory. -/
example (X : SSet.{u}) [Quasicategory X] : Quasicategory (core X : SSet.{u}) := inferInstance

/-- Kan-ness of the core is equivalent to its outer horns of dimension `≥ 3` filling
(`CoreOuterHornsFill`). This is a reduction, not Joyal's theorem: `CoreOuterHornsFill` is not
proved here. -/
example (X : SSet.{u}) [Quasicategory X] :
    KanComplex (core X : SSet.{u}) ↔ CoreOuterHornsFill X :=
  kanComplex_core_iff

/-- Instantiation of the conditional component statement for nerves of preorders (the residual
`CoreOuterHornsFill` is kept as a hypothesis here; it is not proved in this file). -/
example (P : Type) [Preorder P] (h : CoreOuterHornsFill (nerve P))
    (x : (core (nerve P) : SSet.{0}) _⦋0⦌) : IsContractibleKan (Comp x) :=
  core_comp_isContractibleKan h (nerve_emptyOrContractibleMaps P) x

/-- Under the hypothesis the homotopy category is thin. -/
example (P : Type) [Preorder P] {x y : (nerve P) _⦋0⦌} (p q : Edge x y) : hoHom p = hoHom q :=
  hoHom_eq_of_maps (nerve_emptyOrContractibleMaps P) p q

/-- Components of a Kan complex with the hypothesis satisfy `IsContractibleKan` (every sphere
bounds; not topological contractibility); e.g. discrete sets. -/
example (T : Type u) (x : disc T _⦋0⦌) : IsContractibleKan (Comp x) :=
  isContractibleKan_comp (disc_emptyOrContractibleMaps T) x

/--
info: 'NaturalCoherence.QuasiCore.kanComplex_core_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kanComplex_core_iff

/--
info: 'NaturalCoherence.QuasiCore.tower_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tower_conditional

/-! Section 44: Joyal's special outer horns in dimension `3` (unconditional). -/

/-- `Λ[3, 0]` with invertible `0 → 1` fills in any quasicategory (simplex form, exact faces). -/
example (X : SSet.{u}) [Quasicategory X] {a b c : X _⦋2⦌} (hab : X.δ 1 a = X.δ 1 b)
    (hac : X.δ 2 a = X.δ 1 c) (hbc : X.δ 2 b = X.δ 2 c) (hf : IsInvEdge (X.δ 2 c)) :
    ∃ w : X _⦋3⦌, X.δ 1 w = a ∧ X.δ 2 w = b ∧ X.δ 3 w = c :=
  joyal3_left hab hac hbc hf

/-- `Λ[3, 3]` with invertible `2 → 3` fills in any quasicategory (simplex form, exact faces). -/
example (X : SSet.{u}) [Quasicategory X] {A B C : X _⦋2⦌} (hAB : X.δ 0 A = X.δ 0 B)
    (hAC : X.δ 1 A = X.δ 0 C) (hBC : X.δ 1 B = X.δ 1 C) (hh : IsInvEdge (X.δ 0 A)) :
    ∃ w : X _⦋3⦌, X.δ 0 w = A ∧ X.δ 1 w = B ∧ X.δ 2 w = C :=
  joyal3_right hAB hAC hBC hh

/-- Horn form of `Λ[3, 0]`: the extension restricts to the given horn. -/
example (X : SSet.{u}) [Quasicategory X] (σ₀ : (Λ[3, 0] : SSet.{u}) ⟶ X)
    (hf : IsInvEdge (X.δ 2 (yonedaEquiv (horn.ι 0 3 (by decide) ≫ σ₀)))) :
    ∃ σ : Δ[3] ⟶ X, σ₀ = Λ[3, 0].ι ≫ σ :=
  joyal_hornFilling_three_zero σ₀ hf

/-- Horn form of `Λ[3, 3]`. -/
example (X : SSet.{u}) [Quasicategory X] (σ₀ : (Λ[3, 3] : SSet.{u}) ⟶ X)
    (hh : IsInvEdge (X.δ 0 (yonedaEquiv (horn.ι 3 0 (by decide) ≫ σ₀)))) :
    ∃ σ : Δ[3] ⟶ X, σ₀ = Λ[3, 3].ι ≫ σ :=
  joyal_hornFilling_three_three σ₀ hh

/-- The dimension-`3` outer horns of the core extend in `X`, with no residual hypothesis. -/
example (X : SSet.{u}) [Quasicategory X] (σ₀ : (Λ[3, 0] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ τ : Δ[3] ⟶ X, Λ[3, 0].ι ≫ τ = σ₀ ≫ (core X).ι :=
  core_outerHornFilling_three (Or.inl rfl) σ₀

example (X : SSet.{u}) [Quasicategory X] (σ₀ : (Λ[3, 3] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ τ : Δ[3] ⟶ X, Λ[3, 3].ι ≫ τ = σ₀ ≫ (core X).ι :=
  core_outerHornFilling_three (Or.inr rfl) σ₀

/-- The residual now starts in dimension `4` (a reduction, not Joyal's theorem). -/
example (X : SSet.{u}) [Quasicategory X] :
    KanComplex (core X : SSet.{u}) ↔ CoreOuterHornsFillFour X :=
  kanComplex_core_iff_four

example (X : SSet.{u}) [Quasicategory X] : CoreOuterHornsFill X ↔ CoreOuterHornsFillFour X :=
  coreOuterHornsFill_iff_four

/--
info: 'NaturalCoherence.QuasiCore.joyal_hornFilling_three_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms joyal_hornFilling_three_zero

/--
info: 'NaturalCoherence.QuasiCore.joyal_hornFilling_three_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms joyal_hornFilling_three_three

/--
info: 'NaturalCoherence.QuasiCore.kanComplex_core_iff_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kanComplex_core_iff_four

end QuasiCoreKanTests

/-! ### Section 42: the actual chosen unitors of `Sing S²` at the degenerate loop -/

section SphereUnitorsTests

open SphereUnitors SphereTwoPi ActualSpheres SphereQuotient

/-! Horn selection: the chosen filler of `(e, e)` is the quotient triangle, so `e ⋆ e = e`; every
other horn keeps its classical filler. -/

example : chosenS2.fill hornEE = (sigma 1).map := chosenS2_fill_hornEE

example : NS.compSimplex e e = SSet.yonedaEquiv (sigma 1).map := compSimplex_e

example : NS.compPath e e = e := compPath_e

example (h : (Λ[2, 0] : SSet.{0}) ⟶ XS) :
    chosenS2.fill h = (ChosenKan.ofKanComplex XS).fill h :=
  chosenS2_fill_of_ne h (by decide)

/-! The two actual chosen unitors: normalised label `-1` (`[σ] ↦ 1`), the same class, not the
base point, and no exact `Path3` to the identity `2`-cell in either direction. -/

example : label lam = -1 ∧ label rho = -1 := ⟨label_lam, label_rho⟩

example : label lam = label rho := label_lam_eq_label_rho

example : label idCell = 0 := label_idCell

example : IsEmpty (NS.Path3 lam idCell) := not_path3_lam.1

example : IsEmpty (NS.Path3 idCell rho) := not_path3_rho.2

/-- Raw Hopf degrees for the explicit frame `bS` (where `deg σ = -1`): both unitors have raw
degree `+1`. -/
example : deg (castPt base_bS.symm (cellPt lam)) = 1 := by
  have := (deg_unitors_eq_neg bS base_bS).1
  rw [this, show castPt base_bS.symm (sigma 1) = sigmaS from rfl, deg_sigmaS]
  rfl

/-- The boundary equation applied to a degenerate `3`-simplex `s₀ σ` (faces `σ, σ, c, c`). -/
example (T : XS _⦋3⦌) (f : Fin 4 → XS.PtSimplex 2 a)
    (hf : ∀ i, SSet.yonedaEquiv.symm (XS.δ i T) = (f i).map) :
    pi2EquivS (HomotopyClasses.mk (f 1)) - pi2EquivS (HomotopyClasses.mk (f 0)) =
      pi2EquivS (HomotopyClasses.mk (f 2)) - pi2EquivS (HomotopyClasses.mk (f 3)) := by
  have := class_alternating T f hf
  omega

/--
info: 'NaturalCoherence.SphereUnitors.unitors_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unitors_class

/--
info: 'NaturalCoherence.SphereUnitors.not_path3_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_path3_lam

/--
info: 'NaturalCoherence.SphereUnitors.not_path3_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_path3_rho

/--
info: 'NaturalCoherence.SphereUnitors.deg_alternating' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms deg_alternating

/--
info: 'NaturalCoherence.SphereUnitors.deg_unitors_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms deg_unitors_eq_neg

end SphereUnitorsTests

/-! ### Section 43: the sphere examples in `K(S²)` and `K(S³)` -/

section BasedSphereExamplesTests

open BasedSphereExamples SphereUnitors SphereTwoPi ActualSpheres Based Geometric

/-! `K(T)` is the based-vertex subcomplex of `Sing T`, a Kan complex with one vertex. -/

example (T : TopCat.{0}) (t₀ : T) : K T t₀ = (basedSubcomplex (pt t₀) : SSet.{0}) := rfl

noncomputable example : KanComplex KS := inferInstance

noncomputable example : Unique (KS _⦋0⦌) := basedSubcomplex_vertex_unique _

/-! The chosen structure on `K(S²)`: exactly the `(e, e)` override, by the lift of `σ`. -/

example : chosenK.fill hornEEK = sigK := chosenK_fill_hornEE

example : sigK ≫ (basedSubcomplex a).ι = (sigma 1).map := rfl

example (h : (Λ[2, 0] : SSet.{0}) ⟶ KS) :
    chosenK.fill h = (ChosenKan.ofKanComplex KS).fill h :=
  chosenK_fill_of_ne h (by decide)

example (h : (Λ[3, 1] : SSet.{0}) ⟶ KS) :
    chosenK.fill h = (ChosenKan.ofKanComplex KS).fill h :=
  chosenK_fill_of_ne h (by decide)

example : NK.compSimplex eK eK = SSet.yonedaEquiv sigK := compSimplex_eK

example : NK.compPath eK eK = eK := compPath_eK

/-! Unitor classes in `K(S²)` itself, in the numerical coordinate `degK` (Hopf degree). -/

example : degK (HomotopyClasses.mk (cellPtK lamK)) = -1 := degK_unitors.1

example : degK (HomotopyClasses.mk (cellPtK rhoK)) = -1 := degK_unitors.2.1

example : degK HomotopyClasses.one = 0 ∧ degK (HomotopyClasses.mk (pullPt (sigma 1))) = 1 :=
  degK_const_sigma

example : HomotopyClasses.mk (cellPtK lamK) ≠ HomotopyClasses.one := unitorsK_class.2.2.1

example : IsEmpty (NK.Path3 lamK idCellK) := not_path3K.1

example : IsEmpty (NK.Path3 idCellK rhoK) := not_path3K.2.2.2

/-- The transported labels of section 42's structure are section 42's labels. -/
example : ofS2.labelP ofS2.lam = -1 := ofS2.labelP_lam

example : ofK.labelP lamK = label lam := labelP_lamK_eq.1

/-! `K(S³)`: constant versus quotient tetrahedron. -/

example : ∂Δ[3].ι ≫ tetQ.map = ∂Δ[3].ι ≫ tetC.map := tet_same_boundary

example : HomotopyClasses.mk tetQ ≠ HomotopyClasses.mk tetC := tet_class_ne

example : IsEmpty (PtSimplex.RelStruct₀ tetC tetQ) := tet_not_relStruct₀.2

/--
info: 'NaturalCoherence.BasedSphereExamples.unitorsK_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unitorsK_class

/--
info: 'NaturalCoherence.BasedSphereExamples.not_path3K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_path3K

/--
info: 'NaturalCoherence.BasedSphereExamples.degK_const_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms degK_const_sigma

/--
info: 'NaturalCoherence.BasedSphereExamples.tet_not_relStruct₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tet_not_relStruct₀

/--
info: 'NaturalCoherence.BasedSphereExamples.tet_no_filler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tet_no_filler

end BasedSphereExamplesTests
section RealizedContractionTests

open RealizedContraction QuasiCore HomotopyDiagonal

/-! A contractible Kan complex has a simplicial contraction and a contractible realization; no
horn filling is assumed. -/

example {C : SSet.{u}} (hC : IsContractibleKan C) : SimpliciallyContractible C :=
  simpliciallyContractible_of_isContractibleKan hC

example {C : SSet.{u}} (hC : IsContractibleKan C) : ContractibleSpace (SSet.toTop.obj C) :=
  contractibleSpace_toTop_of_isContractibleKan hC

/-- A simplicial homotopy realizes, with the realized maps at its ends. -/
example {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (SSet.nnToTop.map f).hom.Homotopic (SSet.nnToTop.map g).hom :=
  ⟨realizeHomotopy H⟩

/-- The cylinder comparison has the realized inclusions as its ends. -/
example (X : SSet.{u}) (z : SSet.nnToTop.obj X) :
    realizeCylinder X (0, z) = SSet.nnToTop.map SSet.ι₀ z ∧
      realizeCylinder X (1, z) = SSet.nnToTop.map SSet.ι₁ z :=
  ⟨realizeCylinder_zero X z, realizeCylinder_one X z⟩

/-- Core components under the explicit residual, and unconditionally for preorder nerves. -/
example {X : SSet.{u}} [X.Quasicategory] (hres : CoreOuterHornsFill X)
    (h : EmptyOrContractibleMaps X) (x : (core X : SSet.{u}) _⦋0⦌) :
    ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  core_comp_realization_contractibleSpace hres h x

example {X : SSet.{u}} [X.Quasicategory] (hres : CoreOuterHornsFillFour X)
    (h : EmptyOrContractibleMaps X) (x : (core X : SSet.{u}) _⦋0⦌) :
    ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  core_comp_realization_contractibleSpace_four hres h x

example (P : Type) [Preorder P] (x : (core (nerve P) : SSet.{0}) _⦋0⦌) :
    ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  nerve_core_comp_realization_contractibleSpace x

/--
info: 'NaturalCoherence.RealizedContraction.contractibleSpace_toTop_of_isContractibleKan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contractibleSpace_toTop_of_isContractibleKan

/--
info: 'NaturalCoherence.RealizedContraction.core_comp_realization_contractibleSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms core_comp_realization_contractibleSpace

/--
info: 'NaturalCoherence.RealizedContraction.nerve_core_comp_realization_contractibleSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nerve_core_comp_realization_contractibleSpace

end RealizedContractionTests


/-! ### Section 46: Joyal's theorem; special outer horns in all dimensions -/

section JoyalCoreTests

open QuasiCore JoyalCore

/-- `Λ[n, 0]` for every `n ≥ 2`, with invertible edge `0 → 1` (the edge as a simplex of the horn). -/
example (X : SSet.{u}) [Quasicategory X] (k : ℕ) (σ₀ : (Λ[k + 2, 0] : SSet.{u}) ⟶ X)
    (hf : IsInvEdge (σ₀.app _ (JoyalSpecial.e01 k))) :
    ∃ σ : Δ[k + 2] ⟶ X, σ₀ = Λ[k + 2, 0].ι ≫ σ :=
  JoyalSpecial.joyal_hornFilling_zero k σ₀ hf

/-- `Λ[n, n]` for every `n ≥ 2`, with invertible last edge `n - 1 → n`. -/
example (X : SSet.{u}) [Quasicategory X] (k : ℕ)
    (σ₀ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ X)
    (hf : IsInvEdge (X.map (glast k).op
      (yonedaEquiv (horn.ι (Fin.last (k + 2)) 0 (by simp) ≫ σ₀)))) :
    ∃ σ : Δ[k + 2] ⟶ X, σ₀ = Λ[k + 2, Fin.last (k + 2)].ι ≫ σ :=
  joyal_hornFilling_last k σ₀ hf

/-- The edge in `joyal_hornFilling_last` is the edge `k → k + 1` of the `0`-th face. -/
example (k : ℕ) : ((glast k).toOrderHom 0).val = k ∧
    ((glast k).toOrderHom 1).val = k + 1 := ⟨rfl, rfl⟩

/-- The residual of section 44 is a theorem. -/
example (X : SSet.{u}) [Quasicategory X] : CoreOuterHornsFillFour X :=
  coreOuterHornsFillFour X

example (X : SSet.{u}) [Quasicategory X] : CoreOuterHornsFill X :=
  coreOuterHornsFill X

/-- **Joyal's theorem**, found by instance search. -/
example (X : SSet.{u}) [Quasicategory X] : KanComplex (core X : SSet.{u}) := inferInstance

/-- The opposite of a quasicategory is a quasicategory. -/
example (X : SSet.{u}) [Quasicategory X] : Quasicategory X.op := inferInstance

/-- Realized core components, with no residual hypothesis. -/
example (X : SSet.{u}) [Quasicategory X] (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{u}) _⦋0⦌) : ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  core_comp_realization_contractibleSpace' h x

/--
info: 'NaturalCoherence.JoyalSpecial.joyal_hornFilling_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JoyalSpecial.joyal_hornFilling_zero

/--
info: 'NaturalCoherence.JoyalCore.joyal_hornFilling_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms joyal_hornFilling_last

/--
info: 'NaturalCoherence.JoyalCore.kanComplex_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kanComplex_core

/--
info: 'NaturalCoherence.JoyalCore.core_comp_realization_contractibleSpace'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms core_comp_realization_contractibleSpace'

end JoyalCoreTests

section SphereModelTests

open SphereModel BasedSphereExamples ActualSpheres Based Geometric

/-! The Hurewicz class is invariant under `RelStruct₀` in any simplicial set, any coefficients. -/

example {C : Type} [Category.{0} C] [HasCoproducts.{0} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (X : SSet.{0}) (x : X _⦋0⦌)
    (f g : X.PtSimplex 3 x) (ρ : PtSimplex.RelStruct₀ f g) :
    hurewicz R f = hurewicz R g :=
  hurewicz_eq_of_relStruct₀ R ρ

/-! The sphere model `Δ[3]/∂Δ[3]` has dimension `3`, its top simplex is its only nondegenerate
`3`-simplex, and `H₃(Δ[3]/∂Δ[3]; ℤ) ≅ ℤ` with the tautological class as generator. -/

example : (sphereModel.{0} 3).HasDimensionLT 4 := inferInstance

example (t : (sphereModel.{0} 3) _⦋3⦌) (ht : t ∈ (sphereModel.{0} 3).nonDegenerate 3) : t = ιS :=
  eq_ιS_of_mem_nonDegenerate (n := 2) t ht

example : hurewicz Zc (taut.{0} 3) ≫ (homologyIso Zc 1).hom = 𝟙 Zc :=
  hurewicz_taut_homologyIso Zc 1

/-! Integer degrees of self-maps of the model: `1` for the identity, `0` for the constant map. -/

example : modelDegree 1 (𝟙 _) = 1 := modelDegree_id 1

example : modelDegree 1 (const (base : (sphereModel.{0} 3) _⦋0⦌)) = 0 := modelDegree_const 1

example : modelDegree 1 (classify (taut.{0} 3)) = 1 := modelDegree_taut 1

/-! The `S³` tetrahedra: `[tetC] ↦ 0`, `[tetQ] ↦` the image of the generator under `q̂`. -/

example : hurewiczClass Zc (HomotopyClasses.mk tetC) = 0 := hurewicz_tetC Zc

example : hurewicz Zc tetQ = (homologyIso Zc 1).inv ≫ SSet.homologyMap (classify tetQ) Zc 3 :=
  hurewicz_tetQ Zc

/--
info: 'NaturalCoherence.SphereModel.hurewicz_eq_of_relStruct₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hurewicz_eq_of_relStruct₀

/--
info: 'NaturalCoherence.SphereModel.hurewicz_taut_homologyIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hurewicz_taut_homologyIso

/--
info: 'NaturalCoherence.SphereModel.hurewicz_eq_homologyIso_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hurewicz_eq_homologyIso_inv

/--
info: 'NaturalCoherence.SphereModel.modelDegree_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms modelDegree_const

/--
info: 'NaturalCoherence.SphereModel.hurewicz_tetQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hurewicz_tetQ

/--
info: 'NaturalCoherence.SphereModel.degree_of_isIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms degree_of_isIso

end SphereModelTests

section CoreComponentsTests

open QuasiCore CoreComponents

/-- Every edge of a Kan complex is invertible. -/
example (K : SSet.{u}) [KanComplex K] (s : K _⦋1⦌) : IsInvEdge s := isInvEdge_of_kanComplex s

/-- Every Kan subcomplex of an arbitrary simplicial set lies in the core. -/
example (X : SSet.{u}) (A : X.Subcomplex) [KanComplex A.toSSet] : A ≤ core X :=
  le_core_of_kanComplex A

/-- Maps from Kan complexes land in the core. -/
example (K X : SSet.{u}) [KanComplex K] (φ : K ⟶ X) : Subcomplex.range φ ≤ core X :=
  range_le_core φ

/-- The core of a quasicategory is its greatest Kan subcomplex. -/
example (X : SSet.{u}) [Quasicategory X] :
    IsGreatest (Set.ofPred fun A : X.Subcomplex => KanComplex A.toSSet) (core X) :=
  isGreatest_core X

/-- For any simplicial set, `|Comp x|` is homeomorphic to the path component of the realized
vertex `x` in `|K|`, and the homeomorphism is the realized inclusion. -/
noncomputable example (K : SSet.{u}) (x : K _⦋0⦌) :
    SSet.toTop.obj (Comp x) ≃ₜ pathComponent (vertexPtTop K x) :=
  compHomeoPathComponentVertex x

example (K : SSet.{u}) (x : K _⦋0⦌) (q p : SSet.toTop.obj (Comp x)) :
    (compHomeoPathComponent x q p : SSet.toTop.obj K) = SSet.toTop.map (compSub x).ι p := rfl

/-- The realized component is clopen and is the path component of each of its points. -/
example (K : SSet.{u}) (x : K _⦋0⦌) (q : SSet.toTop.obj (Comp x)) :
    IsClopen (Set.range (realizeι x)) ∧ pathComponent (realizeι x q) = Set.range (realizeι x) :=
  ⟨isClopen_range_toTop_ι x, pathComponent_eq_range x q⟩

/-- Every path component of `|K|` arises this way. -/
example (K : SSet.{u}) (p : SSet.toTop.obj K) :
    ∃ (v : K _⦋0⦌) (q : SSet.toTop.obj (Comp v)), realizeι v q = p ∧
      pathComponent p = Set.range (realizeι v) :=
  exists_pathComponent_eq p

/-- Topological path components of realized vertices are the simplicial `π₀`-classes. -/
example (K : SSet.{u}) (v w : K _⦋0⦌) :
    vertexPtTop K w ∈ pathComponent (vertexPtTop K v) ↔ π₀.mk w = π₀.mk v :=
  vertexPt_mem_pathComponent_iff v w

/-- Every point of a realized simplex goes to the class of its vertices. -/
example (K : SSet.{u}) (n : ℕ) (s : K _⦋n⦌) (w : ⦋n⦌.toTopObj) (k : Fin (n + 1)) :
    realizedπ₀ K (K.characteristicMapAt _ s w) = cls (CoreComponents.vtx s k) :=
  (realizedπ₀_char _ s w).trans (classOf_eq_vtx s k)

/-- Path components of `|core X|` are contractible under `EmptyOrContractibleMaps X`. -/
example (X : SSet.{u}) [Quasicategory X] (h : EmptyOrContractibleMaps X)
    (p : SSet.toTop.obj (core X : SSet.{u})) : ContractibleSpace (pathComponent p) :=
  core_pathComponent_contractibleSpace h p

example {P : Type u} [Preorder P] (p : SSet.toTop.obj (core (nerve P) : SSet.{u})) :
    ContractibleSpace (pathComponent p) :=
  nerve_core_pathComponent_contractibleSpace p

/--
info: 'NaturalCoherence.CoreComponents.isGreatest_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isGreatest_core

/--
info: 'NaturalCoherence.CoreComponents.compHomeoPathComponentVertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compHomeoPathComponentVertex

/--
info: 'NaturalCoherence.CoreComponents.vertexPt_mem_pathComponent_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexPt_mem_pathComponent_iff

/--
info: 'NaturalCoherence.CoreComponents.core_pathComponent_contractibleSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms core_pathComponent_contractibleSpace

end CoreComponentsTests

section PresheafKleisliTests

open PresheafKleisli QuasiCore

/-! Presheaves on the point are sets by evaluation; the Kleisli hom groupoid at the terminal
object is the groupoid of sets, one universe up. -/

example : PSh.{0} ≌ Type := presheafEval

example (F : PSh.{0}) : presheafEval.functor.obj F = F.obj (Opposite.op ⟨⟨⟩⟩) := rfl

example : CategoryTheory.Core KlHom.{0} ≌ DiscSpaces.{0} := kleisliHomCoreEquiv

/-! The discrete two-point space has exactly two self-equivalences, and they are `𝟙`, `swapTwo`. -/

example : Nat.card (two.{0} ⟶ two.{0}) = 2 := card_aut_two

example : swapTwo.{0} ≠ 𝟙 two := swapTwo_ne_id

example : Nat.card ((LMap (nerve DiscSpaces.{0}) twoV twoV) _⦋0⦌) = 2 := card_lmap_two

/-! The loops at `two` defeat empty-or-contractible mapping spaces in the nerve of discrete
spaces, and in any model of the Kleisli construction satisfying the comparison assumption. -/

example : ¬ EmptyOrContractible (LMap (nerve DiscSpaces.{0}) twoV twoV) :=
  nerve_lmap_two_not_emptyOrContractible

example : ¬ EmptyOrContractibleMaps (nerve DiscSpaces.{0}) :=
  not_emptyOrContractibleMaps_discSpaces

example (K : SSet.{1}) (t : K _⦋0⦌) (incl : nerve DiscSpaces.{0} ⟶ LMap K t t)
    (trunc : LMap K t t ⟶ nerve DiscSpaces.{0}) (h : incl ≫ trunc = 𝟙 _) :
    ¬ EmptyOrContractibleMaps K :=
  (KleisliDiscreteComparison.ofRetract incl trunc h).not_emptyOrContractibleMaps

example (K : SSet.{1}) (t : K _⦋0⦌) (c : KleisliDiscreteComparison.{0} K t) :
    ¬ EmptyOrContractible (LMap K t t) :=
  c.lmap_not_emptyOrContractible

/--
info: 'NaturalCoherence.PresheafKleisli.card_aut_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_aut_two

/--
info: 'NaturalCoherence.PresheafKleisli.not_emptyOrContractibleMaps_discSpaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_emptyOrContractibleMaps_discSpaces

/--
info: 'NaturalCoherence.PresheafKleisli.KleisliDiscreteComparison.not_emptyOrContractibleMaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KleisliDiscreteComparison.not_emptyOrContractibleMaps

end PresheafKleisliTests

section AnodyneHomologyTests

open AnodyneHomology SphereModel BasedSphereExamples ActualSpheres Based Geometric
  HomotopicalAlgebra

/-! Horn inclusions induce isomorphisms on homology, with any coefficients. -/

example : IsIso (SSet.homologyMap (Λ[3, 1].ι : _ ⟶ Δ[3]) Zc 2) := inferInstance

example {C : Type} [Category.{0} C] [Preadditive C] [HasCoproducts.{0} C]
    [CategoryWithHomology C] (R : C) (n d : ℕ) (k : Fin (n + 2)) :
    IsIso (SSet.homologyMap (Λ[n + 1, k].ι : _ ⟶ Δ[n + 1]) R d) := inferInstance

/-! Anodyne extensions induce monomorphic quasi-isomorphisms of chain complexes, hence
isomorphisms on homology (integer coefficients). -/

example {X Y : SSet.{0}} (f : X ⟶ Y) (hf : anodyneExtensions f) :
    Mono (SSet.chainComplexMap f Zc) ∧ QuasiIso (SSet.chainComplexMap f Zc) :=
  monoQis_chains_of_anodyne Zc f hf

example {X Y : SSet.{0}} (f : X ⟶ Y) (hf : anodyneExtensions f) (d : ℕ) :
    IsIso (SSet.homologyMap f Zc d) :=
  isIso_homologyMap_of_anodyne Zc f hf d

/-! The Kan fibrant replacement of `Δ[3]/∂Δ[3]` and `Sing` of its realization: `H₃ ≅ ℤ`,
generated by the quotient class. -/

example : KanComplex (repl 3) := inferInstance

example : anodyneExtensions (replι 3) := anodyneExtensions_replι 3

example : hurewicz Zc (taut.{0} 3) ≫ SSet.homologyMap (replι 3) Zc 3 ≫
    (replHomologyIso Zc 1).hom = 𝟙 Zc :=
  hurewicz_taut_replHomologyIso Zc 1

example : hurewicz Zc (taut.{0} 3) ≫ SSet.homologyMap (replSing 3) Zc 3 ≫
    (replSingHomologyIso Zc 1).hom = 𝟙 Zc :=
  hurewicz_taut_replSingHomologyIso Zc 1

/-! The `S³` hypothesis is equivalent to `H₃(φ; ℤ)` being an isomorphism for any extension `φ`
of `q̂` along the fibrant replacement. -/

example : ∃ φ : repl 3 ⟶ KS3, replι 3 ≫ φ = classify tetQ :=
  exists_extension _ (anodyneExtensions_replι 3)

example (φ : repl 3 ⟶ KS3) (hφ : replι 3 ≫ φ = classify tetQ) :
    IsIso (SSet.homologyMap (classify tetQ) Zc 3) ↔ IsIso (SSet.homologyMap φ Zc 3) :=
  isIso_q_iff _ (anodyneExtensions_replι 3) φ hφ

/--
info: 'NaturalCoherence.AnodyneHomology.isIso_homologyMap_horn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isIso_homologyMap_horn

/--
info: 'NaturalCoherence.AnodyneHomology.monoQis_chains_of_anodyne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms monoQis_chains_of_anodyne

/--
info: 'NaturalCoherence.AnodyneHomology.isIso_homologyMap_of_anodyne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isIso_homologyMap_of_anodyne

/--
info: 'NaturalCoherence.SphereModel.hurewicz_taut_replHomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hurewicz_taut_replHomologyIso

/--
info: 'NaturalCoherence.SphereModel.isIso_homologyMap_realizationUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isIso_homologyMap_realizationUnit

/--
info: 'NaturalCoherence.SphereModel.hurewicz_taut_replSingHomologyIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hurewicz_taut_replSingHomologyIso

/--
info: 'NaturalCoherence.SphereModel.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_extension

/--
info: 'NaturalCoherence.SphereModel.isIso_q_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isIso_q_iff

/--
info: 'NaturalCoherence.SphereModel.degree_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms degree_of_homotopyEquiv

end AnodyneHomologyTests

section HornSearchTests

open HornSearch Raw

/-! General statements at an arbitrary effective input. -/

noncomputable example (R0 : Raw) (h0 : R0.Lawful) (m : ℕ) :
    (eff R0 m).toSSet (stageIso h0 m).lawful ≅ Free.X (input h0) m :=
  (stageIso h0 m).iso

example (R0 : Raw) (h0 : R0.Lawful) (n : ℕ) (b : Fin (n + 2) → Word R0 n)
    (c : Word R0 (n + 1)) : check b c = true ↔ Fills h0 b (c.interp h0) :=
  check_iff h0 b c

example (R0 : Raw) (h0 : R0.Lawful) (n : ℕ) (b : Fin (n + 2) → Word R0 n)
    (hex : ∃ σ, Fills h0 b σ) : ∃ N, (search b N).isSome :=
  search_complete h0 b hex

example (R0 : Raw) (h0 : R0.Lawful) (d : ℕ) (y : (Free.obj (input h0)) _⦋d⦌) :
    ∃ w : Word R0 d, w.interp h0 = y := by
  obtain ⟨m, x, hx⟩ := interp_surjective h0 y
  exact ⟨⟨m, x⟩, hx⟩

example (R0 : Raw) (h0 : R0.Lawful) (n : ℕ) (b : UniformBoundary (input h0) (n + 1)) :
    ∃ w : Fin (n + 2) → Word R0 n, Represents h0 w b ∧
      ((∃ ω, IsNaturalFiller b ω) ↔ ∃ N, (search w N).isSome) := by
  obtain ⟨w, hw⟩ := exists_boundaryWords h0 b
  exact ⟨w, hw, exists_naturalFiller_iff_search h0 b w hw⟩

/-! The inner horn `Λ[2, 1]` (vertices `0, 1, 2`, edges `01`, `12`). The boundary `(2, 0)` of the
missing edge `0 → 2` has no filler among the stage-`0` words and has one at stage `1`. Both facts
are checked by the kernel (`decide +kernel`, no `native_decide`). -/

lemma effHorn_lawful (k : ℕ) (i : Fin (k + 2)) : (effHorn k i).Lawful :=
  subSimplex_lawful _ _ _

/-- The boundary words of the missing edge `0 → 2` of `Λ[2, 1]`. -/
def b02 : Fin 2 → Word (effHorn 1 1) 0 :=
  ![vertexWord (hP := _) 2 (by decide), vertexWord (hP := _) 0 (by decide)]

example : (search b02 0).isNone = true := by decide +kernel

lemma search_b02 : (search b02 1).isSome = true := by decide +kernel

/-- The missing edge of `Λ[2, 1]` has a filler in `F Λ[2, 1]`, found by the search. -/
theorem exists_fills_b02 : ∃ σ, Fills (effHorn_lawful 1 1) b02 σ :=
  (exists_search_iff (effHorn_lawful 1 1) b02).1 ⟨1, search_b02⟩

-- The certificate is a cell of stage `1` (compiled evaluation).
#guard ((search b02 1).map (·.1)) == some 1

/-! `∂Δ[1]` (two vertices, no edge): the search finds nothing up to stage `2` (compiled
evaluation; the search is only a semi-decision procedure, so this is a bounded check). -/

/-- The effective `∂Δ[1]`: the constant monotone maps. -/
def effBoundary1 : Raw :=
  subSimplex 1 (fun s => decide (∃ v, ∀ x, s x = v)) (fun s θ h => by
    rw [decide_eq_true_iff] at h ⊢
    obtain ⟨v, hv⟩ := h
    exact ⟨v, fun x => hv _⟩)

/-- The boundary words `(1, 0)` in `∂Δ[1]`. -/
def b10 : Fin 2 → Word effBoundary1 0 :=
  ![vertexWord (hP := _) 1 (by decide), vertexWord (hP := _) 0 (by decide)]

#guard (cands (R0 := effBoundary1) 2 1).length == 222
#guard (search b10 2).isNone

/-! The horn `Λ[3, 1]`: the boundary of the missing triangle `023` (faces `23`, `03`, `02`) is
filled at stage `1`, not at stage `0` (compiled evaluation). -/

/-- An edge of `Λ[3, 1]` as a stage-`0` word. -/
def edge31 (a b : Fin 4) (hh : decide (InHorn (1 : Fin 4) ![a, b]) = true) (hab : a ≤ b) :
    Word (effHorn 2 1) 1 :=
  ⟨0, ⟨![a, b], by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all, hh⟩⟩

/-- The boundary words of the missing triangle `023` of `Λ[3, 1]`. -/
def b023 : Fin 3 → Word (effHorn 2 1) 1 :=
  ![edge31 2 3 (by decide) (by decide), edge31 0 3 (by decide) (by decide),
    edge31 0 2 (by decide) (by decide)]

#guard (search b023 0).isNone
#guard ((search b023 1).map (·.1)) == some 1

/--
info: 'NaturalCoherence.Tests.exists_fills_b02' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_fills_b02

end HornSearchTests

end NaturalCoherence.Tests
