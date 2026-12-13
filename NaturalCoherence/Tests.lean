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
example (K : ChosenKan.{0}) (D : MixedData K) :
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
    (K L : ChosenKan.{0}) (f : K ⟶ L) (D : MixedData K) :
    K.toNKan.face 2 1 (mixedTetOf hω K D).simplex = D.track.simplex ∧
      K.toNKan.face 2 3 (mixedTetOf hω K D).simplex =
        (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).simplex ∧
      f.hom.app _ (mixedTetOf hω K D).simplex = (mixedTetOf hω L (D.map f)).simplex :=
  ⟨(mixedTetOf hω K D).face1, (mixedTetOf hω K D).face3, mixedTetOf_strict hω f D⟩

/-- **Track criterion, positive and negative directions.** The prescribed tetrahedron with face
`d₁ = θ` exists exactly when `θ` has the recipe track; e.g. for `θ` the recipe track itself, and,
conversely, any such tetrahedron forces a `3`-cell from the recipe track to `θ`. -/
example (K : ChosenKan.{0}) (D : MixedData K)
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
example (K L : ChosenKan.{0}) (f : K ⟶ L) (D : MixedData K) :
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
example (K : ChosenKan.{0}) (D : PentagonData K) : Nonempty (PentagonCell D) :=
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
example (K : ChosenKan.{0}) (D : MixedData K) :
    Nonempty (K.toNKan.Path3 (TrackCriterion.hornTrack _
      (K.toNKan.reflPath2 (K.toNKan.reflPath D.d))
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).toTriangle
      (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).toTriangle) D.track) :=
  (VerticalClasses.equal_iff_path3 _ _ _).1 D.hornTrack_eq

/-- **The pentagon front tracks agree**: the track read off from `d₀, d₂, d₃` is trivial. -/
example (K : ChosenKan.{0}) (D : PentagonData K) :
    Nonempty (K.toNKan.Path3 (TrackCriterion.hornTrack _
      (K.toNKan.reflPath2 (K.toNKan.reflPath D.e))
      (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s).toTriangle
      (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s))).toTriangle)
      (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s)))) :=
  (VerticalClasses.equal_iff_path3 _ _ _).1 D.hornTrack_eq

end Shapes

end NaturalCoherence.Tests
