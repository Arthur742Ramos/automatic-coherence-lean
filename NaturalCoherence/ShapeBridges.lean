import NaturalCoherence.Shapes
import NaturalCoherence.Tracks

/-!
# Bridges between the two representing-shape interfaces

Two independent tranches built representing shapes for the mixed-whiskering data and for four
composable edges:

* `Shapes.lean` (`NaturalCoherence.MixedData X`, `NaturalCoherence.PathData X`, with
  `MixedData.shape`, `PathData.shape`, `equiv`, and the fillers `MixedData.filler`,
  `PathData.filler` with `filler_strict`);
* `RepresentingShapes.lean` / `ShapeTetrahedra.lean` (`Shape.Mixed`, `Shape.Spine`, their
  `Simplices`, weak contractibility, the native data `ChosenKan.MixedData K`,
  `ChosenKan.PentagonData K`, the glued boundaries `mixedGlued`, `pentagonGlued`, and
  `mixedTetOf`, `pentagonCellOf` for any natural filler).

The canonical interface is the second one (it carries contractibility and the glued
boundaries). This file keeps the first one and checks that it is the same thing:

* `MixedData.equivMixedSimplices : MixedData X ≃ Shape.Mixed.Simplices X`,
  `PathData.equivSpineSimplices : PathData X ≃ Shape.Spine.Simplices X`;
* `MixedData.shapeIso : MixedData.shape ≅ Shape.Mixed`,
  `PathData.shapeIso : PathData.shape ≅ Shape.Spine` (representing objects of the same functor),
  with `shapeIso_comp_equiv`: the two classifications agree along the isomorphisms;
* `WeaklyContractible.of_iso`, hence `MixedData.shape_weaklyContractible`,
  `PathData.shape_weaklyContractible`: both raw shapes are weakly contractible too;
* `ChosenKan.mixedFillerOp`, `ChosenKan.pentagonFillerOp`: the fillers of `Shapes.lean`
  assembled into natural operations, with `isNaturalFiller_mixedFillerOp`,
  `isNaturalFiller_pentagonFillerOp`: they are natural fillers of the glued boundaries, and
  `mixedTetOf_fillerOp`, `pentagonCellOf_fillerOp`: `mixedTetOf` / `pentagonCellOf` at these
  natural fillers are the fillers of `Shapes.lean`.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence

open HigherLambdaModel.Lambda

/-! ### Weak contractibility is invariant under isomorphism -/

theorem WeaklyContractible.of_iso {A B : SSet.{u}} (e : A ≅ B) (hA : WeaklyContractible A) :
    WeaklyContractible B := by
  intro Z _
  have ht : toPt B = e.inv ≫ toPt A := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hinv : ∀ {P Q : SSet.{u}} (f : P ⟶ Q) (g : Q ⟶ P), f ≫ g = 𝟙 P →
      (MonoidalClosed.pre g).app Z ≫ (MonoidalClosed.pre f).app Z = 𝟙 _ := by
    intro P Q f g h
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, h, MonoidalClosed.pre_id]
    rfl
  have hb : Function.Bijective (mapπ₀ ((MonoidalClosed.pre e.inv).app Z)) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨mapπ₀ ((MonoidalClosed.pre e.hom).app Z), fun x => ?_, fun x => ?_⟩
    · rw [← mapπ₀_comp_apply, hinv e.hom e.inv e.hom_inv_id, mapπ₀_id_apply]
    · rw [← mapπ₀_comp_apply, hinv e.inv e.hom e.inv_hom_id, mapπ₀_id_apply]
  rw [ht, MonoidalClosed.pre_map, NatTrans.comp_app]
  have : mapπ₀ ((MonoidalClosed.pre (toPt A)).app Z ≫ (MonoidalClosed.pre e.inv).app Z) =
      mapπ₀ ((MonoidalClosed.pre e.inv).app Z) ∘ mapπ₀ ((MonoidalClosed.pre (toPt A)).app Z) :=
    funext fun x => mapπ₀_comp_apply _ _ x
  rw [this]
  exact hb.comp (hA Z)

/-! ### Mixed data -/

namespace MixedData

variable {X : SSet.{0}}

/-- Raw mixed data as the simplices classified by `Shape.Mixed` (the vertex `c` is the source
of `δ`). -/
def toMixedSimplices (D : MixedData X) : Shape.Mixed.Simplices X where
  α := D.α
  σ := D.η
  δ := D.δ
  tgt_α := D.hα
  pinch := by rw [D.hη, D.hδ]

/-- The simplices classified by `Shape.Mixed` as raw mixed data. -/
def ofMixedSimplices (S : Shape.Mixed.Simplices X) : MixedData X where
  α := S.α
  η := S.σ
  δ := S.δ
  c := X.δ 1 S.δ
  hα := S.tgt_α
  hη := S.pinch
  hδ := rfl

/-- **The two kinds of mixed data agree.** -/
def equivMixedSimplices : MixedData X ≃ Shape.Mixed.Simplices X where
  toFun := toMixedSimplices
  invFun := ofMixedSimplices
  left_inv D := by
    cases D
    simp only [toMixedSimplices, ofMixedSimplices, MixedData.mk.injEq, true_and]
    assumption
  right_inv _ := rfl

/-- Raw mixed data classified by a map out of `Shape.Mixed`. -/
noncomputable def classify (Y : SSet.{0}) : (Shape.Mixed ⟶ Y) ≃ MixedData Y :=
  (Shape.Mixed.equiv Y).trans equivMixedSimplices.symm

lemma classify_comp {Y Y' : SSet.{0}} (x : Shape.Mixed ⟶ Y) (g : Y ⟶ Y') :
    classify Y' (x ≫ g) = (classify Y x).map g := by
  apply ext'
  · change SSet.yonedaEquiv (Shape.Mixed.left ≫ x ≫ g) =
      g.app _ (SSet.yonedaEquiv (Shape.Mixed.left ≫ x))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  · change SSet.yonedaEquiv (Shape.Mixed.tri ≫ x ≫ g) =
      g.app _ (SSet.yonedaEquiv (Shape.Mixed.tri ≫ x))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  · change SSet.yonedaEquiv (Shape.Mixed.right ≫ x ≫ g) =
      g.app _ (SSet.yonedaEquiv (Shape.Mixed.right ≫ x))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  · change Y'.δ 1 (SSet.yonedaEquiv (Shape.Mixed.right ≫ x ≫ g)) =
      g.app _ (Y.δ 1 (SSet.yonedaEquiv (Shape.Mixed.right ≫ x)))
    rw [← Category.assoc, SSet.yonedaEquiv_comp, app_δ]

/-- **The two representing shapes of mixed data are isomorphic.** -/
noncomputable def shapeIso : shape ≅ Shape.Mixed where
  hom := desc (classify _ (𝟙 _))
  inv := (classify _).symm univ
  hom_inv_id := by
    apply hom_ext
    rw [map_comp, univ_map_desc, ← classify_comp, Category.id_comp, Equiv.apply_symm_apply]
    rfl
  inv_hom_id := by
    apply (classify _).injective
    rw [classify_comp, Equiv.apply_symm_apply, univ_map_desc]

/-- The classifications agree along `shapeIso`. -/
lemma equiv_eq_classify (f : shape ⟶ X) :
    equiv X f = classify X (shapeIso.inv ≫ f) := by
  rw [classify_comp]
  change univ.map f = (classify _ ((classify _).symm univ)).map f
  rw [Equiv.apply_symm_apply]

/-- **The raw mixed shape is weakly contractible.** -/
theorem shape_weaklyContractible : WeaklyContractible shape :=
  WeaklyContractible.of_iso shapeIso.symm Shape.Mixed.weaklyContractible

end MixedData

/-! ### Four composable edges -/

namespace PathData

variable {X : SSet.{0}}

/-- **The two kinds of composable-edge data agree.** -/
def equivSpineSimplices : PathData X ≃ Shape.Spine.Simplices X where
  toFun D := ⟨D.p, D.q, D.r, D.s, D.hpq.symm, D.hqr.symm, D.hrs.symm⟩
  invFun S := ⟨S.p, S.q, S.r, S.s, S.pq.symm, S.qr.symm, S.rs.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Raw composable edges classified by a map out of `Shape.Spine`. -/
noncomputable def classify (Y : SSet.{0}) : (Shape.Spine ⟶ Y) ≃ PathData Y :=
  (Shape.Spine.equiv Y).trans equivSpineSimplices.symm

lemma classify_comp {Y Y' : SSet.{0}} (x : Shape.Spine ⟶ Y) (g : Y ⟶ Y') :
    classify Y' (x ≫ g) = (classify Y x).map g := by
  apply ext'
  · change SSet.yonedaEquiv (Shape.Spine.e₀ ≫ x ≫ g) =
      g.app _ (SSet.yonedaEquiv (Shape.Spine.e₀ ≫ x))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  · change SSet.yonedaEquiv (Shape.Spine.e₁ ≫ x ≫ g) =
      g.app _ (SSet.yonedaEquiv (Shape.Spine.e₁ ≫ x))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  · change SSet.yonedaEquiv (Shape.Spine.e₂ ≫ x ≫ g) =
      g.app _ (SSet.yonedaEquiv (Shape.Spine.e₂ ≫ x))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  · change SSet.yonedaEquiv (Shape.Spine.e₃ ≫ x ≫ g) =
      g.app _ (SSet.yonedaEquiv (Shape.Spine.e₃ ≫ x))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]

/-- **The two representing shapes of four composable edges are isomorphic.** -/
noncomputable def shapeIso : shape ≅ Shape.Spine where
  hom := desc (classify _ (𝟙 _))
  inv := (classify _).symm univ
  hom_inv_id := by
    apply hom_ext
    rw [map_comp, univ_map_desc, ← classify_comp, Category.id_comp, Equiv.apply_symm_apply]
    rfl
  inv_hom_id := by
    apply (classify _).injective
    rw [classify_comp, Equiv.apply_symm_apply, univ_map_desc]

/-- The classifications agree along `shapeIso`. -/
lemma equiv_eq_classify (f : shape ⟶ X) :
    equiv X f = classify X (shapeIso.inv ≫ f) := by
  rw [classify_comp]
  change univ.map f = (classify _ ((classify _).symm univ)).map f
  rw [Equiv.apply_symm_apply]

/-- **The raw spine shape is weakly contractible.** -/
theorem shape_weaklyContractible : WeaklyContractible shape :=
  WeaklyContractible.of_iso shapeIso.symm Shape.Spine.weaklyContractible

end PathData

/-! ### The fillers of `Shapes.lean` are natural fillers of the glued boundaries -/

namespace ChosenKan

variable {K L : ChosenKan.{0}}

/-- The filler of `Shapes.lean` at native mixed data, typed as a prescribed tetrahedron. -/
noncomputable def mixedRawFiller (D : MixedData K) : MixedTet D :=
  NaturalCoherence.MixedData.filler D.α D.η D.δ

lemma mixedRawFiller_strict (f : K ⟶ L) (D : MixedData K) :
    f.hom.app _ (mixedRawFiller D).simplex = (mixedRawFiller (D.map f)).simplex :=
  NaturalCoherence.MixedData.filler_strict f D.α D.η D.δ

/-- The filler of `Shapes.lean` at native pentagon data. -/
noncomputable def pentagonRawFiller (D : PentagonData K) : PentagonCell D :=
  NaturalCoherence.PathData.filler D.p D.q D.r D.s

lemma pentagonRawFiller_strict (f : K ⟶ L) (D : PentagonData K) :
    f.hom.app _ (pentagonRawFiller D).simplex = (pentagonRawFiller (D.map f)).simplex :=
  NaturalCoherence.PathData.filler_strict f D.p D.q D.r D.s

/-- The fillers of `Shapes.lean`, assembled into a natural operation on `Shape.Mixed`. -/
noncomputable def mixedFillerOp : NatOp Shape.Mixed (Δ[3] : SSet.{0}) where
  op K x := SSet.yonedaEquiv.symm (mixedRawFiller (K.mixedEquiv x)).simplex
  nat K L f x := by
    rw [mixedEquiv_comp, ← mixedRawFiller_strict, SSet.yonedaEquiv_symm_comp]

/-- **They form a natural filler of the glued mixed boundary.** -/
theorem isNaturalFiller_mixedFillerOp : IsNaturalFiller mixedGlued mixedFillerOp := by
  intro K x
  rw [mixedGlued_eval]
  exact K.tetrahedron_boundary _ _ _ _ (mixedRawFiller (K.mixedEquiv x))

/-- `mixedTetOf` at this natural filler is the filler of `Shapes.lean`. -/
lemma mixedTetOf_fillerOp (K : ChosenKan.{0}) (D : MixedData K) :
    (mixedTetOf isNaturalFiller_mixedFillerOp K D).simplex = (mixedRawFiller D).simplex := by
  rw [mixedTetOf_simplex]
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The fillers of `Shapes.lean`, assembled into a natural operation on `Shape.Spine`. -/
noncomputable def pentagonFillerOp : NatOp Shape.Spine (Δ[3] : SSet.{0}) where
  op K x := SSet.yonedaEquiv.symm (pentagonRawFiller (K.spineEquiv x)).simplex
  nat K L f x := by
    rw [spineEquiv_comp, ← pentagonRawFiller_strict, SSet.yonedaEquiv_symm_comp]

/-- **They form a natural filler of the glued pentagon boundary.** -/
theorem isNaturalFiller_pentagonFillerOp : IsNaturalFiller pentagonGlued pentagonFillerOp := by
  intro K x
  rw [pentagonGlued_eval]
  exact K.tetrahedron_boundary _ _ _ _
    (ExtensionalKan.KanComplex.Path3.toTetrahedron _ (pentagonRawFiller (K.spineEquiv x)))

/-- `pentagonCellOf` at this natural filler is the filler of `Shapes.lean`. -/
lemma pentagonCellOf_fillerOp (K : ChosenKan.{0}) (D : PentagonData K) :
    (pentagonCellOf isNaturalFiller_pentagonFillerOp K D).simplex =
      (pentagonRawFiller D).simplex := by
  rw [pentagonCellOf_simplex]
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end ChosenKan

end NaturalCoherence
