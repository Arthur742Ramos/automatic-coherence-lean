import NaturalCoherence.NativeDecorated
import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Comma.CardinalArrow
import AutomaticCoherence.OrdinaryNativeIso

/-!
# The small object argument for countably decorated horns, at `ℵ₁`

The domains `Λ[n+1,i] ⨿ ∐ (_ : ℕ), Δ[n]` of the decorated horn inclusions are not finite, so the
`ℵ₀` small object argument that Mathlib uses for ordinary horns (`modelCategoryQuillen.J`) does
not apply. They are `ℵ₁`-presentable (`isCardinalPresentable_dom`), which is exactly the
hypothesis of Mathlib's small object argument at the regular cardinal `ℵ₁` (transfinite
iterations indexed by `(ℵ₁).ord.ToType`, i.e. of length `ω₁`).

* `decoratedHorns`: the set of all decorated horn inclusions `hornι n i ℕ`;
* `instIsCardinalForSmallObjectArgument`, `instHasSmallObjectArgument`: Mathlib's small object
  argument applies to it at `ℵ₁`;
* `decoratedHorns_rlp_llp_le_anodyne`: every relative decorated-cell complex (indeed everything
  in the left-lifting closure) is anodyne;
* `replacement`, `replacementι`, `anodyne_replacementι`, `replacementFill`: every simplicial set
  `X` has an anodyne map `X ⟶ R X` into a simplicial set with chosen decorated fillers, i.e. a
  chosen filler for every ordinary horn and every countable family of extras;
* `replacementMap`, `replacementι_naturality`: this is functorial in `X`;
* `nativeReplacement`, `nativeReplacementUnit`: the same, read as a native
  `ExtensionalKan.KanComplex` together with a native simplicial map from the native view of `X`.
  Its native chosen fillers may depend on the extra facets, and are exactly the transported
  decorated fillers (`fillEquiv`).

**Scope.** This is an algebraic *fibrant replacement*: the fillers of `R X` are chosen from
the right lifting property. It is **not** the free decorated chosen Kan complex, and no strict
universal property (unique filler-preserving extension) is claimed for it. Mathlib's iteration
attaches a cell for every decorated horn at every stage, not only for new ones.
-/

open CategoryTheory Limits Simplicial SSet MorphismProperty Opposite
open HigherLambdaModel.Lambda.ExtensionalKan

namespace NaturalCoherence

namespace Decorated

/-- All countably decorated horn inclusions `Λ[n+1,i] ⨿ ∐ℕ Δ[n] ⟶ Δ[n+1] ⨿ ∐ℕ Δ[n]`. -/
def decoratedHorns : MorphismProperty SSet.{0} :=
  ⨆ (n : ℕ), MorphismProperty.ofHoms (fun i : Fin (n + 2) => hornι n i ℕ)

lemma hornι_mem (n : ℕ) (i : Fin (n + 2)) : decoratedHorns (hornι n i ℕ) := by
  simp only [decoratedHorns, iSup_iff]
  exact ⟨n, ⟨i⟩⟩

instance (n : ℕ) : MorphismProperty.IsSmall.{0}
    (MorphismProperty.ofHoms (fun i : Fin (n + 2) => hornι n i ℕ)) :=
  isSmall_ofHoms ..

instance : MorphismProperty.IsSmall.{0} decoratedHorns :=
  isSmall_iSup ..

/-- Decorated horn inclusions are anodyne. -/
lemma decoratedHorns_le_anodyne : decoratedHorns ≤ anodyneExtensions := by
  intro X Y f hf
  simp only [decoratedHorns, iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact anodyne_hornι n i ℕ

/-- Hence so is everything with the left lifting property against the maps with the right
lifting property against `decoratedHorns`. -/
lemma decoratedHorns_rlp_llp_le_anodyne : decoratedHorns.rlp.llp ≤ anodyneExtensions := by
  apply antitone_llp
  rw [← le_llp_iff_le_rlp]
  exact decoratedHorns_le_anodyne

instance : Nonempty (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType :=
  Cardinal.nonempty_ord_toType (Cardinal.aleph_pos 1).ne'

noncomputable instance : OrderBot (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType :=
  WellFoundedLT.toOrderBot _

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- **`ℵ₁`-presentability.** The domain of a countably decorated horn is `ℵ₁`-presentable:
it is a countable coproduct of finite simplicial sets. -/
instance isCardinalPresentable_dom (n : ℕ) (i : Fin (n + 2)) :
    IsCardinalPresentable (dom n i ℕ) (Cardinal.aleph 1 : Cardinal.{0}) := by
  have hfin (Y : SSet.{0}) [Y.Finite] : IsCardinalPresentable Y (Cardinal.aleph 1) :=
    isCardinalPresentable_of_le (κ := Cardinal.aleph0) _ Cardinal.aleph0_lt_aleph_one.le
  have hE : IsCardinalPresentable (extras n ℕ) (Cardinal.aleph 1 : Cardinal.{0}) := by
    have : ∀ k : Discrete ℕ, IsCardinalPresentable
        ((Discrete.functor fun _ : ℕ => (Δ[n] : SSet.{0})).obj k) (Cardinal.aleph 1) :=
      fun _ => by dsimp; exact hfin _
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) _
      (by
        rw [hasCardinalLT_arrow_discrete_iff, hasCardinalLT_iff_cardinal_mk_lt]
        exact lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_aleph_one)
  have : ∀ k : Discrete WalkingPair, IsCardinalPresentable
      ((pair (Λ[n + 1, i] : SSet.{0}) (extras n ℕ)).obj k) (Cardinal.aleph 1) := by
    rintro ⟨⟨⟩⟩
    · dsimp; exact hfin _
    · exact hE
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) _
    (by
      rw [hasCardinalLT_arrow_discrete_iff]
      exact hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le)

instance instIsCardinalForSmallObjectArgument :
    IsCardinalForSmallObjectArgument decoratedHorns (Cardinal.aleph 1 : Cardinal.{0}) where
  preservesColimit {A B X Y} i hi f hf := by
    simp only [decoratedHorns, iSup_iff] at hi
    obtain ⟨n, ⟨i⟩⟩ := hi
    have := preservesColimitsOfShape_of_isCardinalPresentable (dom n i ℕ)
      (Cardinal.aleph 1 : Cardinal.{0}) (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType
    infer_instance

instance instHasSmallObjectArgument : HasSmallObjectArgument.{0} decoratedHorns :=
  ⟨Cardinal.aleph 1, inferInstance, inferInstance, inferInstance⟩

/-! ### Decorated algebraic fibrant replacement -/

/-- Decorated chosen fillers from the right lifting property against all decorated horns. -/
noncomputable def DecoratedFill.ofRlp {X : SSet.{0}}
    (h : decoratedHorns.rlp (terminal.from X)) : NativeDecorated.DecoratedFill X where
  fill {n i} φ e :=
    let g := (domEquiv n i ℕ X).symm (φ, e)
    have sq : CommSq g (hornι n i ℕ) (terminal.from X) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have := h _ (hornι_mem n i)
    coprod.inl ≫ sq.lift
  fill_spec {n i} φ e := by
    have sq : CommSq ((domEquiv n i ℕ X).symm (φ, e)) (hornι n i ℕ) (terminal.from X)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    have := h _ (hornι_mem n i)
    change (SSet.horn.{0} (n + 1) i).ι ≫ coprod.inl ≫ sq.lift = φ
    rw [← inl_hornι_assoc, sq.fac_left, domEquiv_symm_inl]

/-- The decorated replacement of `X`: Mathlib's small object argument at `ℵ₁` applied to
`X ⟶ ⊤_`. -/
noncomputable def replacement (X : SSet.{0}) : SSet.{0} :=
  SmallObject.obj decoratedHorns (Cardinal.aleph 1) (terminal.from X)

/-- The unit `X ⟶ R X`. -/
noncomputable def replacementι (X : SSet.{0}) : X ⟶ replacement X :=
  SmallObject.ιObj decoratedHorns (Cardinal.aleph 1) (terminal.from X)

/-- **The unit is anodyne** (and a relative decorated-cell complex of length `ω₁`). -/
theorem anodyne_replacementι (X : SSet.{0}) : anodyneExtensions (replacementι X) :=
  decoratedHorns_rlp_llp_le_anodyne _ (SmallObject.llp_rlp_ιObj _ _ _)

/-- The unit is a transfinite composition, of shape `ω₁`, of pushouts of coproducts of
decorated horn inclusions. -/
theorem transfiniteCompositions_replacementι (X : SSet.{0}) :
    (coproducts.{0} decoratedHorns).pushouts.transfiniteCompositionsOfShape
      (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType (replacementι X) :=
  SmallObject.transfiniteCompositionsOfShape_ιObj _ _ _

lemma replacement_rlp (X : SSet.{0}) : decoratedHorns.rlp (terminal.from (replacement X)) := by
  have h := SmallObject.rlp_πObj decoratedHorns (Cardinal.aleph 1) (terminal.from X)
  have e : terminal.from (replacement X) =
      SmallObject.πObj decoratedHorns (Cardinal.aleph 1) (terminal.from X) ≫ 𝟙 _ :=
    terminal.hom_ext _ _
  rw [e, Category.comp_id]
  exact h

/-- **Chosen decorated fillers on the replacement.** -/
noncomputable def replacementFill (X : SSet.{0}) :
    NativeDecorated.DecoratedFill (replacement X) :=
  DecoratedFill.ofRlp (replacement_rlp X)

open SSet.modelCategoryQuillen in
/-- The replacement is a Kan complex (use the decorated fillers with constant extras). -/
theorem kanComplex_replacement (Z : SSet.{0}) : SSet.KanComplex (replacement Z) := by
  change HomotopicalAlgebra.Fibration (Limits.terminal.from (replacement Z))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B h hh
  unfold SSet.modelCategoryQuillen.J at hh
  simp only [MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨k⟩⟩ := hh
  constructor
  intro f g sq
  exact ⟨⟨(replacementFill Z).fill f
    (fun _ => f.app _ (SSet.horn.face k (k.succAbove 0) (Fin.succAbove_ne _ _))),
    (replacementFill Z).fill_spec _ _, Limits.terminal.hom_ext _ _⟩⟩

/-- Functoriality of the replacement. -/
noncomputable def replacementMap {X X' : SSet.{0}} (f : X ⟶ X') : replacement X ⟶ replacement X' :=
  SmallObject.objMap decoratedHorns (Cardinal.aleph 1)
    (Arrow.homMk (f := Arrow.mk (terminal.from X)) (g := Arrow.mk (terminal.from X')) f
      (𝟙 _) (terminal.hom_ext _ _))

@[reassoc]
lemma replacementι_naturality {X X' : SSet.{0}} (f : X ⟶ X') :
    replacementι X ≫ replacementMap f = f ≫ replacementι X' :=
  SmallObject.ιObj_naturality decoratedHorns (Cardinal.aleph 1)
    (Arrow.homMk (f := Arrow.mk (terminal.from X)) (g := Arrow.mk (terminal.from X')) f
      (𝟙 _) (terminal.hom_ext _ _))

/-! ### The native reading -/

/-- Transport decorated fillers along an isomorphism. -/
noncomputable def _root_.NaturalCoherence.NativeDecorated.DecoratedFill.transport {X Y : SSet.{0}}
    (D : NativeDecorated.DecoratedFill X) (e : X ≅ Y) : NativeDecorated.DecoratedFill Y where
  fill h x := D.fill (h ≫ e.inv) (fun j => e.inv.app _ (x j)) ≫ e.hom
  fill_spec h x := by
    rw [← Category.assoc, D.fill_spec, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The replacement as a native Kan complex: the native view of `R X` with the native fillers
corresponding (by the strict data bridge) to the decorated fillers of `R X`. -/
noncomputable def nativeReplacement (X : SSet.{0}) : KanComplex :=
  ((NativeDecorated.fillEquiv (ordinaryNative (replacement X))).symm
    ((replacementFill X).transport (ordinaryNativeIso (replacement X)).symm)).kan

/-- The native unit from the native view of `X`. -/
noncomputable def nativeReplacementUnit (X : SSet.{0}) :
    NativeSimplicialMap (ordinaryNative X) (nativeReplacement X).toSimplicialSet :=
  ordinaryNativeMap (replacementι X)

end Decorated

end NaturalCoherence
