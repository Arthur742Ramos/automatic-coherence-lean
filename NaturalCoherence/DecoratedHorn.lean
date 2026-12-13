import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Decorated horn inclusions

A *decorated horn* of dimension `n + 1` with missing index `i`, decorated by an index type `E`,
is a map out of

  `dom n i E = Λ[n + 1, i] ⨿ ∐ (_ : E), Δ[n]`,

i.e. an ordinary horn together with an `E`-indexed family of extra `n`-simplices. The
*decorated horn inclusion* is the ordinary horn inclusion coproduct the identity on the extras:

  `hornι n i E = Λ[n + 1, i].ι ⨿ 𝟙 : dom n i E ⟶ cod n i E = Δ[n + 1] ⨿ ∐ (_ : E), Δ[n]`.

For `E = ℕ` this is the shape of a native horn of the repository's `ExtensionalKan.Horn`
interface, whose facet field is total on `ℕ` (see `NaturalCoherence.NativeDecorated`).

Main results (all for an arbitrary index type `E`, in particular for countable `E`):

* `isPushout_hornι`: `hornι` is the cobase change of the ordinary horn inclusion along
  `coprod.inl`;
* `mono_hornι`, `anodyne_hornι`, `anodyne_of_isPushout_hornι`: it is a monomorphism and an
  anodyne extension, and so is every cobase change of it;
* `domEquiv`: maps `dom n i E ⟶ X` are pairs of an ordinary horn and an `E`-family of
  `n`-simplices;
* `extensionEquiv`: **exact extension**. Extensions of a decorated horn along `hornι` are in
  bijection with fillers of its ordinary horn part. The extras are carried along unchanged.

## Smallness

The domain `dom n i E` is not finite when `E` is infinite, so the finitary argument used for the
ordinary free chosen Kan complex (`NaturalCoherence.Free.exists_factor`, sequential colimits
indexed by `ℕ`) does not apply to it. The correct stage is a regular cardinal `κ > ℵ₀`:

* `exists_factor_dom`: if `J` is `κ`-filtered for a regular `κ` with `ℵ₀ < κ` and `E` has
  cardinality `< κ`, every decorated horn into a colimit indexed by `J` factors through a
  single stage. No finiteness of the extras is used: each of the `E` components is factored
  separately and the stages are bounded using `κ`-filteredness.
* `exists_factor_dom_aleph_one`: the special case of countable `E` and the well-ordered
  index `(ℵ₁).ord.ToType`, i.e. transfinite chains of length `ω₁`.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

namespace Decorated

/-- The extras of a decorated `(n+1)`-horn: one `n`-simplex for every index `e : E`. -/
noncomputable abbrev extras (n : ℕ) (E : Type u) : SSet.{u} :=
  ∐ fun _ : E => (Δ[n] : SSet.{u})

/-- The domain of a decorated horn: the ordinary horn plus the extras. -/
noncomputable abbrev dom (n : ℕ) (i : Fin (n + 2)) (E : Type u) : SSet.{u} :=
  (Λ[n + 1, i] : SSet.{u}) ⨿ extras n E

/-- The codomain of the decorated horn inclusion: the simplex plus the extras. -/
noncomputable abbrev cod (n : ℕ) (E : Type u) : SSet.{u} :=
  (Δ[n + 1] : SSet.{u}) ⨿ extras n E

/-- The decorated horn inclusion `Λ[n+1,i] ⨿ E·Δ[n] ⟶ Δ[n+1] ⨿ E·Δ[n]`. -/
noncomputable def hornι (n : ℕ) (i : Fin (n + 2)) (E : Type u) : dom n i E ⟶ cod n E :=
  coprod.map (SSet.horn.{u} (n + 1) i).ι (𝟙 _)

@[reassoc (attr := simp)]
lemma inl_hornι (n : ℕ) (i : Fin (n + 2)) (E : Type u) :
    coprod.inl ≫ hornι n i E = (SSet.horn.{u} (n + 1) i).ι ≫ coprod.inl := by
  simp [hornι]

@[reassoc (attr := simp)]
lemma inr_hornι (n : ℕ) (i : Fin (n + 2)) (E : Type u) :
    coprod.inr ≫ hornι n i E = coprod.inr := by
  simp [hornι]

/-- The decorated horn inclusion is the cobase change of the ordinary horn inclusion along the
first coproduct inclusion. -/
lemma isPushout_hornι (n : ℕ) (i : Fin (n + 2)) (E : Type u) :
    IsPushout (coprod.inl : (Λ[n + 1, i] : SSet.{u}) ⟶ dom n i E) (SSet.horn.{u} (n + 1) i).ι
      (hornι n i E) coprod.inl := by
  refine ⟨⟨(inl_hornι n i E)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => coprod.desc s.inr (coprod.inr ≫ s.inl)) ?_ ?_ ?_⟩⟩
  · intro s
    apply coprod.hom_ext
    · simp only [inl_hornι_assoc, coprod.inl_desc]
      exact s.condition.symm
    · simp
  · intro s; simp
  · intro s m h₁ h₂
    apply coprod.hom_ext
    · simpa using h₂
    · simp only [coprod.inr_desc]
      rw [← h₁, ← Category.assoc]
      simp

instance mono_hornι (n : ℕ) (i : Fin (n + 2)) (E : Type u) : Mono (hornι n i E) :=
  MorphismProperty.of_isPushout (P := MorphismProperty.monomorphisms SSet.{u})
    (isPushout_hornι n i E) (MorphismProperty.monomorphisms.infer_property _)

/-- **The decorated horn inclusion is anodyne.** -/
theorem anodyne_hornι (n : ℕ) (i : Fin (n + 2)) (E : Type u) :
    anodyneExtensions (hornι n i E) :=
  MorphismProperty.of_isPushout (P := anodyneExtensions) (isPushout_hornι n i E)
    (anodyneExtensions.horn_ι i)

/-- **Every cobase change of a decorated horn inclusion is anodyne.** This is the cell
attachment used in any free construction with decorated chosen fillers. -/
theorem anodyne_of_isPushout_hornι {n : ℕ} {i : Fin (n + 2)} {E : Type u} {X Y : SSet.{u}}
    {g : dom n i E ⟶ X} {f : X ⟶ Y} {c : cod n E ⟶ Y}
    (h : IsPushout g (hornι n i E) f c) : anodyneExtensions f :=
  MorphismProperty.of_isPushout (P := anodyneExtensions) h (anodyne_hornι n i E)

/-- Maps out of the domain of a decorated horn are an ordinary horn together with an
`E`-indexed family of extra `n`-simplices. -/
noncomputable def domEquiv (n : ℕ) (i : Fin (n + 2)) (E : Type u) (X : SSet.{u}) :
    (dom n i E ⟶ X) ≃ ((Λ[n + 1, i] : SSet.{u}) ⟶ X) × (E → X _⦋n⦌) where
  toFun g := (coprod.inl ≫ g,
    fun e => yonedaEquiv (Sigma.ι (fun _ : E => (Δ[n] : SSet.{u})) e ≫ coprod.inr ≫ g))
  invFun p := coprod.desc p.1 (Sigma.desc fun e => yonedaEquiv.symm (p.2 e))
  left_inv g := by
    apply coprod.hom_ext
    · simp
    · apply Sigma.hom_ext
      intro e
      simp
  right_inv p := by
    ext e
    · simp
    · simp

@[simp]
lemma domEquiv_symm_inl {n : ℕ} {i : Fin (n + 2)} {E : Type u} {X : SSet.{u}}
    (p : ((Λ[n + 1, i] : SSet.{u}) ⟶ X) × (E → X _⦋n⦌)) :
    coprod.inl ≫ (domEquiv n i E X).symm p = p.1 :=
  coprod.inl_desc _ _

/-- **Exact extension.** Extensions of a decorated horn `g` along the decorated horn inclusion
are exactly fillers of its ordinary horn part; the extras are carried along unchanged. -/
noncomputable def extensionEquiv {n : ℕ} {i : Fin (n + 2)} {E : Type u} {X : SSet.{u}}
    (g : dom n i E ⟶ X) :
    { f : cod n E ⟶ X // hornι n i E ≫ f = g } ≃
      { σ : (Δ[n + 1] : SSet.{u}) ⟶ X // (SSet.horn.{u} (n + 1) i).ι ≫ σ = coprod.inl ≫ g } where
  toFun f := ⟨coprod.inl ≫ f.1, by rw [← inl_hornι_assoc, f.2]⟩
  invFun σ := ⟨coprod.desc σ.1 (coprod.inr ≫ g), by
    apply coprod.hom_ext
    · simp [σ.2]
    · simp⟩
  left_inv f := by
    apply Subtype.ext
    apply coprod.hom_ext
    · simp
    · obtain ⟨f, hf⟩ := f
      subst hf
      simp
  right_inv σ := by
    apply Subtype.ext
    simp

/-- The extension determined by a filler leaves the extras unchanged. -/
lemma extensionEquiv_symm_inr {n : ℕ} {i : Fin (n + 2)} {E : Type u} {X : SSet.{u}}
    (g : dom n i E ⟶ X)
    (σ : { σ : (Δ[n + 1] : SSet.{u}) ⟶ X // (SSet.horn.{u} (n + 1) i).ι ≫ σ = coprod.inl ≫ g }) :
    coprod.inr ≫ ((extensionEquiv g).symm σ).1 = coprod.inr ≫ g :=
  coprod.inr_desc _ _

/-! ### Smallness of decorated horns -/

section Smallness

variable {J : Type u} [Category.{u} J]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- **Smallness stage.** Let `κ` be a regular cardinal with `ℵ₀ < κ`, `J` a `κ`-filtered
category and `E` an index type of cardinality `< κ` (for `κ = ℵ₁`: `E` countable). Then every
decorated horn `dom n i E ⟶ c.pt` into a colimit indexed by `J` factors through some stage.
The extras need not be finitely supported. -/
theorem exists_factor_dom (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    [IsCardinalFiltered J κ] [EssentiallySmall.{u} J]
    {D : J ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    {n : ℕ} {i : Fin (n + 2)} {E : Type u} (hE : HasCardinalLT (Option E) κ)
    (g : dom n i E ⟶ c.pt) :
    ∃ (j : J) (g' : dom n i E ⟶ D.obj j), g' ≫ c.ι.app j = g := by
  -- finite simplicial sets are `κ`-presentable
  have hpres (Y : SSet.{u}) [Y.Finite] : IsCardinalPresentable Y κ :=
    isCardinalPresentable_of_le (κ := Cardinal.aleph0) _ hκ.le
  -- the components of the decorated horn: the horn (`none`) and the extras (`some e`)
  let Y : Option E → SSet.{u} := fun o => o.elim (Λ[n + 1, i] : SSet.{u}) (fun _ => Δ[n])
  have hYfin (o : Option E) : (Y o).Finite := by
    cases o <;> (dsimp [Y]; infer_instance)
  let comp : ∀ o : Option E, Y o ⟶ c.pt := fun o =>
    match o with
    | none => coprod.inl ≫ g
    | some e => Sigma.ι (fun _ : E => (Δ[n] : SSet.{u})) e ≫ coprod.inr ≫ g
  have hfac (o : Option E) : ∃ (j : J) (h : Y o ⟶ D.obj j), h ≫ c.ι.app j = comp o := by
    have := hYfin o
    have := hpres (Y o)
    exact IsCardinalPresentable.exists_hom_of_isColimit κ hc (comp o)
  choose st h hh using hfac
  let j := IsCardinalFiltered.max st hE
  let h' : ∀ o, Y o ⟶ D.obj j := fun o => h o ≫ D.map (IsCardinalFiltered.toMax st hE o)
  have hh' (o : Option E) : h' o ≫ c.ι.app j = comp o := by
    simp only [h', Category.assoc, c.w, hh]
  refine ⟨j, coprod.desc (h' none) (Sigma.desc fun e => h' (some e)), ?_⟩
  apply coprod.hom_ext
  · exact (coprod.inl_desc_assoc _ _ _).trans (hh' none)
  · apply Sigma.hom_ext
    intro e
    exact ((congrArg (_ ≫ ·) (coprod.inr_desc_assoc _ _ _)).trans
      (Sigma.ι_comp_desc_assoc _ _ _)).trans (hh' (some e))

instance fact_isRegular_aleph_one : Fact (Cardinal.aleph 1 : Cardinal.{u}).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

/-- **The `ω₁` stage.** For countably many extras and a diagram indexed by the well-order
`(ℵ₁).ord.ToType` (transfinite chains of length `ω₁`), every decorated horn into the colimit
factors through a single stage. -/
theorem exists_factor_dom_aleph_one
    {D : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) {n : ℕ} {i : Fin (n + 2)} {E : Type u} [Countable E]
    (g : dom n i E ⟶ c.pt) :
    ∃ (j : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) (g' : dom n i E ⟶ D.obj j),
      g' ≫ c.ι.app j = g := by
  refine exists_factor_dom (Cardinal.aleph 1) (Cardinal.aleph0_lt_aleph_one) hc ?_ g
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact lt_of_le_of_lt (Cardinal.mk_le_aleph0) Cardinal.aleph0_lt_aleph_one

end Smallness

end Decorated

end NaturalCoherence
