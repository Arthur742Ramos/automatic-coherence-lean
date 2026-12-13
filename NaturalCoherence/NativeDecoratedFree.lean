import NaturalCoherence.DecoratedFree
import NaturalCoherence.FixedDim
import NaturalCoherence.Obstruction

/-!
# The native universal property of the free decorated chosen Kan complex

`DecoratedFree.lean` proves the strict universal property of `obj A` for *ordinary* simplicial
sets with decorated chosen fillers (`DecoratedFree.homEquiv`). This file transfers it to the
repository's native interface `HigherLambdaModel.Lambda.ExtensionalKan` (native simplicial sets,
native horns with unconstrained extra facets, `KanComplex` with chosen native fillers).

## 1. Native maps are ordinary maps (no assumed equivalence)

For arbitrary native simplicial sets `S T`:

* `ofOrdinary : (S.ordinary ⟶ T.ordinary) → NativeSimplicialMap S T`, built from the degreewise
  equivalences `ordinaryDegree` and the face/degeneracy comparison lemmas;
* the round trips `ordinary_ofOrdinary : (ofOrdinary f).ordinary = f` and
  `ofOrdinary_ordinary : ofOrdinary p.ordinary = p`, hence `mapEquiv`;
* compatibility with identities and composition (`ofOrdinary_id`, `ofOrdinary_comp`);
* **reflection of filler preservation**: `nativeStrict_ofOrdinary_iff` (a native map built from
  an ordinary map preserves the native chosen fillers iff the ordinary map preserves the
  corresponding decorated fillers) and `strictMapEquiv` (strict native maps are exactly strict
  decorated maps);
* for the native view of an ordinary simplicial set: `fromOrdinaryNative X T :
  NativeSimplicialMap (ordinaryNative X) T ≃ (X ⟶ T.ordinary)` and `ordinaryNativeMapEquiv :
  (X ⟶ Y) ≃ NativeSimplicialMap (ordinaryNative X) (ordinaryNative Y)` (its forward map is the
  existing `ordinaryNativeMap`), with their naturality.

## 2. Native strict free extension

For `A : SSet.{0}` and **every** native Kan complex `T` (`nativeFree A` and `nativeFreeUnit A`
are from `DecoratedFree.lean`):

* `nativeLift A T x` for `x : NativeSimplicialMap (ordinaryNative A) T`;
* `nativeLift_strict` (it preserves the native chosen fillers, including their dependence on the
  extra facets), `nativeLift_unit` (unit law), `nativeLift_unique` (uniqueness among strict
  native maps), `nativeHomEquiv` (the native strict universal property),
  `nativeLift_comp_strict` (naturality in strict native maps) and `nativeLift_self`.

## 3. Native uniform natural filling

* `NativeNatOp A S`: operations assigning to every native Kan complex `T` and native input
  `x : ordinaryNative A ⟶ T` a native map `ordinaryNative S ⟶ T`, commuting with all strict
  native maps. `NativeNatOp.equiv : NativeNatOp A S ≃ (S ⟶ obj A)` (Yoneda at the universal
  native input).
* `IsNativeNaturalFiller b ω` for a uniform boundary `b : ∂Δ[n] ⟶ obj A`;
  `nativeNaturalFillerEquiv`: natural fillers are **exactly** the extensions of `b` along
  `∂Δ[n] ⟶ Δ[n]` in `obj A` (so the universal instance is the only obstruction, and natural
  fillers are unique iff the extension is);
  `exists_nativeNaturalFiller_iff_forall_eval`: equivalently, every evaluated boundary extends.
* `isContractibleKan_obj`, **`nativeUniformNaturalFilling`**: if `A` is weakly contractible,
  every uniform boundary of every dimension has a native natural filler;
  `forall_exists_nativeNaturalFiller_iff`: this characterizes weak contractibility.

## 4. The pointed comparison class, generated vertices, naturality

`obj A` has *generated* vertices: filling a decorated `Λ[1, i]`-horn attaches an edge with a new
endpoint. They are accounted for as follows.

* `mapπ₀_unit_bijective`: the unit `A ⟶ obj A` is a bijection on connected components (tested
  on discrete simplicial sets, into which every map is strict: `decoratedStrict_toDisc`);
  `exists_unit_vertex_component`: every vertex of `obj A`, generated or not, lies in the component
  of the unit image of an input vertex.
* `nativeNaturalFiller_iff_pointed`: for **any** choice of a vertex `y` and a pointed sphere
  `f : (obj A).PtSimplex n y` freely homotopic to `b` (this is the compatibility assumption), a
  native natural filler exists iff the class of `f` in `HomotopyClasses (obj A) n y` is the base
  point. So triviality does not depend on the choices. (The class itself is only determined up to
  the change-of-base-point action; that is not claimed to be unique.)
* **`nativePointedComparison`**: such a choice exists with base point the unit image of an
  input vertex `a : A _⦋0⦌`.
* `HomotopyClasses.mapOf` (pushforward of classes along a map, with an explicit base-point
  equation), `mapOf_one`, `mapOf_comp`, `mapOf_congr`; `evalMap A T x : obj A ⟶ T.ordinary`
  (the ordinary map of `nativeLift`) and `evalClass`; **`evalClass_natural`**: for a strict
  native map `g : T ⟶ T'`, pushing the evaluated class at `x` along `g` gives the evaluated class
  at `g ∘ x`; `evalClass_eq_one`: a trivial universal class evaluates to the trivial class
  everywhere.

All results are for `A : SSet.{0}` with extras indexed by `ℕ`, as in sections 27 and 32. No new
axioms; the constructions use `Classical.choice` through `DecoratedFree.lean`.
-/

open CategoryTheory Limits Simplicial SSet Opposite
open HigherLambdaModel.Lambda.ExtensionalKan

noncomputable section

namespace NaturalCoherence

namespace NativeFree

open NativeDecorated

/-! ### 1. Native simplicial maps are ordinary maps -/

section Maps

variable {S T R : SimplicialSet}

theorem nativeMap_ext {p q : NativeSimplicialMap S T} (h : ∀ n x, p.simplex n x = q.simplex n x) :
    p = q := by
  obtain ⟨p, _, _⟩ := p
  obtain ⟨q, _, _⟩ := q
  have : p = q := funext fun n => funext fun x => h n x
  subst this
  rfl

/-- The native simplicial map of an ordinary map between the exact ordinary simplicial sets. -/
def ofOrdinary (f : S.ordinary ⟶ T.ordinary) : NativeSimplicialMap S T where
  simplex n x := T.ordinaryDegree n (f.app _ ((S.ordinaryDegree n).symm x))
  face_comm n i hi x := by
    let j : Fin (n + 2) := ⟨i, by omega⟩
    have hx : S.face n i x = S.ordinaryDegree n
        (S.ordinary.map (SimplexCategory.δ j).op ((S.ordinaryDegree (n + 1)).symm x)) := by
      rw [S.ordinary_face, Equiv.apply_symm_apply]
    rw [hx, Equiv.symm_apply_apply, FunctorToTypes.naturality, T.ordinary_face]
  degen_comm n i hi x := by
    let j : Fin (n + 1) := ⟨i, by omega⟩
    have hx : S.degen n i x = S.ordinaryDegree (n + 1)
        (S.ordinary.map (SimplexCategory.σ j).op ((S.ordinaryDegree n).symm x)) := by
      rw [S.ordinary_degen, Equiv.apply_symm_apply]
    rw [hx, Equiv.symm_apply_apply, FunctorToTypes.naturality, T.ordinary_degen]

lemma ofOrdinary_simplex (f : S.ordinary ⟶ T.ordinary) (n : ℕ) (x : S.Simplex n) :
    (ofOrdinary f).simplex n x = T.ordinaryDegree n (f.app _ ((S.ordinaryDegree n).symm x)) :=
  rfl

/-- **Round trip, ordinary side.** -/
theorem ordinary_ofOrdinary (f : S.ordinary ⟶ T.ordinary) : (ofOrdinary f).ordinary = f := by
  apply NatTrans.ext; funext a; ext x
  change (T.ordinaryDegree a.unop.len).symm (T.ordinaryDegree a.unop.len
    (f.app _ ((S.ordinaryDegree a.unop.len).symm (S.ordinaryDegree a.unop.len x)))) = f.app a x
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **Round trip, native side.** -/
theorem ofOrdinary_ordinary (p : NativeSimplicialMap S T) : ofOrdinary p.ordinary = p :=
  nativeMap_ext fun n x => by
    rw [ofOrdinary_simplex, NativeSimplicialMap.ordinary_degree, Equiv.apply_symm_apply]

/-- **Native simplicial maps are exactly the ordinary maps of the exact ordinary simplicial
sets.** -/
def mapEquiv (S T : SimplicialSet) : NativeSimplicialMap S T ≃ (S.ordinary ⟶ T.ordinary) where
  toFun p := p.ordinary
  invFun := ofOrdinary
  left_inv := ofOrdinary_ordinary
  right_inv := ordinary_ofOrdinary

lemma mapEquiv_apply (p : NativeSimplicialMap S T) : mapEquiv S T p = p.ordinary := rfl

lemma ordinary_injective {p q : NativeSimplicialMap S T} (h : p.ordinary = q.ordinary) : p = q :=
  (mapEquiv S T).injective h

theorem ofOrdinary_id : ofOrdinary (𝟙 S.ordinary) = NativeSimplicialMap.id S :=
  ordinary_injective (by rw [ordinary_ofOrdinary, NativeSimplicialMap.ordinary_id])

theorem ofOrdinary_comp (f : S.ordinary ⟶ T.ordinary) (g : T.ordinary ⟶ R.ordinary) :
    ofOrdinary (f ≫ g) = (ofOrdinary g).comp (ofOrdinary f) :=
  ordinary_injective (by
    rw [NativeSimplicialMap.ordinary_comp, ordinary_ofOrdinary, ordinary_ofOrdinary,
      ordinary_ofOrdinary])

/-- **Reflection of filler preservation.** The native map of an ordinary map preserves the native
chosen fillers iff the ordinary map preserves the corresponding decorated chosen fillers. -/
theorem nativeStrict_ofOrdinary_iff (f : S.ordinary ⟶ T.ordinary) (F : NativeFill S)
    (G : NativeFill T) :
    NativeStrict (ofOrdinary f) F G ↔ DecoratedStrict f (fillEquiv S F) (fillEquiv T G) := by
  rw [strict_iff, ordinary_ofOrdinary]

/-- **Strict native maps are strict decorated maps.** -/
def strictMapEquiv (F : NativeFill S) (G : NativeFill T) :
    { p : NativeSimplicialMap S T // NativeStrict p F G } ≃
      { f : S.ordinary ⟶ T.ordinary // DecoratedStrict f (fillEquiv S F) (fillEquiv T G) } :=
  (mapEquiv S T).subtypeEquiv fun p => strict_iff p F G

theorem nativeStrict_id (F : NativeFill S) : NativeStrict (NativeSimplicialMap.id S) F F :=
  fun _ => rfl

theorem nativeStrict_comp {p : NativeSimplicialMap S T} {q : NativeSimplicialMap T R}
    {F : NativeFill S} {G : NativeFill T} {H : NativeFill R} (hp : NativeStrict p F G)
    (hq : NativeStrict q G H) : NativeStrict (q.comp p) F H := by
  intro n m Λ
  change q.simplex (n + 1) (p.simplex (n + 1) (F.fill Λ)) = _
  rw [hp, hq]
  rfl

end Maps

/-! ### Decorated strictness: composition and transport -/

section Decorated

variable {X Y Z : SSet.{0}}

theorem decoratedStrict_id (D : DecoratedFill X) : DecoratedStrict (𝟙 X) D D := by
  intro n i h e
  rw [Category.comp_id, Category.comp_id]
  rfl

theorem decoratedStrict_comp {f : X ⟶ Y} {g : Y ⟶ Z} {D : DecoratedFill X} {D' : DecoratedFill Y}
    {D'' : DecoratedFill Z} (hf : DecoratedStrict f D D') (hg : DecoratedStrict g D' D'') :
    DecoratedStrict (f ≫ g) D D'' := by
  intro n i h e
  rw [← Category.assoc, hf, hg, Category.assoc]
  rfl

lemma iso_inv_app_hom_app (e : X ≅ Y) {k : SimplexCategoryᵒᵖ} (x : X.obj k) :
    e.inv.app k (e.hom.app k x) = x := by
  rw [← types_comp_apply (e.hom.app k) (e.inv.app k), ← NatTrans.comp_app, e.hom_inv_id]
  rfl

theorem decoratedStrict_transport_hom (D : DecoratedFill X) (e : X ≅ Y) :
    DecoratedStrict e.hom D (D.transport e) := by
  intro n i h x
  change _ = D.fill ((h ≫ e.hom) ≫ e.inv) (fun j => e.inv.app _ (e.hom.app _ (x j))) ≫ e.hom
  simp only [Category.assoc, e.hom_inv_id, Category.comp_id, iso_inv_app_hom_app]

theorem decoratedStrict_transport_inv (D : DecoratedFill X) (e : X ≅ Y) :
    DecoratedStrict e.inv (D.transport e) D := by
  intro n i h x
  change (D.fill (h ≫ e.inv) (fun j => e.inv.app _ (x j)) ≫ e.hom) ≫ e.inv = _
  rw [Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Strictness out of transported fillers. -/
theorem decoratedStrict_transport_iff {K : SSet.{0}} (f : Y ⟶ K) (D : DecoratedFill X) (e : X ≅ Y)
    (D' : DecoratedFill K) :
    DecoratedStrict f (D.transport e) D' ↔ DecoratedStrict (e.hom ≫ f) D D' := by
  constructor
  · exact fun hf => decoratedStrict_comp (decoratedStrict_transport_hom D e) hf
  · intro hf
    have : DecoratedStrict (e.inv ≫ e.hom ≫ f) (D.transport e) D' :=
      decoratedStrict_comp (decoratedStrict_transport_inv D e) hf
    rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at this

end Decorated

/-! ### Native views of ordinary simplicial sets -/

section OrdinaryNative

variable {X Y Z : SSet.{0}} {T R : SimplicialSet}

/-- **Native maps out of the native view of `X` are ordinary maps out of `X`.** -/
def fromOrdinaryNative (X : SSet.{0}) (T : SimplicialSet) :
    NativeSimplicialMap (ordinaryNative X) T ≃ (X ⟶ T.ordinary) where
  toFun p := (ordinaryNativeIso X).inv ≫ p.ordinary
  invFun g := ofOrdinary ((ordinaryNativeIso X).hom ≫ g)
  left_inv p := by
    change ofOrdinary ((ordinaryNativeIso X).hom ≫ (ordinaryNativeIso X).inv ≫ p.ordinary) = p
    rw [Iso.hom_inv_id_assoc, ofOrdinary_ordinary]
  right_inv g := by
    change (ordinaryNativeIso X).inv ≫ (ofOrdinary ((ordinaryNativeIso X).hom ≫ g)).ordinary = g
    rw [ordinary_ofOrdinary, Iso.inv_hom_id_assoc]

lemma fromOrdinaryNative_apply (p : NativeSimplicialMap (ordinaryNative X) T) :
    fromOrdinaryNative X T p = (ordinaryNativeIso X).inv ≫ p.ordinary := rfl

lemma ordinaryNativeMap_ordinary (g : X ⟶ Y) :
    (ordinaryNativeMap g).ordinary =
      (ordinaryNativeIso X).hom ≫ g ≫ (ordinaryNativeIso Y).inv := by
  rw [← cancel_mono (ordinaryNativeIso Y).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ordinaryNativeIso_map]

theorem fromOrdinaryNative_comp_ordinaryNativeMap (g : X ⟶ Y)
    (p : NativeSimplicialMap (ordinaryNative Y) T) :
    fromOrdinaryNative X T (p.comp (ordinaryNativeMap g)) = g ≫ fromOrdinaryNative Y T p := by
  rw [fromOrdinaryNative_apply, fromOrdinaryNative_apply, NativeSimplicialMap.ordinary_comp,
    ordinaryNativeMap_ordinary]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem fromOrdinaryNative_comp (p : NativeSimplicialMap (ordinaryNative X) T)
    (q : NativeSimplicialMap T R) :
    fromOrdinaryNative X R (q.comp p) = fromOrdinaryNative X T p ≫ q.ordinary := by
  rw [fromOrdinaryNative_apply, fromOrdinaryNative_apply, NativeSimplicialMap.ordinary_comp,
    Category.assoc]

theorem fromOrdinaryNative_ordinaryNativeMap (g : X ⟶ Y) :
    fromOrdinaryNative X (ordinaryNative Y) (ordinaryNativeMap g) =
      g ≫ (ordinaryNativeIso Y).inv := by
  rw [fromOrdinaryNative_apply, ordinaryNativeMap_ordinary, Iso.inv_hom_id_assoc]

lemma ordinaryNativeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ordinaryNativeMap (f ≫ g) = (ordinaryNativeMap g).comp (ordinaryNativeMap f) :=
  nativeMap_ext fun _ _ => rfl

lemma ordinaryNativeMap_id : ordinaryNativeMap (𝟙 X) = NativeSimplicialMap.id _ :=
  nativeMap_ext fun _ _ => rfl

/-- **Ordinary maps are exactly the native maps between native views.** The forward map is the
repository's `ordinaryNativeMap`. -/
def ordinaryNativeMapEquiv (X Y : SSet.{0}) :
    (X ⟶ Y) ≃ NativeSimplicialMap (ordinaryNative X) (ordinaryNative Y) where
  toFun := ordinaryNativeMap
  invFun p := fromOrdinaryNative X _ p ≫ (ordinaryNativeIso Y).hom
  left_inv g := by
    change fromOrdinaryNative X _ (ordinaryNativeMap g) ≫ _ = g
    rw [fromOrdinaryNative_ordinaryNativeMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  right_inv p := by
    apply (fromOrdinaryNative X _).injective
    rw [fromOrdinaryNative_ordinaryNativeMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma ordinaryNativeMap_injective {f g : X ⟶ Y} (h : ordinaryNativeMap f = ordinaryNativeMap g) :
    f = g :=
  (ordinaryNativeMapEquiv X Y).injective h

end OrdinaryNative

/-! ### 2. The native strict free extension -/

section Free

open DecoratedFree

variable (A : SSet.{0})

/-- The decorated fillers of the ordinary simplicial set of a native Kan complex. -/
abbrev decFill (T : KanComplex) : DecoratedFill T.toSimplicialSet.ordinary :=
  fillEquiv T.toSimplicialSet T.nativeFill

/-- The native chosen fillers of the native free object (those of `nativeFree A`). -/
abbrev freeNativeFill : NativeFill (ordinaryNative (obj A)) :=
  (fillEquiv (ordinaryNative (obj A))).symm ((freeFill A).transport (ordinaryNativeIso (obj A)).symm)

lemma nativeFree_eq : nativeFree A = (freeNativeFill A).kan := rfl

/-- The native free object as a native Kan complex whose simplicial set is literally
`ordinaryNative (obj A)` (definitionally `nativeFree A`). -/
abbrev univKan : KanComplex where
  toSimplicialSet := ordinaryNative (obj A)
  fill := (freeNativeFill A).fill
  fill_spec := (freeNativeFill A).fill_spec

lemma univKan_eq_nativeFree : univKan A = nativeFree A := rfl

lemma nativeFree_nativeFill : (nativeFree A).nativeFill = (freeNativeFill A) := rfl

lemma nativeFreeUnit_eq : nativeFreeUnit A = ordinaryNativeMap (DecoratedFree.unit A) := rfl

lemma fillEquiv_nativeFree :
    fillEquiv _ (freeNativeFill A) =
      (freeFill A).transport (ordinaryNativeIso (obj A)).symm :=
  (fillEquiv _).apply_symm_apply _

variable {A}

/-- A native map out of the native free object preserves native chosen fillers iff its
ordinary map `obj A ⟶ T.ordinary` preserves the decorated chosen fillers. -/
theorem nativeStrict_iff (T : KanComplex)
    (p : NativeSimplicialMap (ordinaryNative (obj A)) T.toSimplicialSet) :
    NativeStrict p (freeNativeFill A) T.nativeFill ↔
      DecoratedStrict (fromOrdinaryNative (obj A) _ p) (freeFill A) (decFill T) := by
  rw [strict_iff, fillEquiv_nativeFree, decoratedStrict_transport_iff]
  rfl

variable (A)

/-- **The native strict extension** of a native input `x : ordinaryNative A ⟶ T`. -/
def nativeLift (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    NativeSimplicialMap (ordinaryNative (obj A)) T.toSimplicialSet :=
  (fromOrdinaryNative (obj A) T.toSimplicialSet).symm
    (DecoratedFree.lift A (decFill T) (fromOrdinaryNative A _ x))

variable {A}

lemma fromOrdinaryNative_nativeLift (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    fromOrdinaryNative (obj A) _ (nativeLift A T x) =
      DecoratedFree.lift A (decFill T) (fromOrdinaryNative A _ x) :=
  Equiv.apply_symm_apply _ _

/-- **The native extension preserves the native chosen fillers.** -/
theorem nativeLift_strict (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    NativeStrict (nativeLift A T x) (freeNativeFill A) T.nativeFill := by
  rw [nativeStrict_iff, fromOrdinaryNative_nativeLift]
  exact DecoratedFree.lift_strict A _ _

/-- **Unit law.** -/
theorem nativeLift_unit (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    (nativeLift A T x).comp (ordinaryNativeMap (DecoratedFree.unit A)) = x := by
  apply (fromOrdinaryNative A _).injective
  rw [fromOrdinaryNative_comp_ordinaryNativeMap, fromOrdinaryNative_nativeLift,
    DecoratedFree.unit_lift]

/-- **Uniqueness.** A strict native map out of the native free object is determined by its
composite with the native unit. -/
theorem nativeLift_unique (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet)
    (p : NativeSimplicialMap (ordinaryNative (obj A)) T.toSimplicialSet)
    (hp : NativeStrict p (freeNativeFill A) T.nativeFill)
    (hu : p.comp (ordinaryNativeMap (DecoratedFree.unit A)) = x) : p = nativeLift A T x := by
  apply (fromOrdinaryNative (obj A) _).injective
  rw [fromOrdinaryNative_nativeLift]
  refine DecoratedFree.lift_unique A _ _ _ ((nativeStrict_iff T p).1 hp) ?_
  rw [← hu, fromOrdinaryNative_comp_ordinaryNativeMap]

theorem nativeHom_ext {T : KanComplex}
    {p q : NativeSimplicialMap (ordinaryNative (obj A)) T.toSimplicialSet}
    (hp : NativeStrict p (freeNativeFill A) T.nativeFill)
    (hq : NativeStrict q (freeNativeFill A) T.nativeFill)
    (h : p.comp (ordinaryNativeMap (DecoratedFree.unit A)) = q.comp (ordinaryNativeMap (DecoratedFree.unit A))) : p = q :=
  (nativeLift_unique T _ p hp h).trans (nativeLift_unique T _ q hq rfl).symm

variable (A)

/-- **The native strict universal property of the free decorated chosen Kan complex**, for every
native Kan complex `T`. -/
def nativeHomEquiv (T : KanComplex) :
    { p : NativeSimplicialMap (ordinaryNative (obj A)) T.toSimplicialSet //
        NativeStrict p (freeNativeFill A) T.nativeFill } ≃
      NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet where
  toFun p := p.1.comp (ordinaryNativeMap (DecoratedFree.unit A))
  invFun x := ⟨nativeLift A T x, nativeLift_strict T x⟩
  left_inv p := Subtype.ext (nativeLift_unique T _ p.1 p.2 rfl).symm
  right_inv x := nativeLift_unit T x

/-- The same statement, literally for the native Kan complex `nativeFree A` of
`DecoratedFree.lean` and its native unit `nativeFreeUnit A`. -/
def nativeFreeHomEquiv (T : KanComplex) :
    { p : NativeSimplicialMap (nativeFree A).toSimplicialSet T.toSimplicialSet //
        NativeStrict p (nativeFree A).nativeFill T.nativeFill } ≃
      NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet :=
  nativeHomEquiv A T

lemma nativeFreeHomEquiv_apply (T : KanComplex)
    (p : { p : NativeSimplicialMap (nativeFree A).toSimplicialSet T.toSimplicialSet //
        NativeStrict p (nativeFree A).nativeFill T.nativeFill }) :
    nativeFreeHomEquiv A T p = p.1.comp (nativeFreeUnit A) := rfl

variable {A}

/-- **Naturality** of the native extension in strict native maps. -/
theorem nativeLift_comp_strict {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    nativeLift A T' (g.comp x) = g.comp (nativeLift A T x) :=
  (nativeLift_unique T' _ _ (nativeStrict_comp (nativeLift_strict T x) hg) (by
    change g.comp ((nativeLift A T x).comp (ordinaryNativeMap (DecoratedFree.unit A))) = _
    rw [nativeLift_unit])).symm

variable (A)

theorem nativeLift_self :
    nativeLift A (univKan A) (ordinaryNativeMap (DecoratedFree.unit A)) = NativeSimplicialMap.id _ :=
  (nativeLift_unique (univKan A) (ordinaryNativeMap (DecoratedFree.unit A))
    (NativeSimplicialMap.id _) (nativeStrict_id (freeNativeFill A)) rfl).symm

end Free

/-! ### 3. Native uniform natural filling -/

section NatOp

open DecoratedFree

/-- A **native natural operation** with input shape `A` and output shape `S`: for every native Kan
complex `T` and native input `x : ordinaryNative A ⟶ T`, a native map `ordinaryNative S ⟶ T`,
commuting with every strict native map. -/
structure NativeNatOp (A S : SSet.{0}) : Type 1 where
  /-- The value at a native Kan complex and a native input. -/
  op : ∀ (T : KanComplex), NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet →
    NativeSimplicialMap (ordinaryNative S) T.toSimplicialSet
  /-- Naturality for strict native maps. -/
  nat : ∀ (T T' : KanComplex) (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet),
    NativeStrict g T.nativeFill T'.nativeFill →
    ∀ x, op T' (g.comp x) = g.comp (op T x)

variable {A S : SSet.{0}}

@[ext]
lemma NativeNatOp.ext' {φ ψ : NativeNatOp A S} (h : ∀ T x, φ.op T x = ψ.op T x) : φ = ψ := by
  obtain ⟨φ, _⟩ := φ
  obtain ⟨ψ, _⟩ := ψ
  have : φ = ψ := funext fun T => funext fun x => h T x
  subst this
  rfl

variable (A S)

/-- **Native Yoneda.** Native natural operations are the maps `S ⟶ obj A`: evaluation at the
universal native input `(nativeFree A, ordinaryNativeMap (DecoratedFree.unit A))`. -/
def NativeNatOp.equiv : NativeNatOp A S ≃ (S ⟶ obj A) where
  toFun φ := (ordinaryNativeMapEquiv S (obj A)).symm (φ.op (univKan A) (ordinaryNativeMap (DecoratedFree.unit A)))
  invFun g := ⟨fun T x => (nativeLift A T x).comp (ordinaryNativeMap g), fun T T' h hh x => by
      rw [nativeLift_comp_strict h hh]
      rfl⟩
  left_inv φ := by
    ext T x
    change (nativeLift A T x).comp (ordinaryNativeMapEquiv S (obj A)
      ((ordinaryNativeMapEquiv S (obj A)).symm (φ.op (univKan A) (ordinaryNativeMap (DecoratedFree.unit A))))) = _
    rw [Equiv.apply_symm_apply]
    have h := φ.nat (univKan A) T (nativeLift A T x) (nativeLift_strict T x)
      (ordinaryNativeMap (DecoratedFree.unit A))
    rw [nativeLift_unit] at h
    exact h.symm
  right_inv g := by
    change (ordinaryNativeMapEquiv S (obj A)).symm
      ((nativeLift A (univKan A) (ordinaryNativeMap (DecoratedFree.unit A))).comp (ordinaryNativeMap g)) = g
    rw [nativeLift_self]
    exact (ordinaryNativeMapEquiv S (obj A)).symm_apply_apply g

variable {A S}

lemma NativeNatOp.op_eq (φ : NativeNatOp A S) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    φ.op T x = (nativeLift A T x).comp (ordinaryNativeMap (NativeNatOp.equiv A S φ)) := by
  conv_lhs => rw [← (NativeNatOp.equiv A S).symm_apply_apply φ]
  rfl

lemma NativeNatOp.universal_op (φ : NativeNatOp A S) :
    φ.op (univKan A) (ordinaryNativeMap (DecoratedFree.unit A)) = ordinaryNativeMap (NativeNatOp.equiv A S φ) :=
  ((ordinaryNativeMapEquiv S (obj A)).apply_symm_apply _).symm

/-- A uniform `n`-boundary for the native interface: a map `∂Δ[n] ⟶ obj A`. -/
abbrev NativeUniformBoundary (A : SSet.{0}) (n : ℕ) : Type := (∂Δ[n] : SSet.{0}) ⟶ obj A

variable {n : ℕ}

/-- The value of a uniform boundary at a native Kan complex and a native input. -/
def boundaryEval (b : NativeUniformBoundary A n) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    NativeSimplicialMap (ordinaryNative ∂Δ[n]) T.toSimplicialSet :=
  (nativeLift A T x).comp (ordinaryNativeMap b)

/-- `ω` is a native natural filler of `b`: at every native Kan complex and every native input, its
restriction to `∂Δ[n]` is the value of `b`. -/
def IsNativeNaturalFiller (b : NativeUniformBoundary A n) (ω : NativeNatOp A (Δ[n] : SSet.{0})) :
    Prop :=
  ∀ (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet),
    (ω.op T x).comp (ordinaryNativeMap ∂Δ[n].ι) = boundaryEval b T x

lemma isNativeNaturalFiller_iff (b : NativeUniformBoundary A n)
    (ω : NativeNatOp A (Δ[n] : SSet.{0})) :
    IsNativeNaturalFiller b ω ↔ ∂Δ[n].ι ≫ NativeNatOp.equiv A _ ω = b := by
  constructor
  · intro h
    apply ordinaryNativeMap_injective
    have := h (univKan A) (ordinaryNativeMap (DecoratedFree.unit A))
    rw [NativeNatOp.universal_op, boundaryEval, nativeLift_self] at this
    rw [ordinaryNativeMap_comp]
    exact this
  · intro h T x
    rw [NativeNatOp.op_eq, boundaryEval, ← h, ordinaryNativeMap_comp]
    rfl

/-- **Native natural fillers are exactly the extensions in the universal instance.** -/
def nativeNaturalFillerEquiv (b : NativeUniformBoundary A n) :
    { ω : NativeNatOp A (Δ[n] : SSet.{0}) // IsNativeNaturalFiller b ω } ≃
      { σ : (Δ[n] : SSet.{0}) ⟶ obj A // ∂Δ[n].ι ≫ σ = b } :=
  (NativeNatOp.equiv A _).subtypeEquiv fun ω => isNativeNaturalFiller_iff b ω

/-- **The universal instance is the only obstruction** (native form). -/
theorem exists_nativeNaturalFiller_iff (b : NativeUniformBoundary A n) :
    (∃ ω, IsNativeNaturalFiller b ω) ↔ ∃ σ : (Δ[n] : SSet.{0}) ⟶ obj A, ∂Δ[n].ι ≫ σ = b :=
  ⟨fun ⟨ω, hω⟩ => ⟨_, (nativeNaturalFillerEquiv b ⟨ω, hω⟩).2⟩,
    fun ⟨σ, hσ⟩ => ⟨_, ((nativeNaturalFillerEquiv b).symm ⟨σ, hσ⟩).2⟩⟩

variable (A) in
/-- The ordinary map `obj A ⟶ T.ordinary` of the native extension of `x`. -/
abbrev evalMap (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    obj A ⟶ T.toSimplicialSet.ordinary :=
  fromOrdinaryNative (obj A) _ (nativeLift A T x)

lemma evalMap_eq (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    evalMap A T x = DecoratedFree.lift A (decFill T) (fromOrdinaryNative A _ x) :=
  fromOrdinaryNative_nativeLift T x

lemma evalMap_universal : evalMap A (univKan A) (ordinaryNativeMap (DecoratedFree.unit A)) =
    (ordinaryNativeIso (obj A)).inv := by
  change fromOrdinaryNative (obj A) _ (nativeLift A (univKan A) _) = _
  rw [nativeLift_self, fromOrdinaryNative_apply, NativeSimplicialMap.ordinary_id,
    Category.comp_id]

lemma evalMap_comp_strict {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    evalMap A T' (g.comp x) = evalMap A T x ≫ g.ordinary := by
  change fromOrdinaryNative (obj A) _ (nativeLift A T' (g.comp x)) =
    fromOrdinaryNative (obj A) _ (nativeLift A T x) ≫ g.ordinary
  rw [nativeLift_comp_strict g hg, fromOrdinaryNative_comp]

lemma fromOrdinaryNative_boundaryEval (b : NativeUniformBoundary A n) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) :
    fromOrdinaryNative _ _ (boundaryEval b T x) = b ≫ evalMap A T x :=
  fromOrdinaryNative_comp_ordinaryNativeMap b _

/-- **Natural fillers versus fillers of every evaluated boundary.** A uniform boundary has a native
natural filler iff, for every native Kan complex `T` and native input `x`, the evaluated
boundary extends in `T.ordinary`. -/
theorem exists_nativeNaturalFiller_iff_forall_eval (b : NativeUniformBoundary A n) :
    (∃ ω, IsNativeNaturalFiller b ω) ↔
      ∀ (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet),
        ∃ σ : (Δ[n] : SSet.{0}) ⟶ T.toSimplicialSet.ordinary,
          ∂Δ[n].ι ≫ σ = fromOrdinaryNative _ _ (boundaryEval b T x) := by
  rw [exists_nativeNaturalFiller_iff]
  constructor
  · rintro ⟨σ, hσ⟩ T x
    exact ⟨σ ≫ evalMap A T x, by rw [fromOrdinaryNative_boundaryEval, ← hσ, Category.assoc]⟩
  · intro h
    obtain ⟨σ, hσ⟩ := h (univKan A) (ordinaryNativeMap (DecoratedFree.unit A))
    rw [fromOrdinaryNative_boundaryEval, evalMap_universal] at hσ
    exact ⟨σ ≫ (ordinaryNativeIso (obj A)).hom, by
      rw [← Category.assoc, hσ, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

variable (A) in
/-- The free object is a contractible Kan complex when the input is weakly contractible. -/
theorem isContractibleKan_obj (hA : WeaklyContractible A) : IsContractibleKan (obj A) := by
  have := kanComplex_obj A
  exact isContractibleKan_of_anodyne (DecoratedFree.unit A) (DecoratedFree.anodyne_unit A) hA

/-- **Native uniform natural filling.** If `A` is weakly contractible, every uniform boundary of
every dimension has a native natural filler (natural for all strict native maps between all
native Kan complexes, whose chosen fillers may depend on the extra facets). -/
theorem nativeUniformNaturalFilling (hA : WeaklyContractible A) (b : NativeUniformBoundary A n) :
    ∃ ω, IsNativeNaturalFiller b ω :=
  (exists_nativeNaturalFiller_iff b).2
    (isContractibleKan_iff_forall_extends.1 (isContractibleKan_obj A hA) n b)

variable (A) in
/-- **Native uniform natural filling characterizes weak contractibility.** -/
theorem forall_exists_nativeNaturalFiller_iff :
    (∀ (n : ℕ) (b : NativeUniformBoundary A n), ∃ ω, IsNativeNaturalFiller b ω) ↔
      WeaklyContractible A := by
  have := kanComplex_obj A
  rw [weaklyContractible_iff_isContractibleKan_of_anodyne (DecoratedFree.unit A) (DecoratedFree.anodyne_unit A),
    isContractibleKan_iff_forall_extends]
  exact forall_congr' fun n => forall_congr' fun b => exists_nativeNaturalFiller_iff b

end NatOp

/-! ### 4. Components and generated vertices -/

section Components

open DecoratedFree

/-- The decorated fillers of a chosen Kan complex (ignoring the extras). -/
def chosenDecorated (K : ChosenKan.{0}) : DecoratedFill K.X :=
  ⟨fun h _ => K.fill h, fun h _ => K.fill_spec h⟩

/-- Every map into a discrete simplicial set preserves the (unique) decorated fillers. -/
theorem decoratedStrict_toDisc {X : SSet.{0}} (D : DecoratedFill X) {T : Type} (g : X ⟶ disc T) :
    DecoratedStrict g D (chosenDecorated (discKan T)) := by
  intro n i h e
  apply disc_hom_ext_horn (i := i)
  rw [← Category.assoc, D.fill_spec]
  exact ((discKan T).fill_spec _).symm

variable (A : SSet.{0})

/-- Components of the input inject into components of `obj A`. -/
theorem mapπ₀_unit_injective : Function.Injective (mapπ₀ (DecoratedFree.unit A)) := by
  intro c c' h
  induction c using π₀.rec with | mk a =>
  induction c' using π₀.rec with | mk a' =>
  let q := DecoratedFree.lift A (chosenDecorated (discKan (π₀ A))) (toDiscπ₀ A)
  have hq := DecoratedFree.unit_lift A (chosenDecorated (discKan (π₀ A))) (toDiscπ₀ A)
  have := disc_eq_of_π₀_eq (congrArg (mapπ₀ q) h)
  have e₁ := congrArg (fun f => f.app _ a) hq
  have e₂ := congrArg (fun f => f.app _ a') hq
  simp only [comp_app] at e₁ e₂
  rw [← toDiscπ₀_app_zero, ← toDiscπ₀_app_zero]
  exact e₁.symm.trans (this.trans e₂)

/-- **Every component of `obj A` meets the input**, generated vertices included. -/
theorem mapπ₀_unit_surjective : Function.Surjective (mapπ₀ (DecoratedFree.unit A)) := by
  intro c
  induction c using π₀.rec with | mk r =>
  let P : π₀ (obj A) → ULift.{0} Prop := fun c => ULift.up (c ∈ Set.range (mapπ₀ (DecoratedFree.unit A)))
  let χ : obj A ⟶ disc (ULift.{0} Prop) := toDiscπ₀ _ ≫ discMap P
  have hχ : χ = discConst _ (ULift.up True) := by
    apply DecoratedFree.hom_ext_of_strict A (chosenDecorated (discKan _)) (decoratedStrict_toDisc _ _)
      (decoratedStrict_toDisc _ _)
    ext m a
    change P (π₀.mk ((obj A).map _ ((DecoratedFree.unit A).app m a))) = ULift.up True
    rw [← NatTrans.naturality_apply (DecoratedFree.unit A)]
    simp only [P]
    congr 1
    exact eq_true ⟨_, mapπ₀_mk _ _⟩
  have := congrArg (fun f => f.app _ r) hχ
  change P ((toDiscπ₀ _).app _ r) = ULift.up True at this
  rw [toDiscπ₀_app_zero] at this
  have := congrArg ULift.down this
  simp only [P] at this
  exact of_eq_true this

theorem mapπ₀_unit_bijective : Function.Bijective (mapπ₀ (DecoratedFree.unit A)) :=
  ⟨mapπ₀_unit_injective A, mapπ₀_unit_surjective A⟩

/-- **Generated vertices.** Every vertex of `obj A` lies in the component of the unit image of an
input vertex. -/
theorem exists_unit_vertex_component (y : (obj A) _⦋0⦌) :
    ∃ a : A _⦋0⦌, π₀.mk ((DecoratedFree.unit A).app _ a) = π₀.mk y := by
  obtain ⟨c, hc⟩ := mapπ₀_unit_surjective A (π₀.mk y)
  induction c using π₀.rec with | mk a =>
  exact ⟨a, by rw [← hc, mapπ₀_mk]⟩

end Components

/-! ### 5. Pointed comparison classes and their naturality -/

section Pointed

variable {Z Z' Z'' : SSet.{0}} {n : ℕ}

/-- Pushforward of a pointed simplex along `g`, with an explicit equation for the base point. -/
def ptPush (g : Z ⟶ Z') {x : Z _⦋0⦌} {y : Z' _⦋0⦌} (hy : g.app _ x = y) (f : Z.PtSimplex n x) :
    Z'.PtSimplex n y :=
  f.comp (RelativeMorphism.ofSimplex₀ g x y hy) (by
    ext k u
    simp)

@[simp] lemma ptPush_map (g : Z ⟶ Z') {x : Z _⦋0⦌} {y : Z' _⦋0⦌} (hy : g.app _ x = y)
    (f : Z.PtSimplex n x) : (ptPush g hy f).map = f.map ≫ g := rfl

/-- Pushforward of the relation `RelStruct`. -/
def relStructPush (g : Z ⟶ Z') {x : Z _⦋0⦌} {y : Z' _⦋0⦌} (hy : g.app _ x = y)
    {f f' : Z.PtSimplex n x} {i : Fin (n + 1)} (r : PtSimplex.RelStruct f f' i) :
    PtSimplex.RelStruct (ptPush g hy f) (ptPush g hy f') i where
  map := r.map ≫ g
  δ_castSucc_map := by rw [r.δ_castSucc_map_assoc, ptPush_map]
  δ_succ_map := by rw [r.δ_succ_map_assoc, ptPush_map]
  δ_map_of_lt j hj := by rw [r.δ_map_of_lt_assoc j hj, const_comp, hy]
  δ_map_of_gt j hj := by rw [r.δ_map_of_gt_assoc j hj, const_comp, hy]

/-- Pushforward of homotopy classes of pointed simplices along a map, with an explicit equation
for the base point. -/
def HomotopyClasses.mapOf (g : Z ⟶ Z') {x : Z _⦋0⦌} {y : Z' _⦋0⦌} (hy : g.app _ x = y) :
    HomotopyClasses Z n x → HomotopyClasses Z' n y :=
  Quot.lift (fun f => HomotopyClasses.mk (ptPush g hy f))
    (fun _ _ ⟨r⟩ => Quot.sound ⟨relStructPush g hy r⟩)

lemma HomotopyClasses.mapOf_mk (g : Z ⟶ Z') {x : Z _⦋0⦌} {y : Z' _⦋0⦌} (hy : g.app _ x = y)
    (f : Z.PtSimplex n x) :
    HomotopyClasses.mapOf g hy (HomotopyClasses.mk f) = HomotopyClasses.mk (ptPush g hy f) := rfl

lemma HomotopyClasses.mapOf_one (g : Z ⟶ Z') {x : Z _⦋0⦌} {y : Z' _⦋0⦌} (hy : g.app _ x = y) :
    HomotopyClasses.mapOf (n := n) g hy HomotopyClasses.one = HomotopyClasses.one := by
  change HomotopyClasses.mk _ = HomotopyClasses.mk _
  congr 1
  ext : 1
  change SSet.const x ≫ g = SSet.const y
  rw [const_comp, hy]

lemma HomotopyClasses.mapOf_comp (g : Z ⟶ Z') (g' : Z' ⟶ Z'') {x : Z _⦋0⦌} {y : Z' _⦋0⦌}
    {z : Z'' _⦋0⦌} (hy : g.app _ x = y) (hz : g'.app _ y = z) (hxz : (g ≫ g').app _ x = z)
    (c : HomotopyClasses Z n x) :
    HomotopyClasses.mapOf g' hz (HomotopyClasses.mapOf g hy c) =
      HomotopyClasses.mapOf (g ≫ g') hxz c := by
  induction c using Quot.ind with | mk f =>
  change HomotopyClasses.mk _ = HomotopyClasses.mk _
  congr 1

lemma HomotopyClasses.mapOf_congr {g g' : Z ⟶ Z'} (h : g = g') {x : Z _⦋0⦌} {y : Z' _⦋0⦌}
    (hy : g.app _ x = y) (hy' : g'.app _ x = y) (c : HomotopyClasses Z n x) :
    HomotopyClasses.mapOf g hy c = HomotopyClasses.mapOf g' hy' c := by
  subst h
  rfl

/-- In a Kan complex, a class is the base point iff a representative is related to the constant
simplex. -/
theorem HomotopyClasses.mk_eq_one_iff [KanComplex Z] {x : Z _⦋0⦌} (f : Z.PtSimplex n x) :
    HomotopyClasses.mk f = HomotopyClasses.one ↔
      Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const) :=
  ⟨fun h => (relStruct₀_const_iff_of_eqvGen (Quot.eqvGen_exact h)).2 ⟨PtSimplex.RelStruct.refl _ _⟩,
    fun ⟨r⟩ => Quot.sound ⟨r⟩⟩

open DecoratedFree

variable {A : SSet.{0}}

/-- **Choice-independence of the pointed criterion.** For any vertex `y` of `obj A` (generated or
not) and any pointed sphere `f` at `y` freely homotopic to the uniform boundary `b`, `b` has a
native natural filler iff the class of `f` is the base point of `HomotopyClasses (obj A) n y`. -/
theorem nativeNaturalFiller_iff_pointed (b : NativeUniformBoundary A (n + 1)) {y : (obj A) _⦋0⦌}
    (f : (obj A).PtSimplex n y) (hf : π₀.mk (vtx (sphere f)) = π₀.mk (vtx b)) :
    (∃ ω, IsNativeNaturalFiller b ω) ↔ HomotopyClasses.mk f = HomotopyClasses.one := by
  have := kanComplex_obj A
  rw [exists_nativeNaturalFiller_iff, HomotopyClasses.mk_eq_one_iff, ← sphere_extends_iff,
    extends_iff_freelyNull, extends_iff_freelyNull]
  exact ⟨fun h => h.of_π₀_eq hf.symm, fun h => h.of_π₀_eq hf⟩

/-- **The pointed universal comparison class, based at an input vertex.** Every uniform boundary
`b : ∂Δ[n + 1] ⟶ obj A` is freely homotopic to the pointed sphere of some `f` based at the unit
image of a vertex `a` of `A` (even when the vertices of `b` are generated vertices of `obj A`),
and `b` has a native natural filler iff the class of `f` is trivial. -/
theorem nativePointedComparison (b : NativeUniformBoundary A (n + 1)) :
    ∃ (a : A _⦋0⦌) (f : (obj A).PtSimplex n ((DecoratedFree.unit A).app _ a)),
      π₀.mk (vtx (sphere f)) = π₀.mk (vtx b) ∧
        ((∃ ω, IsNativeNaturalFiller b ω) ↔ HomotopyClasses.mk f = HomotopyClasses.one) := by
  have := kanComplex_obj A
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (hornToBoundary (0 : Fin (n + 2)) ≫ b)
  obtain ⟨y, hy⟩ := (freelyNull_stdSimplex τ).precomp Λ[n + 1, 0].ι
  rw [← hτ] at hy
  obtain ⟨a, ha⟩ := exists_unit_vertex_component A y
  obtain ⟨f, hf, -⟩ := exists_pointed_of_horn b ((DecoratedFree.unit A).app _ a)
    (hy.trans (π₀_vtx_const_eq ha.symm))
  exact ⟨a, f, hf, nativeNaturalFiller_iff_pointed b f hf⟩

/-- The comparison class evaluated at a native Kan complex `T` and a native input `x`: the
pushforward along the ordinary map of the native extension. -/
def evalClass (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet)
    {y : (obj A) _⦋0⦌} (c : HomotopyClasses (obj A) n y) :
    HomotopyClasses T.toSimplicialSet.ordinary n ((evalMap A T x).app _ y) :=
  HomotopyClasses.mapOf (evalMap A T x) rfl c

/-- **Naturality of the evaluated comparison class** in strict native maps `g : T ⟶ T'`. -/
theorem evalClass_natural {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) {y : (obj A) _⦋0⦌}
    (c : HomotopyClasses (obj A) n y)
    (hy : (evalMap A T' (g.comp x)).app _ y = g.ordinary.app _ ((evalMap A T x).app _ y)) :
    HomotopyClasses.mapOf g.ordinary rfl (evalClass T x c) =
      HomotopyClasses.mapOf (evalMap A T' (g.comp x)) hy c := by
  rw [evalClass, HomotopyClasses.mapOf_comp _ _ rfl rfl rfl]
  exact HomotopyClasses.mapOf_congr (evalMap_comp_strict g hg x).symm _ _ c

/-- The base-point equation of `evalClass_natural` always holds. -/
lemma evalMap_app_comp_strict {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) (y : (obj A) _⦋0⦌) :
    (evalMap A T' (g.comp x)).app _ y = g.ordinary.app _ ((evalMap A T x).app _ y) := by
  rw [evalMap_comp_strict g hg x]
  rfl

/-- A trivial comparison class evaluates to the trivial class at every native Kan complex and
every native input. -/
theorem evalClass_eq_one (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) {y : (obj A) _⦋0⦌}
    {c : HomotopyClasses (obj A) n y} (hc : c = HomotopyClasses.one) :
    evalClass T x c = HomotopyClasses.one := by
  rw [hc, evalClass, HomotopyClasses.mapOf_one]

/-- The base point of the evaluated class of the comparison class at an input vertex `a` is the
image of `a` under the native input (read in `T.ordinary`). -/
lemma evalMap_app_unit (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative A) T.toSimplicialSet) (a : A _⦋0⦌) :
    (evalMap A T x).app _ ((DecoratedFree.unit A).app _ a) = (fromOrdinaryNative A _ x).app _ a := by
  rw [evalMap_eq]
  have e := congrArg (fun f => f.app _ a)
    (DecoratedFree.unit_lift A (decFill T) (fromOrdinaryNative A _ x))
  simp only [comp_app] at e
  exact e

end Pointed

end NativeFree

end NaturalCoherence

end
