import NaturalCoherence.FreePointComparison

/-!
# Natural pointed loops, natural comparison families, and their coherence

This file builds on `FreePointComparison.lean` (namespace `FreePoint`) and reuses its maps
`mapPath`, `mapPath2`, `mapPath3`, `mapHom`, its object `K0 = univKan Δ[0]`, its generator `gen`,
its uniform loops `UniformLoop = K0.PathSpace gen gen`, its universal class `universalClass`, and
its evaluation `ev T x = nativeLift Δ[0] T x` with `evClass`.

## 1. Strict native maps preserve the chosen vertical composite and inverse

`transPath2` and `symmPath2` are faces of chosen fillers of `3`-horns. A native map that preserves
the chosen fillers (`NativeStrict`) therefore preserves them:

* **`mapPath2_transPath2`**, **`mapPath2_symmPath2`**: equalities of native `2`-cells (not just of
  classes), for every strict native map;
* **`mapHom_compose`**, **`mapHom_inverse`**: the induced map on exact-track classes
  `VerticalClasses.Hom` is compatible with `VerticalClasses.compose` and `VerticalClasses.inverse`;
* `mapHom_identity` (no strictness needed).

## 2. Reading a class with other names for its boundary

`Path2.recast`, `Path3.recast`, `Hom.recast` move a cell or class along equalities of the
underlying edge simplices (no casts of types), with `Hom.recast_rfl`, `Hom.recast_recast`,
`Hom.recast_identity`, `mapHom_recast` and the new `Hom.recast_compose`, `Hom.recast_inverse`.

## 3. Natural pointed loops

`UniformLoop` in `FreePointComparison.lean` is simply a loop at `gen`. A generic native natural
operation `NativeNatOp Δ[0] Δ[1]` corresponds by `NativeNatOp.equiv` to an *edge* `Δ[1] ⟶ obj Δ[0]`
with arbitrary endpoints, not to a loop at the base point. The pointed condition is stated here:

* `NaturalLoop`: a loop at the base point of every pointed native Kan complex `(T, x)`, commuting
  with every strict native map (`natural`).
* **`NaturalLoop.equiv : NaturalLoop ≃ UniformLoop`** (Yoneda, through `nativeLift_strict`,
  `nativeLift_unit`, `nativeLift_self`, `nativeLift_comp_strict`).
* `pointEquiv`, `pointInput`, `comp_pointInput`: a pointing is the same as a base point.

## 4. Natural comparison families

* `classAt ℓ ℓ' T x`: `evClass T x` of the universal class, read as a class
  `ℓ.loop T x ⇒ ℓ'.loop T x` by `Hom.recast` (an explicit transport along equalities of edges,
  so naturality below is an **equality**, not a heterogeneous equality).
* **`classAt_natural`**: `pushAt` along a strict native map sends the class at `(T, x)` to the
  class at `(T', g ∘ x)`. `classAt_universal`, `classAt_self`.
* **`natural_family_unique`**: every natural family of comparison classes is `classAt`.

## 5. Coherence with vertical composition and inverses

* `universalClass_compose`, `universalClass_inverse` (uniqueness at the free object).
* `evClass_compose`, `evClass_inverse` (strictness of `ev`).
* **`classAt_compose`**: `classAt ℓ ℓ' ∘ᵥ classAt ℓ' ℓ'' = classAt ℓ ℓ''` at every pointed target.
* **`classAt_inverse`**: `(classAt ℓ ℓ')⁻¹ = classAt ℓ' ℓ` at every pointed target.
* `pushAt_compose`, `pushAt_inverse`: the naturality transport along a strict map commutes with
  vertical composition and inverses.

## Scope

* All compatibilities with composition and inverses use `NativeStrict` (preservation of the chosen
  fillers). For non-strict native maps they are not claimed.
* `classAt ℓ ℓ' T x` is one class of the `π₂`-torsor `VerticalClasses.Hom T _ _`; it is not
  claimed to be the only class in `T`. Uniqueness is only for natural families.
* `SSet.{0}`, extras indexed by `ℕ`. No new axioms.
-/

open CategoryTheory Limits Simplicial SSet Opposite
open HigherLambdaModel.Lambda.ExtensionalKan

noncomputable section

namespace NaturalCoherence

namespace FreePoint

open NativeDecorated NativeFree DecoratedFree

/-! ### 0. Extensionality and identities -/

section Basic

variable {K L : KanComplex}

theorem PathSpace.ext' {a b : K.Obj} {p q : K.PathSpace a b} (h : p.simplex = q.simplex) :
    p = q := by
  cases p; cases q; cases h; rfl

theorem Path2.ext' {a b : K.Obj} {p q : K.PathSpace a b} {α β : K.Path2 p q}
    (h : α.simplex = β.simplex) : α = β := by
  cases α; cases β; cases h; rfl

variable (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)

lemma mapPath_reflPath (a : K.Obj) : mapPath f (K.reflPath a) = L.reflPath (f.simplex 0 a) :=
  PathSpace.ext' (mapPath_reflPath_simplex f a)

lemma map_reflPath2_reflPath_simplex (b : K.Obj) :
    f.simplex 2 (K.reflPath2 (K.reflPath b)).simplex =
      (L.reflPath2 (L.reflPath (f.simplex 0 b))).simplex := by
  rw [map_reflPath2_simplex, mapPath_reflPath]

/-- Pushing preserves the identity class (no strictness needed). -/
theorem mapHom_identity {a b : K.Obj} (p : K.PathSpace a b) :
    mapHom f (VerticalClasses.identity K p) = VerticalClasses.identity L (mapPath f p) :=
  congrArg (VerticalClasses.ofPath2 L)
    (Path2.ext' (α := mapPath2 f (K.reflPath2 p)) (β := L.reflPath2 (mapPath f p))
      (map_reflPath2_simplex f p))

end Basic

/-! ### 1. Strict native maps preserve `transPath2` and `symmPath2` -/

section Strict

variable {K L : KanComplex} (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)
  (hf : NativeStrict f K.nativeFill L.nativeFill)

include hf in
/-- **A strict native map preserves the chosen vertical composite** of native `2`-cells. -/
theorem mapPath2_transPath2 {a b : K.Obj} {p q r : K.PathSpace a b}
    (α : K.Path2 p q) (β : K.Path2 q r) :
    mapPath2 f (K.transPath2 α β) = L.transPath2 (mapPath2 f α) (mapPath2 f β) := by
  apply Path2.ext'
  change f.simplex 2 (K.transPath2 α β).simplex = (L.transPath2 _ _).simplex
  dsimp only [KanComplex.transPath2]
  rw [f.face_comm 2 2 (by omega)]
  refine congrArg (L.face 2 2) ((hf _).trans (congrArg L.fill (horn_ext fun i hi => ?_)))
  change f.simplex 2 (if h0 : i = 0 then _ else if h1 : i = 1 then β.simplex else α.simplex) =
    (if h0 : i = 0 then _ else if h1 : i = 1 then (mapPath2 f β).simplex
      else (mapPath2 f α).simplex)
  split_ifs
  · exact map_reflPath2_reflPath_simplex f b
  · rfl
  · rfl

include hf in
/-- **A strict native map preserves the chosen vertical inverse** of a native `2`-cell. -/
theorem mapPath2_symmPath2 {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    mapPath2 f (K.symmPath2 α) = L.symmPath2 (mapPath2 f α) := by
  apply Path2.ext'
  change f.simplex 2 (K.symmPath2 α).simplex = (L.symmPath2 _).simplex
  dsimp only [KanComplex.symmPath2]
  rw [f.face_comm 2 1 (by omega)]
  refine congrArg (L.face 2 1) ((hf _).trans (congrArg L.fill (horn_ext fun i hi => ?_)))
  change f.simplex 2 (if h0 : i = 0 then _ else if h2 : i = 2 then _ else α.simplex) =
    (if h0 : i = 0 then _ else if h2 : i = 2 then _ else (mapPath2 f α).simplex)
  split_ifs
  · exact map_reflPath2_reflPath_simplex f b
  · exact map_reflPath2_simplex f p
  · rfl

include hf in
/-- **Strict pushes are compatible with vertical composition of classes.** -/
theorem mapHom_compose {a b : K.Obj} {p q r : K.PathSpace a b}
    (c : VerticalClasses.Hom K p q) (d : VerticalClasses.Hom K q r) :
    mapHom f (VerticalClasses.compose K c d) =
      VerticalClasses.compose L (mapHom f c) (mapHom f d) := by
  induction c using Quotient.ind
  induction d using Quotient.ind
  exact congrArg (VerticalClasses.ofPath2 L) (mapPath2_transPath2 f hf _ _)

include hf in
/-- **Strict pushes are compatible with inverses of classes.** -/
theorem mapHom_inverse {a b : K.Obj} {p q : K.PathSpace a b} (c : VerticalClasses.Hom K p q) :
    mapHom f (VerticalClasses.inverse K c) = VerticalClasses.inverse L (mapHom f c) := by
  induction c using Quotient.ind
  exact congrArg (VerticalClasses.ofPath2 L) (mapPath2_symmPath2 f hf _)

end Strict

/-! ### 2. Moving a class along equalities of edges -/

section Recast

variable {K : KanComplex} {a b a' b' : K.Obj}
  {p q : K.PathSpace a b} {p' q' : K.PathSpace a' b'}

lemma source_eq_of_simplex (hp : p.simplex = p'.simplex) : a = a' := by
  rw [← p.source, ← p'.source, hp]

lemma target_eq_of_simplex (hp : p.simplex = p'.simplex) : b = b' := by
  rw [← p.target, ← p'.target, hp]

/-- A native `2`-cell, read with other names for its boundary edges. -/
def Path2.recast (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex) (α : K.Path2 p q) :
    K.Path2 p' q' where
  simplex := α.simplex
  face0 := by rw [α.face0, target_eq_of_simplex hp]
  face1 := α.face1.trans hq
  face2 := α.face2.trans hp

/-- A native `3`-cell, read with other names for its boundary. -/
def Path3.recast (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex) {α β : K.Path2 p q}
    (η : K.Path3 α β) : K.Path3 (Path2.recast hp hq α) (Path2.recast hp hq β) where
  simplex := η.simplex
  face0 := by rw [η.face0, target_eq_of_simplex hp]
  face1 := η.face1
  face2 := η.face2
  face3 := by
    rw [η.face3]
    change K.degen 1 1 p.simplex = K.degen 1 1 p'.simplex
    rw [hp]

/-- A comparison class, read with other names for its boundary edges. -/
def Hom.recast (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex)
    (c : VerticalClasses.Hom K p q) : VerticalClasses.Hom K p' q' :=
  Quotient.liftOn c (fun α => VerticalClasses.ofPath2 K (Path2.recast hp hq α))
    (fun _ _ ⟨η⟩ => (VerticalClasses.equal_iff_path3 K _ _).2 ⟨Path3.recast hp hq η⟩)

@[simp] lemma Hom.recast_ofPath2 (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex)
    (α : K.Path2 p q) :
    Hom.recast hp hq (VerticalClasses.ofPath2 K α) =
      VerticalClasses.ofPath2 K (Path2.recast hp hq α) :=
  rfl

theorem Hom.recast_rfl (hp : p.simplex = p.simplex) (hq : q.simplex = q.simplex)
    (c : VerticalClasses.Hom K p q) : Hom.recast hp hq c = c := by
  induction c using Quotient.ind
  rfl

theorem Hom.recast_recast {a'' b'' : K.Obj} {p'' q'' : K.PathSpace a'' b''}
    (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex)
    (hp' : p'.simplex = p''.simplex) (hq' : q'.simplex = q''.simplex)
    (c : VerticalClasses.Hom K p q) :
    Hom.recast hp' hq' (Hom.recast hp hq c) = Hom.recast (hp.trans hp') (hq.trans hq') c := by
  induction c using Quotient.ind
  rfl

theorem Hom.recast_identity (hp : p.simplex = p'.simplex) :
    Hom.recast hp hp (VerticalClasses.identity K p) = VerticalClasses.identity K p' := by
  refine congrArg (VerticalClasses.ofPath2 K) (Path2.ext' ?_)
  change K.degen 1 1 p.simplex = K.degen 1 1 p'.simplex
  rw [hp]

theorem mapHom_recast {L : KanComplex} (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)
    (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex) (c : VerticalClasses.Hom K p q) :
    mapHom f (Hom.recast hp hq c) =
      Hom.recast (congrArg (f.simplex 1) hp) (congrArg (f.simplex 1) hq) (mapHom f c) := by
  induction c using Quotient.ind
  rfl

/-- Reading with other boundary names commutes with vertical composition. -/
theorem Hom.recast_compose {r : K.PathSpace a b} {r' : K.PathSpace a' b'}
    (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex) (hr : r.simplex = r'.simplex)
    (c : VerticalClasses.Hom K p q) (d : VerticalClasses.Hom K q r) :
    Hom.recast hp hr (VerticalClasses.compose K c d) =
      VerticalClasses.compose K (Hom.recast hp hq c) (Hom.recast hq hr d) := by
  obtain rfl := source_eq_of_simplex hp
  obtain rfl := target_eq_of_simplex hp
  obtain rfl := PathSpace.ext' hp
  obtain rfl := PathSpace.ext' hq
  obtain rfl := PathSpace.ext' hr
  rw [Hom.recast_rfl, Hom.recast_rfl, Hom.recast_rfl]

/-- Reading with other boundary names commutes with inverses. -/
theorem Hom.recast_inverse (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex)
    (c : VerticalClasses.Hom K p q) :
    Hom.recast hq hp (VerticalClasses.inverse K c) =
      VerticalClasses.inverse K (Hom.recast hp hq c) := by
  obtain rfl := source_eq_of_simplex hp
  obtain rfl := target_eq_of_simplex hp
  obtain rfl := PathSpace.ext' hp
  obtain rfl := PathSpace.ext' hq
  rw [Hom.recast_rfl, Hom.recast_rfl]

end Recast

/-! ### 3. Natural pointed loops -/

section Pointed

/-- The universal pointing: the native unit. -/
abbrev unitN : Pointing K0 := ordinaryNativeMap (DecoratedFree.unit Pt)

lemma basept_unitN : basept unitN = gen := rfl

/-- A pointing is exactly a base point. -/
def pointEquiv (T : KanComplex) : Pointing T ≃ T.Obj :=
  (fromOrdinaryNative _ _).trans (yonedaEquiv.trans (T.toSimplicialSet.ordinaryDegree 0))

theorem pointEquiv_apply (T : KanComplex) (x : Pointing T) : pointEquiv T x = basept x := by
  change T.toSimplicialSet.ordinaryDegree 0 (yonedaEquiv (fromOrdinaryNative _ _ x)) = _
  rw [fromOrdinaryNative_apply, yonedaEquiv_comp, NativeSimplicialMap.ordinary_degree]
  congr 1
  exact pt0_eq _

/-- The pointing of a pointed target `(T, t)`. -/
abbrev pointInput (T : KanComplex) (t : T.Obj) : Pointing T := (pointEquiv T).symm t

theorem basept_pointInput (T : KanComplex) (t : T.Obj) : basept (pointInput T t) = t := by
  rw [← pointEquiv_apply, Equiv.apply_symm_apply]

/-- A native map carries the pointing of `(T, t)` to the pointing of `(T', g t)`. -/
theorem comp_pointInput {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet) (t : T.Obj) :
    g.comp (pointInput T t) = pointInput T' (g.simplex 0 t) := by
  apply (pointEquiv T').injective
  rw [pointEquiv_apply, Equiv.apply_symm_apply]
  exact congrArg (g.simplex 0) (basept_pointInput T t)

/-- A **natural pointed loop**: a loop at the base point of every pointed native Kan complex,
commuting with every strict native map. -/
structure NaturalLoop : Type 1 where
  /-- The loop at a pointed native Kan complex. -/
  loop : ∀ (T : KanComplex) (x : Pointing T), T.PathSpace (basept x) (basept x)
  /-- Naturality for strict native maps. -/
  natural : ∀ {T T' : KanComplex} (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet),
    NativeStrict g T.nativeFill T'.nativeFill →
    ∀ x, mapPath g (loop T x) = loop T' (g.comp x)

theorem NaturalLoop.ext {ℓ ℓ' : NaturalLoop} (h : ℓ.loop = ℓ'.loop) : ℓ = ℓ' := by
  cases ℓ; cases ℓ'; cases h; rfl

/-- A native path, read with other names for its endpoints. -/
def recastPath {T : KanComplex} {a b a' b' : T.Obj} (p : T.PathSpace a b) (ha : a = a')
    (hb : b = b') : T.PathSpace a' b' :=
  ⟨p.simplex, p.source.trans ha, p.target.trans hb⟩

/-- The evaluation of a uniform loop at a pointed target. -/
def evalLoop (ℓ₀ : UniformLoop) (T : KanComplex) (x : Pointing T) :
    T.PathSpace (basept x) (basept x) :=
  recastPath (mapPath (ev T x) ℓ₀) (ev_gen T x) (ev_gen T x)

lemma ev_comp_unitN (T : KanComplex) (x : Pointing T) : (ev T x).comp unitN = x :=
  nativeLift_unit T x

lemma loop_simplex_congr (ℓ : NaturalLoop) (T : KanComplex) {x y : Pointing T} (h : y = x) :
    (ℓ.loop T y).simplex = (ℓ.loop T x).simplex := by
  subst h; rfl

/-- Every natural pointed loop is the evaluation of its loop at the universal pointed target. -/
theorem NaturalLoop.loop_simplex (ℓ : NaturalLoop) (T : KanComplex) (x : Pointing T) :
    (ℓ.loop T x).simplex = (ev T x).simplex 1 (ℓ.loop K0 unitN).simplex := by
  have h := congrArg KanComplex.PathSpace.simplex (ℓ.natural (ev T x) (ev_strict T x) unitN)
  exact (loop_simplex_congr ℓ T (ev_comp_unitN T x)).symm.trans h.symm

/-- **Natural pointed loops are the loops at the generator** (Yoneda). -/
def NaturalLoop.equiv : NaturalLoop ≃ UniformLoop where
  toFun ℓ := ℓ.loop K0 unitN
  invFun ℓ₀ :=
    { loop := evalLoop ℓ₀
      natural := fun g hg x => PathSpace.ext' (by
        change g.simplex 1 ((ev _ x).simplex 1 ℓ₀.simplex) = (ev _ (g.comp x)).simplex 1 ℓ₀.simplex
        rw [← ev_natural g hg x _ rfl]
        rfl) }
  left_inv ℓ := NaturalLoop.ext (funext fun T => funext fun x =>
    PathSpace.ext' (ℓ.loop_simplex T x).symm)
  right_inv ℓ₀ := PathSpace.ext' (by
    change (ev K0 unitN).simplex 1 ℓ₀.simplex = ℓ₀.simplex
    rw [ev_self]
    rfl)

lemma NaturalLoop.equiv_apply (ℓ : NaturalLoop) : NaturalLoop.equiv ℓ = ℓ.loop K0 unitN := rfl

lemma NaturalLoop.equiv_symm_loop (ℓ₀ : UniformLoop) (T : KanComplex) (x : Pointing T) :
    (NaturalLoop.equiv.symm ℓ₀).loop T x = evalLoop ℓ₀ T x := rfl

end Pointed

/-! ### 4. Natural comparison families -/

section Classes

/-- The comparison class between two natural pointed loops at a pointed target `(T, x)`: the
evaluated universal class, read between the loops `ℓ.loop T x` and `ℓ'.loop T x`. -/
def classAt (ℓ ℓ' : NaturalLoop) (T : KanComplex) (x : Pointing T) :
    VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x) :=
  Hom.recast (ℓ.loop_simplex T x).symm (ℓ'.loop_simplex T x).symm
    (evClass T x (NaturalLoop.equiv ℓ) (NaturalLoop.equiv ℓ'))

/-- At the universal pointed target the class is the (unique) universal class. -/
theorem classAt_universal (ℓ ℓ' : NaturalLoop)
    (c : VerticalClasses.Hom K0 (ℓ.loop K0 unitN) (ℓ'.loop K0 unitN)) :
    classAt ℓ ℓ' K0 unitN = c :=
  (universalClass_unique _ _ _).trans (universalClass_unique _ _ c).symm

/-- The comparison class of a natural loop with itself is the identity class everywhere. -/
theorem classAt_self (ℓ : NaturalLoop) (T : KanComplex) (x : Pointing T) :
    classAt ℓ ℓ T x = VerticalClasses.identity T (ℓ.loop T x) := by
  unfold classAt evClass
  rw [← universalClass_unique _ _ (VerticalClasses.identity K0 (NaturalLoop.equiv ℓ)),
    mapHom_identity]
  exact Hom.recast_identity _

/-- Pushing a class along a strict native map, read between the loops at `(T', g ∘ x)`. -/
def pushAt (ℓ ℓ' : NaturalLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T)
    (c : VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x)) :
    VerticalClasses.Hom T' (ℓ.loop T' (g.comp x)) (ℓ'.loop T' (g.comp x)) :=
  Hom.recast (congrArg KanComplex.PathSpace.simplex (ℓ.natural g hg x))
    (congrArg KanComplex.PathSpace.simplex (ℓ'.natural g hg x)) (mapHom g c)

/-- **Naturality, as an equality**: pushing the class at `(T, x)` along a strict native map `g`
gives the class at `(T', g ∘ x)`. -/
theorem classAt_natural (ℓ ℓ' : NaturalLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T) :
    pushAt ℓ ℓ' g hg x (classAt ℓ ℓ' T x) = classAt ℓ ℓ' T' (g.comp x) := by
  unfold pushAt classAt evClass
  generalize universalClass (NaturalLoop.equiv ℓ) (NaturalLoop.equiv ℓ') = c
  induction c using Quotient.ind with
  | _ α =>
    apply congrArg (VerticalClasses.ofPath2 T')
    apply Path2.ext'
    change g.simplex 2 ((ev T x).simplex 2 α.simplex) = (ev T' (g.comp x)).simplex 2 α.simplex
    rw [← ev_natural g hg x _ rfl]
    rfl

/-- **Uniqueness of natural comparison families.** Any family of comparison classes between two
natural pointed loops, at every pointed native Kan complex, commuting with all strict native maps,
is `classAt`. (A single target can have several comparison classes.) -/
theorem natural_family_unique (ℓ ℓ' : NaturalLoop)
    (c : ∀ (T : KanComplex) (x : Pointing T), VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x))
    (hc : ∀ {T T' : KanComplex} (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
      (hg : NativeStrict g T.nativeFill T'.nativeFill) x,
      pushAt ℓ ℓ' g hg x (c T x) = c T' (g.comp x))
    (T : KanComplex) (x : Pointing T) :
    c T x = classAt ℓ ℓ' T x := by
  have h2 : c T ((ev T x).comp unitN) = classAt ℓ ℓ' T ((ev T x).comp unitN) := by
    rw [← hc _ (ev_strict T x) unitN, ← classAt_natural ℓ ℓ' _ (ev_strict T x) unitN,
      classAt_universal ℓ ℓ' (c K0 unitN)]
  exact (fun y (hy : y = x) (h : c T y = classAt ℓ ℓ' T y) => by subst hy; exact h) _
    (ev_comp_unitN T x) h2

end Classes

/-! ### 5. Coherence with vertical composition and inverses -/

section Coherence

theorem universalClass_compose (p q r : UniformLoop) :
    VerticalClasses.compose K0 (universalClass p q) (universalClass q r) = universalClass p r :=
  universalClass_unique _ _ _

theorem universalClass_inverse (p q : UniformLoop) :
    VerticalClasses.inverse K0 (universalClass p q) = universalClass q p :=
  universalClass_unique _ _ _

/-- The evaluated classes compose: `evClass p q ∘ᵥ evClass q r = evClass p r`. -/
theorem evClass_compose (T : KanComplex) (x : Pointing T) (p q r : UniformLoop) :
    VerticalClasses.compose T (evClass T x p q) (evClass T x q r) = evClass T x p r := by
  unfold evClass
  rw [← mapHom_compose _ (ev_strict T x), universalClass_compose]

/-- The evaluated classes invert: `(evClass p q)⁻¹ = evClass q p`. -/
theorem evClass_inverse (T : KanComplex) (x : Pointing T) (p q : UniformLoop) :
    VerticalClasses.inverse T (evClass T x p q) = evClass T x q p := by
  unfold evClass
  rw [← mapHom_inverse _ (ev_strict T x), universalClass_inverse]

/-- **Coherence with vertical composition**: at every pointed target, the natural comparison
classes compose: `classAt ℓ ℓ' ∘ᵥ classAt ℓ' ℓ'' = classAt ℓ ℓ''`. -/
theorem classAt_compose (ℓ ℓ' ℓ'' : NaturalLoop) (T : KanComplex) (x : Pointing T) :
    VerticalClasses.compose T (classAt ℓ ℓ' T x) (classAt ℓ' ℓ'' T x) = classAt ℓ ℓ'' T x := by
  unfold classAt
  exact (Hom.recast_compose _ _ _ _ _).symm.trans
    (congrArg (Hom.recast _ _) (evClass_compose T x _ _ _))

/-- **Coherence with inverses**: at every pointed target, `(classAt ℓ ℓ')⁻¹ = classAt ℓ' ℓ`. -/
theorem classAt_inverse (ℓ ℓ' : NaturalLoop) (T : KanComplex) (x : Pointing T) :
    VerticalClasses.inverse T (classAt ℓ ℓ' T x) = classAt ℓ' ℓ T x := by
  unfold classAt
  exact (Hom.recast_inverse _ _ _).symm.trans
    (congrArg (Hom.recast _ _) (evClass_inverse T x _ _))

/-- The naturality transport along a strict map commutes with vertical composition. -/
theorem pushAt_compose (ℓ ℓ' ℓ'' : NaturalLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T)
    (c : VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x))
    (d : VerticalClasses.Hom T (ℓ'.loop T x) (ℓ''.loop T x)) :
    pushAt ℓ ℓ'' g hg x (VerticalClasses.compose T c d) =
      VerticalClasses.compose T' (pushAt ℓ ℓ' g hg x c) (pushAt ℓ' ℓ'' g hg x d) := by
  unfold pushAt
  rw [mapHom_compose g hg]
  exact Hom.recast_compose _ _ _ _ _

/-- The naturality transport along a strict map commutes with inverses. -/
theorem pushAt_inverse (ℓ ℓ' : NaturalLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T)
    (c : VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x)) :
    pushAt ℓ' ℓ g hg x (VerticalClasses.inverse T c) =
      VerticalClasses.inverse T' (pushAt ℓ ℓ' g hg x c) := by
  unfold pushAt
  rw [mapHom_inverse g hg]
  exact Hom.recast_inverse _ _ _

end Coherence

end FreePoint

end NaturalCoherence

end
