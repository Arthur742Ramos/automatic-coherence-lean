import NaturalCoherence.NativeDecoratedFree
import NaturalCoherence.BoundaryDesc
import AutomaticCoherence.NativeGeometricPi2Torsor

/-!
# The universal comparison class at the generator of the free decorated Kan complex on `Δ[0]`

`K₀ := univKan Δ[0]` is the native view of the free decorated chosen Kan complex on a point
(`NativeDecoratedFree.lean`), and `gen` is its generator, the unit image of the vertex of `Δ[0]`.
`K₀` has generated vertices besides `gen`; nothing below assumes that its vertices coincide.

## 1. Pushing native paths, 2-cells, 3-cells and comparison classes along native maps

For any native simplicial map `f : K ⟶ L` between native Kan complexes (no strictness needed):
`mapPath`, `mapPath2`, `mapPath3` and `mapClass : VerticalClasses.Hom K p q →
VerticalClasses.Hom L (mapPath f p) (mapPath f q)`, with `mapClass_id`, `mapClass_comp`.
`mapClass_identity`. `Hom.recast` moves a class along equalities of the underlying edges (no
casts of types); `Hom.recast_rfl`, `Hom.recast_recast`, `Hom.recast_identity`.

## 2. Filling boundaries in the native free object

`exists_simplex_of_faces`: in a contractible Kan complex (in the sense of `IsContractibleKan`),
every compatible family of `n + 3` faces is the boundary of an `(n + 2)`-simplex.
`exists_native_simplex` restates it for the native free object `univKan A` of a weakly
contractible `A` (through `isContractibleKan_obj`, i.e. the anodyne unit and weak
contractibility). Hence `nonempty_path2` and `nonempty_path3`: for **any** two parallel native
paths `p q` between **any** two vertices of `univKan A` there is a native `Path2 p q`, and any
two native `Path2 p q` are joined by a native `Path3`.

## 3. Existence and uniqueness of the comparison class at the free object

* **`uniqueHom`**: `VerticalClasses.Hom (univKan A) p q` has exactly one element.
* Through the exact comparison-class torsor theorem (`NativeGeometricPi2Torsor.lean`):
  `carrierPi2_eq_one` and `subsingleton_pi2` (`π₂` of the realization of `univKan A` is trivial
  at every vertex), `trackDiff_eq_one`, `existsUnique_trackSmul_one`.
* **`univComparison`**: for two loops `ℓ ℓ'` at `gen` in `K₀`, the unique comparison class.

## 4. Uniform loops and the natural push to every pointed target

* `pointEquiv T : NativeSimplicialMap (ordinaryNative Δ[0]) T ≃ T.Obj`, `pointEquiv_apply`:
  a native input from `Δ[0]` is exactly a base point, namely `x.simplex 0 pt`. `pointInput T t`
  is the input of the pointed target `(T, t)` (`pointInput_pt`), and `comp_pointInput`: a native
  map `g` carries it to the input of `(T', g t)`.
* `UniformLoop`: a loop at the base point of every pointed native Kan complex `(T, x)`,
  commuting with every strict native map. **`UniformLoop.equiv : UniformLoop ≃
  K₀.PathSpace gen gen`** (Yoneda, through `nativeLift`, `nativeLift_unit`, `nativeLift_self`).
* `classAt ℓ ℓ' T x`: the push of `univComparison` along `nativeLift Δ[0] T x`, read as a class
  in `VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x)`.
  **`classAt_natural`**: it commutes with every strict native map. `classAt_universal`: at the
  universal pointed target it is the universal class. `classAt_self`: a uniform loop compared with
  itself gives the identity class everywhere. **`natural_family_unique`**: `classAt` is the only
  natural family of comparison classes.

The uniqueness at the free object is proved combinatorially (boundary filling in `univKan A`),
so it needs no comparison with the geometric realization. The torsor theorem is used in the
other direction: since the comparison set is a singleton and the `π₂` action on it is free, `π₂`
of the realization is trivial at every vertex.

Uniqueness is claimed only at the free object and for natural families. In an arbitrary target
`T`, the set `VerticalClasses.Hom T p q` is a torsor for `π₂` of the realization of `T`
(`existsUnique_trackSmul`) and need not be a singleton; `classAt` picks the image of the
universal class in it.
-/

open CategoryTheory Limits Simplicial SSet Opposite
open HigherLambdaModel.Lambda.ExtensionalKan
open scoped Topology

noncomputable section

namespace NaturalCoherence

namespace UniversalComparison

open NativeDecorated NativeFree

/-! ### 1. Pushing native cells and comparison classes along native maps -/

section Push

variable {K L M : KanComplex}

lemma reflPath_simplex (a : K.Obj) : (K.reflPath a).simplex = K.degen 0 0 a := rfl

lemma reflPath2_simplex {a b : K.Obj} (p : K.PathSpace a b) :
    (K.reflPath2 p).simplex = K.degen 1 1 p.simplex := rfl

theorem PathSpace.ext' {a b : K.Obj} {p q : K.PathSpace a b} (h : p.simplex = q.simplex) :
    p = q := by
  cases p; cases q; cases h; rfl

theorem Path2.ext' {a b : K.Obj} {p q : K.PathSpace a b} {α β : K.Path2 p q}
    (h : α.simplex = β.simplex) : α = β := by
  cases α; cases β; cases h; rfl

variable (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)

/-- The image of a native path. -/
def mapPath {a b : K.Obj} (p : K.PathSpace a b) : L.PathSpace (f.simplex 0 a) (f.simplex 0 b) where
  simplex := f.simplex 1 p.simplex
  source := by rw [← f.face_comm 0 1 (by omega), p.source]
  target := by rw [← f.face_comm 0 0 (by omega), p.target]

lemma mapPath_simplex {a b : K.Obj} (p : K.PathSpace a b) :
    (mapPath f p).simplex = f.simplex 1 p.simplex := rfl

lemma mapPath_reflPath (a : K.Obj) : mapPath f (K.reflPath a) = L.reflPath (f.simplex 0 a) :=
  PathSpace.ext' (f.degen_comm 0 0 le_rfl a)

lemma map_reflPath2_simplex {a b : K.Obj} (p : K.PathSpace a b) :
    f.simplex 2 (K.reflPath2 p).simplex = (L.reflPath2 (mapPath f p)).simplex :=
  f.degen_comm 1 1 le_rfl p.simplex

/-- The image of a native `2`-cell. -/
def mapPath2 {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    L.Path2 (mapPath f p) (mapPath f q) where
  simplex := f.simplex 2 α.simplex
  face0 := by
    rw [← f.face_comm 1 0 (by omega), α.face0, reflPath_simplex, f.degen_comm 0 0 le_rfl]; rfl
  face1 := by rw [← f.face_comm 1 1 (by omega), α.face1]; rfl
  face2 := by rw [← f.face_comm 1 2 (by omega), α.face2]; rfl

lemma mapPath2_simplex {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    (mapPath2 f α).simplex = f.simplex 2 α.simplex := rfl

/-- The image of a native `3`-cell. -/
def mapPath3 {a b : K.Obj} {p q : K.PathSpace a b} {α β : K.Path2 p q} (η : K.Path3 α β) :
    L.Path3 (mapPath2 f α) (mapPath2 f β) where
  simplex := f.simplex 3 η.simplex
  face0 := by
    rw [← f.face_comm 2 0 (by omega), η.face0, map_reflPath2_simplex, mapPath_reflPath]
  face1 := by rw [← f.face_comm 2 1 (by omega), η.face1]; rfl
  face2 := by rw [← f.face_comm 2 2 (by omega), η.face2]; rfl
  face3 := by rw [← f.face_comm 2 3 (by omega), η.face3, map_reflPath2_simplex]

/-- The image of a comparison class (a class of native `2`-cells modulo native `3`-cells). -/
def mapClass {a b : K.Obj} {p q : K.PathSpace a b} (c : VerticalClasses.Hom K p q) :
    VerticalClasses.Hom L (mapPath f p) (mapPath f q) :=
  Quotient.liftOn c (fun α => VerticalClasses.ofPath2 L (mapPath2 f α))
    (fun _ _ ⟨η⟩ => (VerticalClasses.equal_iff_path3 L _ _).2 ⟨mapPath3 f η⟩)

@[simp] lemma mapClass_ofPath2 {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    mapClass f (VerticalClasses.ofPath2 K α) = VerticalClasses.ofPath2 L (mapPath2 f α) := rfl

theorem mapClass_id {a b : K.Obj} {p q : K.PathSpace a b} (c : VerticalClasses.Hom K p q) :
    mapClass (NativeSimplicialMap.id K.toSimplicialSet) c = c := by
  induction c using Quotient.inductionOn with
  | h α => rfl

theorem mapClass_comp (g : NativeSimplicialMap L.toSimplicialSet M.toSimplicialSet)
    {a b : K.Obj} {p q : K.PathSpace a b} (c : VerticalClasses.Hom K p q) :
    mapClass (g.comp f) c = mapClass g (mapClass f c) := by
  induction c using Quotient.inductionOn with
  | h α => rfl

/-- Pushing preserves the identity class. -/
theorem mapClass_identity {a b : K.Obj} (p : K.PathSpace a b) :
    mapClass f (VerticalClasses.identity K p) = VerticalClasses.identity L (mapPath f p) := by
  exact congrArg (VerticalClasses.ofPath2 L)
    (Path2.ext' (α := mapPath2 f (K.reflPath2 p)) (β := L.reflPath2 (mapPath f p))
      (map_reflPath2_simplex f p))

end Push

/-! #### Moving a class along equalities of edges -/

section Recast

variable {K : KanComplex} {a b a' b' : K.Obj}
  {p q : K.PathSpace a b} {p' q' : K.PathSpace a' b'}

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
  face3 := by rw [η.face3, reflPath2_simplex, reflPath2_simplex, hp]

/-- A comparison class, read with other names for its boundary edges. -/
def Hom.recast (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex)
    (c : VerticalClasses.Hom K p q) : VerticalClasses.Hom K p' q' :=
  Quotient.liftOn c (fun α => VerticalClasses.ofPath2 K (Path2.recast hp hq α))
    (fun _ _ ⟨η⟩ => (VerticalClasses.equal_iff_path3 K _ _).2 ⟨Path3.recast hp hq η⟩)

@[simp] lemma Hom.recast_ofPath2 (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex)
    (α : K.Path2 p q) :
    Hom.recast hp hq (VerticalClasses.ofPath2 K α) = VerticalClasses.ofPath2 K (Path2.recast hp hq α) :=
  rfl

theorem Hom.recast_rfl (c : VerticalClasses.Hom K p q) : Hom.recast rfl rfl c = c := by
  induction c using Quotient.inductionOn with
  | h α => rfl

theorem Hom.recast_recast {a'' b'' : K.Obj} {p'' q'' : K.PathSpace a'' b''}
    (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex)
    (hp' : p'.simplex = p''.simplex) (hq' : q'.simplex = q''.simplex)
    (c : VerticalClasses.Hom K p q) :
    Hom.recast hp' hq' (Hom.recast hp hq c) = Hom.recast (hp.trans hp') (hq.trans hq') c := by
  induction c using Quotient.inductionOn with
  | h α => rfl

theorem Hom.recast_identity (hp : p.simplex = p'.simplex) :
    Hom.recast hp hp (VerticalClasses.identity K p) = VerticalClasses.identity K p' := by
  refine congrArg (VerticalClasses.ofPath2 K) (Path2.ext' ?_)
  change K.degen 1 1 p.simplex = K.degen 1 1 p'.simplex
  rw [hp]

theorem mapClass_recast {L : KanComplex} (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)
    (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex) (c : VerticalClasses.Hom K p q) :
    mapClass f (Hom.recast hp hq c) =
      Hom.recast (congrArg (f.simplex 1) hp) (congrArg (f.simplex 1) hq) (mapClass f c) := by
  induction c using Quotient.inductionOn with
  | h α => rfl

end Recast

/-! ### 2. Filling boundaries in the native free object -/

section Filling

/-- In a contractible Kan complex, every compatible family of `n + 3` faces bounds an
`(n + 2)`-simplex. -/
theorem exists_simplex_of_faces {X : SSet.{0}} (hX : IsContractibleKan X) {n : ℕ}
    (y : Fin (n + 3) → X _⦋n + 1⦌)
    (hy : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (y j) = X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (y k)) :
    ∃ σ : X _⦋n + 2⦌, ∀ j, X.δ j σ = y j := by
  let F : Fin (n + 3) → ((Δ[n + 1] : SSet.{0}) ⟶ X) := fun j => yonedaEquiv.symm (y j)
  have hF : boundary.IsCompatible F := by
    intro j k hjk
    simp only [F, stdSimplex.δ_comp_yonedaEquiv_symm]
    rw [hy j k hjk]
  obtain ⟨σ, hσ⟩ := (isContractibleKan_iff_forall_extends.1 hX) (n + 2) hF.desc
  refine ⟨yonedaEquiv σ, fun j => ?_⟩
  have hface : stdSimplex.δ j ≫ σ = F j := by
    rw [← boundary.ι_ι, Category.assoc, hσ, hF.ι_desc]
  have hδ : yonedaEquiv (stdSimplex.δ j ≫ σ) = X.δ j (yonedaEquiv σ) := by
    conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  rw [← hδ, hface, Equiv.apply_symm_apply]

variable {A : SSet.{0}}

/-- **Boundary filling in the native free object**, in native face indices. -/
theorem exists_native_simplex (hA : WeaklyContractible A) {n : ℕ}
    (y : Fin (n + 3) → (univKan A).Simplex (n + 1))
    (hy : ∀ (j k : Fin (n + 3)), j < k →
      (univKan A).face n (k.val - 1) (y j) = (univKan A).face n j.val (y k)) :
    ∃ σ : (univKan A).Simplex (n + 2), ∀ j : Fin (n + 3), (univKan A).face (n + 1) j.val σ = y j := by
  obtain ⟨σ, hσ⟩ := exists_simplex_of_faces (isContractibleKan_obj A hA) y (by
    intro j k hjk
    have h := hy j k hjk
    rw [show k.val - 1 = (k.pred (Fin.ne_zero_of_lt hjk)).val by simp,
      show j.val = (j.castPred (Fin.ne_last_of_lt hjk)).val by simp] at h
    exact (ordinaryNative_face _ n _ (y j)).symm.trans (h.trans (ordinaryNative_face _ n _ (y k))))
  exact ⟨σ, fun j => (ordinaryNative_face _ _ j σ).trans (hσ j)⟩

/-- **Existence of comparison 2-cells**: any two parallel native paths, between any two
vertices (generated or not) of the native free object on a weakly contractible input, are
joined by a native `Path2`. -/
theorem nonempty_path2 (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    (p q : (univKan A).PathSpace a b) : Nonempty ((univKan A).Path2 p q) := by
  let K := univKan A
  obtain ⟨σ, hσ⟩ := exists_native_simplex hA (n := 0)
    ![(K.reflPath b).simplex, q.simplex, p.simplex] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> simp at hjk <;> simp
      · rw [(K.reflPath b).target, q.target]
      · rw [(K.reflPath b).source, p.target]
      · rw [q.source, p.source])
  exact ⟨⟨σ, hσ 0, hσ 1, hσ 2⟩⟩

/-- **Uniqueness up to 3-cells**: any two native `Path2 p q` in the native free object on a weakly
contractible input are joined by a native `Path3`. -/
theorem nonempty_path3 (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    {p q : (univKan A).PathSpace a b} (α β : (univKan A).Path2 p q) :
    Nonempty ((univKan A).Path3 α β) := by
  let K := univKan A
  obtain ⟨σ, hσ⟩ := exists_native_simplex hA (n := 1)
    ![(K.reflPath2 (K.reflPath b)).simplex, β.simplex, α.simplex, (K.reflPath2 p).simplex] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> simp at hjk <;> simp
      · rw [(K.reflPath2 (K.reflPath b)).face0, β.face0]
      · rw [(K.reflPath2 (K.reflPath b)).face1, α.face0]
      · rw [(K.reflPath2 (K.reflPath b)).face2, (K.reflPath2 p).face0]
      · rw [β.face1, α.face1]
      · rw [β.face2, (K.reflPath2 p).face1]
      · rw [α.face2, (K.reflPath2 p).face2])
  exact ⟨⟨σ, hσ 0, hσ 1, hσ 2, hσ 3⟩⟩

end Filling

/-! ### 3. Existence and uniqueness of the comparison class at the free object -/

section Unique

variable {A : SSet.{0}}

set_option warn.classDefReducibility false in
/-- **The comparison class at the free object exists and is unique**: for a weakly contractible
input `A` and any parallel native paths `p q` in `univKan A`, there is exactly one comparison
class `p ⇒ q`. -/
def uniqueHom (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    (p q : (univKan A).PathSpace a b) : Unique (VerticalClasses.Hom (univKan A) p q) where
  default := VerticalClasses.ofPath2 _ (nonempty_path2 hA p q).some
  uniq c := by
    induction c using Quotient.inductionOn with
    | h α => exact (VerticalClasses.equal_iff_path3 _ _ _).2 (nonempty_path3 hA _ _)

theorem subsingleton_hom (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    (p q : (univKan A).PathSpace a b) : Subsingleton (VerticalClasses.Hom (univKan A) p q) :=
  (uniqueHom hA p q).instSubsingleton

theorem existsUnique_hom (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    (p q : (univKan A).PathSpace a b) : ∃! _ : VerticalClasses.Hom (univKan A) p q, True :=
  ⟨(uniqueHom hA p q).default, trivial, fun c _ => (uniqueHom hA p q).uniq c⟩

/-- **Through the torsor theorem**: `π₂` of the realization of `univKan A` at any vertex acts
freely on the one-point comparison set `refl ⇒ refl`, so it is trivial. -/
theorem carrierPi2_eq_one (hA : WeaklyContractible A) {a : (univKan A).Obj}
    (γ : (univKan A).carrierPi2 a) : γ = 1 := by
  have : Subsingleton (VerticalClasses.Hom (univKan A) ((univKan A).reflPath a)
      ((univKan A).reflPath a)) :=
    subsingleton_hom hA _ _
  exact (univKan A).trackSmul_free γ (VerticalClasses.identity (univKan A) ((univKan A).reflPath a))
    (Subsingleton.elim _ _)

/-- Mathlib's `π₂` of the realization of `univKan A` is trivial at every vertex. -/
theorem subsingleton_pi2 (hA : WeaklyContractible A) (a : (univKan A).Obj) :
    Subsingleton (π_ 2 _ ((univKan A).toSimplicialSet.realizedVertex a)) := by
  refine ⟨fun g h => (Pi2Torsor.pi2MulEquiv _).injective ?_⟩
  rw [carrierPi2_eq_one hA (Pi2Torsor.pi2MulEquiv _ g), carrierPi2_eq_one hA (Pi2Torsor.pi2MulEquiv _ h)]

/-- The difference class of any two comparison classes at the free object is trivial. -/
theorem trackDiff_eq_one (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    {p q : (univKan A).PathSpace a b} (y x : VerticalClasses.Hom (univKan A) p q) :
    (univKan A).trackDiff y x = 1 :=
  carrierPi2_eq_one hA _

/-- The torsor statement at the free object: the unique element of `π₂` carrying a comparison
class to another is the identity. -/
theorem existsUnique_trackSmul_one (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    {p q : (univKan A).PathSpace a b} (x y : VerticalClasses.Hom (univKan A) p q) :
    ∃! γ : (univKan A).carrierPi2 a, (univKan A).trackSmul γ x = y ∧ γ = 1 := by
  obtain ⟨γ, hγ, hu⟩ := (univKan A).existsUnique_trackSmul x y
  exact ⟨γ, ⟨hγ, carrierPi2_eq_one hA γ⟩, fun δ hδ => hu δ hδ.1⟩

end Unique

/-! #### The free object on a point and its generator -/

/-- The vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

lemma eq_pt (v : (Δ[0] : SSet.{0}) _⦋0⦌) : v = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

/-- The native free decorated chosen Kan complex on a point. -/
abbrev K₀ : KanComplex := univKan (Δ[0] : SSet.{0})

/-- The universal native input (the native unit). -/
abbrev unitN : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) K₀.toSimplicialSet :=
  ordinaryNativeMap (DecoratedFree.unit (Δ[0] : SSet.{0}))

/-- The generator of `K₀`: the unit image of the vertex of `Δ[0]`. -/
abbrev gen : K₀.Obj := unitN.simplex 0 pt

lemma gen_eq : gen = (DecoratedFree.unit (Δ[0] : SSet.{0})).app _ pt := rfl

theorem weaklyContractible_pt : WeaklyContractible (Δ[0] : SSet.{0}) :=
  weaklyContractible_stdSimplex_zero

set_option warn.classDefReducibility false in
/-- **The special universal comparison class**: for any two loops `ℓ ℓ'` at the generator of the
free decorated Kan complex on `Δ[0]`, there is exactly one comparison class `ℓ ⇒ ℓ'`. -/
def univComparison (ℓ ℓ' : K₀.PathSpace gen gen) : Unique (VerticalClasses.Hom K₀ ℓ ℓ') :=
  uniqueHom weaklyContractible_pt ℓ ℓ'

/-- `π₂` of the realization of `K₀` at the generator is trivial (through the torsor theorem). -/
theorem carrierPi2_gen_eq_one (γ : K₀.carrierPi2 gen) : γ = 1 :=
  carrierPi2_eq_one weaklyContractible_pt γ

/-! ### 4. Uniform loops and the natural push to every pointed target -/

section Pointed

/-- A native input from `Δ[0]` is exactly a base point. -/
def pointEquiv (T : KanComplex) :
    NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet ≃ T.Obj :=
  (fromOrdinaryNative _ _).trans (yonedaEquiv.trans (T.toSimplicialSet.ordinaryDegree 0))

theorem pointEquiv_apply (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    pointEquiv T x = x.simplex 0 pt := by
  change T.toSimplicialSet.ordinaryDegree 0 (yonedaEquiv (fromOrdinaryNative _ _ x)) = _
  rw [fromOrdinaryNative_apply, yonedaEquiv_comp, NativeSimplicialMap.ordinary_degree]
  congr 1
  exact eq_pt _

/-- The native input of a pointed target `(T, t)`; its base point is `t`. -/
abbrev pointInput (T : KanComplex) (t : T.Obj) :
    NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet :=
  (pointEquiv T).symm t

theorem pointInput_pt (T : KanComplex) (t : T.Obj) : (pointInput T t).simplex 0 pt = t := by
  rw [← pointEquiv_apply, Equiv.apply_symm_apply]

/-- A strict native map of pointed targets carries the input of `(T, t)` to the input of
`(T', g t)`. -/
theorem comp_pointInput {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet) (t : T.Obj) :
    g.comp (pointInput T t) = pointInput T' (g.simplex 0 t) := by
  apply (pointEquiv T').injective
  rw [pointEquiv_apply, Equiv.apply_symm_apply]
  exact congrArg (g.simplex 0) (pointInput_pt T t)

/-- A **uniform loop**: a loop at the base point of every pointed native Kan complex, commuting
with every strict native map. -/
structure UniformLoop : Type 1 where
  loop : ∀ (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet),
    T.PathSpace (x.simplex 0 pt) (x.simplex 0 pt)
  natural : ∀ {T T' : KanComplex} (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet),
    NativeStrict g T.nativeFill T'.nativeFill →
    ∀ x, mapPath g (loop T x) = loop T' (g.comp x)

theorem UniformLoop.ext {ℓ ℓ' : UniformLoop} (h : ℓ.loop = ℓ'.loop) : ℓ = ℓ' := by
  cases ℓ; cases ℓ'; cases h; rfl

/-- The base point of the native extension of `x` at the generator is the base point of `x`. -/
lemma nativeLift_gen (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    (nativeLift _ T x).simplex 0 gen = x.simplex 0 pt := by
  have h := congrArg (fun y : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0}))
    T.toSimplicialSet => y.simplex 0 pt) (nativeLift_unit T x)
  dsimp only [NativeSimplicialMap.comp] at h
  exact h

/-- A native path, read with other names for its endpoints. -/
def recastPath {T : KanComplex} {a b a' b' : T.Obj} (p : T.PathSpace a b) (ha : a = a')
    (hb : b = b') : T.PathSpace a' b' :=
  ⟨p.simplex, p.source.trans ha, p.target.trans hb⟩

/-- The evaluation of a loop at the generator in a pointed target. -/
def evalLoop (ℓ : K₀.PathSpace gen gen) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    T.PathSpace (x.simplex 0 pt) (x.simplex 0 pt) :=
  recastPath (mapPath (nativeLift _ T x) ℓ) (nativeLift_gen T x) (nativeLift_gen T x)

lemma evalLoop_simplex (ℓ : K₀.PathSpace gen gen) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    (evalLoop ℓ T x).simplex = (nativeLift _ T x).simplex 1 ℓ.simplex := rfl

lemma loop_simplex_congr (ℓ : UniformLoop) (T : KanComplex)
    {x y : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet} (h : y = x) :
    (ℓ.loop T y).simplex = (ℓ.loop T x).simplex := by
  subst h; rfl

/-- The universal pointed target `(K₀, unitN)` recovers every uniform loop from its loop at the
generator. -/
theorem UniformLoop.loop_simplex (ℓ : UniformLoop) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    (ℓ.loop T x).simplex = (nativeLift _ T x).simplex 1 (ℓ.loop K₀ unitN).simplex := by
  have h := congrArg KanComplex.PathSpace.simplex
    (ℓ.natural (nativeLift _ T x) (nativeLift_strict T x) unitN)
  exact (loop_simplex_congr ℓ T (nativeLift_unit T x)).symm.trans h.symm

/-- **Uniform loops are the loops at the generator** (Yoneda). -/
def UniformLoop.equiv : UniformLoop ≃ K₀.PathSpace gen gen where
  toFun ℓ := ℓ.loop K₀ unitN
  invFun ℓ₀ :=
    { loop := evalLoop ℓ₀
      natural := fun g hg x => PathSpace.ext' (by
        change g.simplex 1 ((nativeLift _ _ x).simplex 1 ℓ₀.simplex) =
          (nativeLift _ _ (g.comp x)).simplex 1 ℓ₀.simplex
        rw [nativeLift_comp_strict g hg]; rfl) }
  left_inv ℓ := UniformLoop.ext (funext fun T => funext fun x =>
    PathSpace.ext' (ℓ.loop_simplex T x).symm)
  right_inv ℓ₀ := PathSpace.ext' (by
    change (nativeLift _ K₀ unitN).simplex 1 ℓ₀.simplex = ℓ₀.simplex
    rw [nativeLift_self]; rfl)

lemma UniformLoop.equiv_apply (ℓ : UniformLoop) : UniformLoop.equiv ℓ = ℓ.loop K₀ unitN := rfl

/-- The comparison class between two uniform loops at a pointed target `(T, x)`: the push of the
universal class along the native strict extension of `x`. -/
def classAt (ℓ ℓ' : UniformLoop) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x) :=
  Hom.recast (ℓ.loop_simplex T x).symm (ℓ'.loop_simplex T x).symm
    (mapClass (nativeLift _ T x) (univComparison (ℓ.loop K₀ unitN) (ℓ'.loop K₀ unitN)).default)

/-- At the universal pointed target the class is the universal class. -/
theorem classAt_universal (ℓ ℓ' : UniformLoop) (c : VerticalClasses.Hom K₀ (ℓ.loop K₀ unitN) (ℓ'.loop K₀ unitN)) :
    classAt ℓ ℓ' K₀ unitN = c :=
  (univComparison _ _).uniq _ |>.trans ((univComparison _ _).uniq c).symm

/-- The comparison class of a uniform loop with itself is the identity class, at every pointed
target. -/
theorem classAt_self (ℓ : UniformLoop) (T : KanComplex)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    classAt ℓ ℓ T x = VerticalClasses.identity T (ℓ.loop T x) := by
  unfold classAt
  rw [(univComparison (ℓ.loop K₀ unitN) (ℓ.loop K₀ unitN)).uniq
      (VerticalClasses.identity K₀ (ℓ.loop K₀ unitN)) |>.symm, mapClass_identity]
  exact Hom.recast_identity _

/-- Pushing along a strict native map, as a class between the pushed loops. -/
def pushAt (ℓ ℓ' : UniformLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet)
    (c : VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x)) :
    VerticalClasses.Hom T' (ℓ.loop T' (g.comp x)) (ℓ'.loop T' (g.comp x)) :=
  Hom.recast (congrArg KanComplex.PathSpace.simplex (ℓ.natural g hg x))
    (congrArg KanComplex.PathSpace.simplex (ℓ'.natural g hg x)) (mapClass g c)

/-- **Naturality**: the comparison class at `(T', g ∘ x)` is the push along a strict native map
`g` of the comparison class at `(T, x)`. -/
theorem classAt_natural (ℓ ℓ' : UniformLoop) {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill)
    (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    pushAt ℓ ℓ' g hg x (classAt ℓ ℓ' T x) = classAt ℓ ℓ' T' (g.comp x) := by
  unfold pushAt classAt
  generalize (univComparison (ℓ.loop K₀ unitN) (ℓ'.loop K₀ unitN)).default = c
  induction c using Quotient.inductionOn with
  | h α =>
    apply congrArg (VerticalClasses.ofPath2 T')
    apply Path2.ext'
    change g.simplex 2 ((nativeLift _ T x).simplex 2 α.simplex) =
      (nativeLift _ T' (g.comp x)).simplex 2 α.simplex
    rw [nativeLift_comp_strict g hg]; rfl

/-- **Uniqueness of natural comparison families.** Any family of comparison classes between two
uniform loops, at every pointed native Kan complex, that commutes with all strict native maps, is
the family `classAt`. (This is uniqueness of the *natural* family; a single target `T` can have
several comparison classes.) -/
theorem natural_family_unique (ℓ ℓ' : UniformLoop)
    (c : ∀ (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet),
      VerticalClasses.Hom T (ℓ.loop T x) (ℓ'.loop T x))
    (hc : ∀ {T T' : KanComplex} (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
      (hg : NativeStrict g T.nativeFill T'.nativeFill) x,
      pushAt ℓ ℓ' g hg x (c T x) = c T' (g.comp x))
    (T : KanComplex) (x : NativeSimplicialMap (ordinaryNative (Δ[0] : SSet.{0})) T.toSimplicialSet) :
    c T x = classAt ℓ ℓ' T x := by
  have h2 : c T ((nativeLift _ T x).comp unitN) = classAt ℓ ℓ' T ((nativeLift _ T x).comp unitN) := by
    rw [← hc _ (nativeLift_strict T x) unitN, ← classAt_natural ℓ ℓ' _ (nativeLift_strict T x) unitN,
      classAt_universal ℓ ℓ' (c K₀ unitN)]
  exact (fun y (hy : y = x) (h : c T y = classAt ℓ ℓ' T y) => by subst hy; exact h) _
    (nativeLift_unit T x) h2

end Pointed

end UniversalComparison

end NaturalCoherence

end
