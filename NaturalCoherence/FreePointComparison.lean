import NaturalCoherence.NativeDecoratedFree
import AutomaticCoherence.NativeGeometricPi2Torsor

/-!
# The universal comparison class of two uniform loops on the free chosen Kan complex on `Δ[0]`

This file proves the pointed special case of the comparison problem for the free decorated
chosen Kan complex of `DecoratedFree.lean` / `NativeDecoratedFree.lean`, read natively
(`univKan A`, definitionally `nativeFree A`).

## 1. Prescribed boundaries in the free object of a weakly contractible input

For `A` weakly contractible, `obj A` is a contractible Kan complex (`isContractibleKan_obj`, which
uses the proved anodyne unit `DecoratedFree.anodyne_unit`). So every prescribed native boundary
extends, at **every** vertex, generated vertices included:

* `exists_native_simplex`: compatible native faces `f : Fin (n + 3) → Simplex (n + 1)` are the
  faces of one native `(n + 2)`-simplex; `exists_native_edge`: any two vertices are joined;
* `nonempty_path2`, `nonempty_path3`: for parallel native paths `p q : a ⟶ b` there is a native
  `Path2 p q`, and any two `α β : Path2 p q` are joined by **one exact** native `Path3 α β`
  (not a zigzag);
* `uniqueHom`: the exact-track classes `VerticalClasses.Hom (univKan A) p q` (2-cells modulo one
  exact `Path3`) form a singleton.

## 2. The exact track/`Path3` torsor collapses

The repository's torsor theorem (`NativeGeometricPi2Torsor.lean`) makes `VerticalClasses.Hom K p q`
a free transitive `π₂`-set over the carrier, for **every** native Kan complex `K` and every pair
of parallel paths at **any** base vertex. There, a comparison class is only determined after a
reference class is chosen (`trackRefEquiv`), so in general it depends on that choice. In the
contractible free object this torsor is a singleton, hence:

* `carrierPi2_subsingleton`, `pi2_subsingleton`: `π₂` of the carrier of `univKan A` is trivial
  at every vertex (as a consequence of freeness of the torsor action and uniqueness of classes);
* `trackDiffPi2_eq_one`: every difference class vanishes.

## 3. The point: uniform loops at the generator

`A = Δ[0]`. `gen` is the unit image of the unique input vertex. The construction attaches
generated vertices (fillers of decorated `Λ[1, i]`-horns are edges with new endpoints). That they
differ from `gen` is not proved, and nothing here assumes they are equal to `gen`: every result is
stated for arbitrary vertices, and `exists_path_gen` only joins each vertex to `gen`.
A *uniform loop* is a native loop `p : PathSpace gen gen` of the universal object. A generic
`NativeNatOp Δ[0] Δ[1]` alone does not give a natural pointed loop: by `NativeNatOp.equiv` it is an
edge `Δ[1] ⟶ obj Δ[0]` whose endpoints need not be `gen`. Natural pointed loops (a loop at the base
point of every pointed native Kan complex, natural in strict maps) are `NaturalLoop` in
`NaturalLoopComparison.lean`, and `NaturalLoop.equiv : NaturalLoop ≃ UniformLoop` identifies them
with uniform loops.

* **`universalClass p q`**: for any two uniform loops, the unique comparison class, and
  `universalClass_unique`, `universalClass_eq_ofPath2`.
* **Uniqueness of classes is not uniqueness of witnesses.** `witnesses_joined`: two comparison
  witnesses `α β : Path2 p q` are joined by one exact `Path3`. Nothing claims `α = β`, and
  nothing claims that the `Path3` is unique.

## 4. Natural transport along strict pointed maps

Native maps act on paths, 2-cells, exact 3-cells and classes (`mapPath`, `mapPath2`, `mapPath3`,
`mapHom`, functorial: `mapHom_comp`, `mapHom_id`). Strictness is not needed for this.

A *pointing* of a native Kan complex `T` is a native map `x : ordinaryNative Δ[0] ⟶ T`; its base
point is `basept x`. `ev T x := nativeLift Δ[0] T x` is the unique strict native map sending `gen`
to the base point (`ev_gen`, `ev_unique`).

* `evClass T x p q := mapHom (ev T x) (universalClass p q)`, a class between the evaluated loops;
  `evClass_eq_mapHom_ofPath2`: it is the image of **every** universal witness.
* **`evClass_natural`**: for a strict native map `g : T ⟶ T'` with `g ∘ x = x'` (a strict pointed
  map), `mapHom g (evClass T x p q)` is `evClass T' x' p q` (as a heterogeneous equality, since
  the evaluated loops agree only propositionally: `ev_natural`).
* `evClass_unique_strict`: any strict map out of the universal object sending the generator's
  pointing to `x` produces the same class.
* `evWitnesses_joined`: the evaluated witnesses are joined by one exact `Path3` in `T`.

## Scope

* At an arbitrary base point of an arbitrary native Kan complex the comparison set is a torsor
  and its elements depend on choices; nothing here changes that. Section 3 is the special case of
  loops at the generator of the free object on `Δ[0]` (more generally, of a weakly contractible
  input, section 1), where the torsor is a singleton.
* `evClass T x p q` is a class in `T`, which is in general one of many classes between the
  evaluated loops (the torsor of `T` is not trivial in general). Its distinguished status is
  naturality and independence of the universal witness, not uniqueness in `T`.
* Not proved: that `Path2 p q` has more than one element for some uniform loops (expected, since
  the free construction attaches new cells, but distinctness of attached cells as simplices is an
  open item of section 32).
* All results are for `SSet.{0}` with extras indexed by `ℕ`. No new axioms.
-/

open CategoryTheory Limits Simplicial SSet Opposite
open HigherLambdaModel.Lambda.ExtensionalKan
open scoped Topology

noncomputable section

namespace NaturalCoherence

namespace FreePoint

open NativeDecorated NativeFree DecoratedFree

/-! ### 0. Native maps act on paths, 2-cells, exact 3-cells and classes -/

section MapCells

variable {K L M : KanComplex} (f : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet)

/-- The image of a native path. -/
def mapPath {a b : K.Obj} (p : K.PathSpace a b) :
    L.PathSpace (f.simplex 0 a) (f.simplex 0 b) where
  simplex := f.simplex 1 p.simplex
  source := by rw [← f.face_comm 0 1 (by omega), p.source]
  target := by rw [← f.face_comm 0 0 (by omega), p.target]

lemma mapPath_reflPath_simplex (b : K.Obj) :
    f.simplex 1 (K.reflPath b).simplex = (L.reflPath (f.simplex 0 b)).simplex :=
  f.degen_comm 0 0 (by omega) b

lemma map_reflPath2_simplex {a b : K.Obj} (p : K.PathSpace a b) :
    f.simplex 2 (K.reflPath2 p).simplex = (L.reflPath2 (mapPath f p)).simplex :=
  f.degen_comm 1 1 (by omega) p.simplex

/-- The image of a native 2-cell. -/
def mapPath2 {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    L.Path2 (mapPath f p) (mapPath f q) where
  simplex := f.simplex 2 α.simplex
  face0 := by rw [← f.face_comm 1 0 (by omega), α.face0, mapPath_reflPath_simplex]
  face1 := by rw [← f.face_comm 1 1 (by omega), α.face1]; rfl
  face2 := by rw [← f.face_comm 1 2 (by omega), α.face2]; rfl

/-- The image of an exact native 3-cell. -/
def mapPath3 {a b : K.Obj} {p q : K.PathSpace a b} {α β : K.Path2 p q} (η : K.Path3 α β) :
    L.Path3 (mapPath2 f α) (mapPath2 f β) where
  simplex := f.simplex 3 η.simplex
  face0 := by
    rw [← f.face_comm 2 0 (by omega), η.face0]
    change f.simplex 2 (K.degen 1 1 (K.degen 0 0 b)) = L.degen 1 1 (L.degen 0 0 (f.simplex 0 b))
    rw [f.degen_comm 1 1 (by omega), f.degen_comm 0 0 (by omega)]
  face1 := by rw [← f.face_comm 2 1 (by omega), η.face1]; rfl
  face2 := by rw [← f.face_comm 2 2 (by omega), η.face2]; rfl
  face3 := by rw [← f.face_comm 2 3 (by omega), η.face3, map_reflPath2_simplex]

/-- The image of an exact-track comparison class. -/
def mapHom {a b : K.Obj} {p q : K.PathSpace a b} :
    VerticalClasses.Hom K p q → VerticalClasses.Hom L (mapPath f p) (mapPath f q) :=
  @Quotient.lift _ _ (VerticalClasses.relationSetoid K p q)
    (fun α => VerticalClasses.ofPath2 L (mapPath2 f α))
    (fun _ _ ⟨η⟩ => (VerticalClasses.equal_iff_path3 _ _ _).2 ⟨mapPath3 f η⟩)

@[simp] lemma mapHom_ofPath2 {a b : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) :
    mapHom f (VerticalClasses.ofPath2 K α) = VerticalClasses.ofPath2 L (mapPath2 f α) := rfl

/-- Functoriality (the two sides have definitionally equal types). -/
theorem mapHom_comp (g : NativeSimplicialMap L.toSimplicialSet M.toSimplicialSet)
    {a b : K.Obj} {p q : K.PathSpace a b} (c : VerticalClasses.Hom K p q) :
    mapHom g (mapHom f c) = mapHom (g.comp f) c := by
  induction c using Quotient.ind
  rfl

theorem mapHom_id {a b : K.Obj} {p q : K.PathSpace a b} (c : VerticalClasses.Hom K p q) :
    mapHom (NativeSimplicialMap.id K.toSimplicialSet) c = c := by
  induction c using Quotient.ind
  rfl

/-- Equal maps give heterogeneously equal images. -/
theorem mapHom_heq {f f' : NativeSimplicialMap K.toSimplicialSet L.toSimplicialSet} (h : f = f')
    {a b : K.Obj} {p q : K.PathSpace a b} (c : VerticalClasses.Hom K p q) :
    HEq (mapHom f c) (mapHom f' c) := by
  subst h
  rfl

end MapCells

/-! ### 1. Prescribed boundaries in the free object of a weakly contractible input -/

section Boundaries

variable {A : SSet.{0}}

lemma face_eq {n : ℕ} (i : Fin (n + 2)) (s : (univKan A).Simplex (n + 1)) :
    (univKan A).face n i.val s = (obj A).δ i s := by
  change (obj A).map (SimplexCategory.δ (clip (n + 1) i.val)).op s = _
  rw [clip_eq i rfl]
  rfl

variable (A) in
/-- The free object of a weakly contractible input is a contractible Kan complex (anodyne unit). -/
theorem isContractibleKan (hA : WeaklyContractible A) : IsContractibleKan (obj A) :=
  isContractibleKan_obj A hA

/-- **Compatible native faces are the faces of one native simplex** in the free object of a
weakly contractible input. -/
theorem exists_native_simplex (hA : WeaklyContractible A) {n : ℕ}
    (f : Fin (n + 3) → (obj A) _⦋n + 1⦌)
    (hf : ∀ j k : Fin (n + 3), j < k →
      (univKan A).face n (k.val - 1) (f j) = (univKan A).face n j.val (f k)) :
    ∃ s : (obj A) _⦋n + 2⦌, ∀ j : Fin (n + 3), (univKan A).face (n + 1) j.val s = f j := by
  let F : Fin (n + 3) → ((Δ[n + 1] : SSet.{0}) ⟶ obj A) := fun j =>
    SSet.yonedaEquiv.symm (f j)
  have hF : boundary.IsCompatible F := by
    rw [boundary.isCompatible_iff]
    intro j k hjk
    simp only [F]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    have h := hf j k hjk
    have e1 : k.val - 1 = (k.pred (Fin.ne_zero_of_lt hjk)).val := by simp
    have e2 : j.val = (j.castPred (Fin.ne_last_of_lt hjk)).val := by simp
    rw [e1, e2] at h
    exact congrArg _ ((face_eq (k.pred (Fin.ne_zero_of_lt hjk)) (f j)).symm.trans
      (h.trans (face_eq (j.castPred (Fin.ne_last_of_lt hjk)) (f k))))
  obtain ⟨σ, hσ⟩ := (isContractibleKan_iff_forall_extends.1 (isContractibleKan A hA)) (n + 2) hF.desc
  refine ⟨yonedaEquiv σ, fun j => ?_⟩
  refine (face_eq (n := n + 1) j _).trans ?_
  have h := congrArg (fun g => SSet.boundary.ι j ≫ g) hσ
  simp only [SSet.boundary.ι_ι_assoc, boundary.IsCompatible.ι_desc, F] at h
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  exact h

/-- **Any two vertices are joined by a native path**, generated vertices included. -/
theorem exists_native_edge (hA : WeaklyContractible A) (a b : (univKan A).Obj) :
    Nonempty ((univKan A).PathSpace a b) := by
  let F : Fin 2 → ((Δ[0] : SSet.{0}) ⟶ obj A) := ![yonedaEquiv.symm b, yonedaEquiv.symm a]
  have hF : boundary.IsCompatible F := trivial
  obtain ⟨σ, hσ⟩ := (isContractibleKan_iff_forall_extends.1 (isContractibleKan A hA)) 1 hF.desc
  have h : ∀ j : Fin 2, (obj A).δ j (yonedaEquiv σ) = yonedaEquiv (F j) := fun j => by
    have h := congrArg (fun g => SSet.boundary.ι j ≫ g) hσ
    simp only [SSet.boundary.ι_ι_assoc, boundary.IsCompatible.ι_desc] at h
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h
  refine ⟨⟨yonedaEquiv σ, ?_, ?_⟩⟩
  · refine (face_eq (n := 0) 1 _).trans ?_
    rw [h 1]
    exact SSet.yonedaEquiv.apply_symm_apply _
  · refine (face_eq (n := 0) 0 _).trans ?_
    rw [h 0]
    exact SSet.yonedaEquiv.apply_symm_apply _

/-- **Comparison witnesses exist** between any two parallel native paths. -/
theorem nonempty_path2 (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    (p q : (univKan A).PathSpace a b) : Nonempty ((univKan A).Path2 p q) := by
  let K := univKan A
  obtain ⟨s, hs⟩ := exists_native_simplex hA (n := 0)
    ![(K.reflPath b).simplex, q.simplex, p.simplex] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> simp at hjk <;> simp
      · rw [q.target]; exact K.face_degen0_eq b
      · rw [p.target]; exact K.face_degen0_succ b
      · rw [p.source, q.source])
  exact ⟨⟨s, hs 0, hs 1, hs 2⟩⟩

/-- **Any two comparison witnesses are joined by one exact native `Path3`.** -/
theorem nonempty_path3 (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    {p q : (univKan A).PathSpace a b} (α β : (univKan A).Path2 p q) :
    Nonempty ((univKan A).Path3 α β) := by
  let K := univKan A
  obtain ⟨s, hs⟩ := exists_native_simplex hA (n := 1)
    ![(K.reflPath2 (K.reflPath b)).simplex, β.simplex, α.simplex, (K.reflPath2 p).simplex] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> simp at hjk <;> simp
      · rw [(K.reflPath2 (K.reflPath b)).face0, β.face0]
      · rw [(K.reflPath2 (K.reflPath b)).face1, α.face0]
      · rw [(K.reflPath2 (K.reflPath b)).face2, (K.reflPath2 p).face0]
      · rw [β.face1, α.face1]
      · rw [β.face2, (K.reflPath2 p).face1]
      · rw [α.face2, (K.reflPath2 p).face2])
  exact ⟨⟨s, hs 0, hs 1, hs 2, hs 3⟩⟩

/-- **Uniqueness of comparison classes.** Between any two parallel native paths of the free
object of a weakly contractible input (at any vertices, generated or not), there is exactly one
exact-track class. -/
@[reducible] def uniqueHom (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    (p q : (univKan A).PathSpace a b) : Unique (VerticalClasses.Hom (univKan A) p q) where
  default := VerticalClasses.ofPath2 _ (Classical.choice (nonempty_path2 hA p q))
  uniq c := by
    induction c using Quotient.ind with | _ α =>
    exact (VerticalClasses.equal_iff_path3 _ _ _).2 (nonempty_path3 hA _ _)

theorem hom_subsingleton (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    (p q : (univKan A).PathSpace a b) : Subsingleton (VerticalClasses.Hom (univKan A) p q) :=
  (uniqueHom hA p q).instSubsingleton

/-! ### 2. The exact track/`Path3` torsor collapses -/

/-- **`π₂` of the carrier is trivial at every vertex** of the free object of a weakly
contractible input: the torsor action on the (singleton) comparison set is free. -/
theorem carrierPi2_subsingleton (hA : WeaklyContractible A) (a : (univKan A).Obj) :
    Subsingleton ((univKan A).carrierPi2 a) := by
  have hall : ∀ γ : (univKan A).carrierPi2 a, γ = 1 := fun γ =>
    (univKan A).trackSmul_free (p := (univKan A).reflPath a) (q := (univKan A).reflPath a) γ
      (VerticalClasses.identity _ _) (@Subsingleton.elim _ (hom_subsingleton hA _ _) _ _)
  exact ⟨fun γ δ => (hall γ).trans (hall δ).symm⟩

/-- The same with Mathlib's `π₂` of the realization. -/
theorem pi2_subsingleton (hA : WeaklyContractible A) (a : (univKan A).Obj) :
    Subsingleton (π_ 2 _ ((univKan A).toSimplicialSet.realizedVertex a)) := by
  have := carrierPi2_subsingleton hA a
  exact (Pi2Torsor.pi2MulEquiv _).toEquiv.subsingleton

/-- Every difference class of the torsor vanishes. -/
theorem trackDiffPi2_eq_one (hA : WeaklyContractible A) {a b : (univKan A).Obj}
    {p q : (univKan A).PathSpace a b} (y x : VerticalClasses.Hom (univKan A) p q) :
    (univKan A).trackDiffPi2 y x = 1 :=
  @Subsingleton.elim _ (pi2_subsingleton hA a) _ _

end Boundaries

/-! ### 3. The point: uniform loops at the generator -/

/-- The point. -/
abbrev Pt : SSet.{0} := Δ[0]

lemma weaklyContractible_pt : WeaklyContractible Pt := weaklyContractible_stdSimplex_zero

/-- The free chosen Kan complex on `Δ[0]`, read natively (definitionally `nativeFree Δ[0]`). -/
abbrev K0 : KanComplex := univKan Pt

lemma K0_eq_nativeFree : K0 = nativeFree Pt := rfl

/-- The unique input vertex. -/
def pt0 : Pt _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

lemma pt0_eq (v : Pt _⦋0⦌) : v = pt0 :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

/-- **The generator**: the unit image of the input vertex. -/
def gen : K0.Obj := (DecoratedFree.unit Pt).app _ pt0

/-- Uniform loops: native loops at the generator of the universal object. -/
abbrev UniformLoop : Type := K0.PathSpace gen gen

/-- Every vertex, generated or not, is joined to the generator. -/
theorem exists_path_gen (v : K0.Obj) : Nonempty (K0.PathSpace gen v) :=
  exists_native_edge weaklyContractible_pt gen v

instance (p q : UniformLoop) : Unique (VerticalClasses.Hom K0 p q) :=
  uniqueHom weaklyContractible_pt p q

/-- **The universal comparison class** of two uniform loops. -/
def universalClass (p q : UniformLoop) : VerticalClasses.Hom K0 p q := default

/-- **Uniqueness of the universal comparison class.** -/
theorem universalClass_unique (p q : UniformLoop) (c : VerticalClasses.Hom K0 p q) :
    c = universalClass p q :=
  Unique.eq_default c

/-- The universal class is the class of **every** comparison witness. -/
theorem universalClass_eq_ofPath2 {p q : UniformLoop} (α : K0.Path2 p q) :
    universalClass p q = VerticalClasses.ofPath2 K0 α :=
  (universalClass_unique p q _).symm

/-- Comparison witnesses exist. -/
theorem exists_witness (p q : UniformLoop) : Nonempty (K0.Path2 p q) :=
  nonempty_path2 weaklyContractible_pt p q

/-- **Classes versus witnesses.** Two comparison witnesses need not be equal; they are joined by
one exact `Path3` (which need not be unique either). -/
theorem witnesses_joined {p q : UniformLoop} (α β : K0.Path2 p q) : Nonempty (K0.Path3 α β) :=
  nonempty_path3 weaklyContractible_pt α β

/-- `π₂` of the carrier of `K0` at the generator is trivial (from the torsor). -/
theorem pi2_gen_subsingleton : Subsingleton (π_ 2 _ (K0.toSimplicialSet.realizedVertex gen)) :=
  pi2_subsingleton weaklyContractible_pt gen

/-! ### 4. Natural transport along strict pointed maps -/

/-- A pointing of a native Kan complex: a native map from the native point. -/
abbrev Pointing (T : KanComplex) : Type :=
  NativeSimplicialMap (ordinaryNative Pt) T.toSimplicialSet

/-- The base point of a pointing. -/
def basept {T : KanComplex} (x : Pointing T) : T.Obj := x.simplex 0 pt0

/-- The evaluation at a pointed native Kan complex: the strict native extension. -/
def ev (T : KanComplex) (x : Pointing T) :
    NativeSimplicialMap K0.toSimplicialSet T.toSimplicialSet :=
  nativeLift Pt T x

theorem ev_strict (T : KanComplex) (x : Pointing T) :
    NativeStrict (ev T x) (freeNativeFill Pt) T.nativeFill :=
  nativeLift_strict T x

/-- The evaluation sends the generator to the base point. -/
theorem ev_gen (T : KanComplex) (x : Pointing T) : (ev T x).simplex 0 gen = basept x :=
  congrArg (fun y : Pointing T => y.simplex 0 pt0) (nativeLift_unit T x)

/-- The evaluation is the unique strict native map extending the pointing. -/
theorem ev_unique (T : KanComplex) (x : Pointing T)
    (h : NativeSimplicialMap K0.toSimplicialSet T.toSimplicialSet)
    (hh : NativeStrict h (freeNativeFill Pt) T.nativeFill)
    (hu : h.comp (ordinaryNativeMap (DecoratedFree.unit Pt)) = x) : h = ev T x :=
  nativeLift_unique T x h hh hu

/-- **Naturality of evaluation** in strict pointed maps. -/
theorem ev_natural {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T) (x' : Pointing T')
    (hx : g.comp x = x') : g.comp (ev T x) = ev T' x' := by
  subst hx
  exact (nativeLift_comp_strict g hg x).symm

/-- A strict pointed map preserves base points. -/
theorem basept_natural {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet) (x : Pointing T)
    (x' : Pointing T') (hx : g.comp x = x') : g.simplex 0 (basept x) = basept x' := by
  subst hx
  rfl

/-- **The evaluated comparison class** between the evaluated loops at a pointed `T`. -/
def evClass (T : KanComplex) (x : Pointing T) (p q : UniformLoop) :
    VerticalClasses.Hom T (mapPath (ev T x) p) (mapPath (ev T x) q) :=
  mapHom (ev T x) (universalClass p q)

/-- The evaluated class is the image of **every** universal witness. -/
theorem evClass_eq_mapHom_ofPath2 (T : KanComplex) (x : Pointing T) {p q : UniformLoop}
    (α : K0.Path2 p q) :
    evClass T x p q = VerticalClasses.ofPath2 T (mapPath2 (ev T x) α) := by
  rw [evClass, universalClass_eq_ofPath2 α, mapHom_ofPath2]

/-- The evaluated witnesses are joined by one exact `Path3` in `T`. -/
theorem evWitnesses_joined (T : KanComplex) (x : Pointing T) {p q : UniformLoop}
    (α β : K0.Path2 p q) : Nonempty (T.Path3 (mapPath2 (ev T x) α) (mapPath2 (ev T x) β)) :=
  (witnesses_joined α β).map (mapPath3 (ev T x))

/-- **Natural transport of the universal comparison class along strict pointed maps.** -/
theorem evClass_natural {T T' : KanComplex}
    (g : NativeSimplicialMap T.toSimplicialSet T'.toSimplicialSet)
    (hg : NativeStrict g T.nativeFill T'.nativeFill) (x : Pointing T) (x' : Pointing T')
    (hx : g.comp x = x') (p q : UniformLoop) :
    HEq (mapHom g (evClass T x p q)) (evClass T' x' p q) := by
  rw [evClass, mapHom_comp]
  exact mapHom_heq (ev_natural g hg x x' hx) _

/-- Any strict map out of the universal object extending the pointing gives the same class. -/
theorem evClass_unique_strict (T : KanComplex) (x : Pointing T)
    (h : NativeSimplicialMap K0.toSimplicialSet T.toSimplicialSet)
    (hh : NativeStrict h (freeNativeFill Pt) T.nativeFill)
    (hu : h.comp (ordinaryNativeMap (DecoratedFree.unit Pt)) = x) (p q : UniformLoop) :
    HEq (mapHom h (universalClass p q)) (evClass T x p q) :=
  mapHom_heq (ev_unique T x h hh hu) _

/-- At the universal pointing, evaluation is the identity and the evaluated class is the
universal class. -/
theorem ev_self : ev K0 (ordinaryNativeMap (DecoratedFree.unit Pt)) = NativeSimplicialMap.id _ :=
  nativeLift_self Pt

end FreePoint

end NaturalCoherence

end
