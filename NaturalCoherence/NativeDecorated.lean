import NaturalCoherence.DecoratedHorn
import AutomaticCoherence.NativeOrdinaryKan
import AutomaticCoherence.NativeOrdinaryMap

/-!
# Native chosen fillers are decorated chosen fillers

The repository's native Kan interface (`HigherLambdaModel.Lambda.ExtensionalKan`) states horns
as `Horn S n missing`, whose `facet` field is a function on **all** natural numbers `i ≠ missing`.
Only the facets with `i ≤ n + 1` are constrained (by `compatibility`) and only they are checked
by `fill_spec`. The values at `i = n + 2 + j` (`j : ℕ`) are extra arguments: they are
unconstrained, yet a native chosen filler `fill : Horn S n missing → S.Simplex (n + 1)` may
depend on them.

This file makes that precise, for an arbitrary native simplicial set `S` and its exact ordinary
Mathlib simplicial set `S.ordinary`:

* `nativeHornEquiv`: a native horn is exactly an ordinary horn `Λ[n+1,k] ⟶ S.ordinary`
  together with countably many extra `n`-simplices `ℕ → S.Simplex n`;
* `nativeHornDomEquiv`: equivalently, a decorated horn `Decorated.dom n k ℕ ⟶ S.ordinary`
  (ordinary horn coproduct countably many relevant facet inputs);
* `isNativeFiller_iff`, `nativeFillerEquiv`: **exact extension in the native interface**.
  Native fillers of a native horn are in bijection with extensions of the corresponding
  decorated horn along the decorated horn inclusion `Decorated.hornι n k ℕ`, which is a
  monomorphism and an anodyne extension (`Decorated.anodyne_hornι`);
* `fillEquiv`: **strict data bridge**. Native filler functions on `S` correspond exactly to
  decorated filler functions on `S.ordinary`, i.e. to functions choosing a filler for every
  ordinary horn *and* every countable family of extras;
* `strict_iff`: a native simplicial map preserves native chosen fillers iff its ordinary map
  preserves the corresponding decorated chosen fillers.

No new axioms are used; the extras are never assumed finitely supported.
-/

open CategoryTheory Limits Simplicial SSet Opposite
open HigherLambdaModel.Lambda.ExtensionalKan

namespace NaturalCoherence

namespace NativeDecorated

/-! ### Native horns -/

theorem horn_ext {S : SimplicialSet} {n m : ℕ} {H H' : Horn S n m}
    (h : ∀ i (hi : i ≠ m), H.facet i hi = H'.facet i hi) : H = H' := by
  obtain ⟨l, f, c⟩ := H
  obtain ⟨l', f', c'⟩ := H'
  have : f = f' := funext fun i => funext fun hi => h i hi
  subst this
  rfl

theorem facet_congr {S : SimplicialSet} {n m : ℕ} (H : Horn S n m) {i i' : ℕ} (h : i = i')
    (hi : i ≠ m) (hi' : i' ≠ m) : H.facet i hi = H.facet i' hi' := by
  subst h; rfl

variable {S : SimplicialSet} {n : ℕ} {k : Fin (n + 2)}

lemma app_face {X : SSet.{0}} (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ X) (j : Fin (n + 2)) (hj : j ≠ k) :
    φ.app _ (SSet.horn.face k j hj) = SSet.yonedaEquiv (SSet.horn.ι k j hj ≫ φ) := by
  rw [yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι]

/-- The in-range facet `j` of an ordinary horn of `S.ordinary`, read natively. -/
noncomputable def ordFacet (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary) (j : Fin (n + 2))
    (hj : j ≠ k) : S.Simplex n :=
  S.ordinaryDegree n (φ.app _ (SSet.horn.face k j hj))

lemma ordFacet_congr (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary) {j j' : Fin (n + 2)}
    (h : j = j') (hj : j ≠ k) (hj' : j' ≠ k) : ordFacet φ j hj = ordFacet φ j' hj' := by
  subst h; rfl

private theorem horn_face_compat {n : ℕ} (k : Fin (n + 3)) (i j : Fin (n + 2)) (h : i ≤ j)
    (hi : i.castSucc ≠ k) (hj : j.succ ≠ k) :
    (Λ[n + 2, k] : SSet.{0}).map (SimplexCategory.δ i).op (SSet.horn.face k j.succ hj) =
      (Λ[n + 2, k] : SSet.{0}).map (SimplexCategory.δ j).op (SSet.horn.face k i.castSucc hi) := by
  apply Subtype.ext
  change ULift.up (SimplexCategory.δ i ≫ SimplexCategory.δ j.succ) =
    ULift.up (SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc)
  exact congrArg ULift.up (SimplexCategory.δ_comp_δ h)

/-- The native horn with ordinary part `φ` and extra facets `e` (facet `n + 2 + j` is `e j`). -/
noncomputable def toNativeHorn (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary)
    (e : ℕ → S.Simplex n) : Horn S n k.val where
  missing_le := by have := k.isLt; omega
  facet i hi := if h : i ≤ n + 1 then ordFacet φ ⟨i, by omega⟩ (fun eq => hi (congrArg Fin.val eq))
    else e (i - (n + 2))
  compatibility := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j hi hj nik njk hij
      dsimp only
      rw [dite_eq_left hj, dite_eq_left hi]
      let u : Fin (n + 2) := ⟨i, by omega⟩
      let v : Fin (n + 2) := ⟨j - 1, by omega⟩
      have hu' : u.castSucc ≠ k := fun e => nik (congrArg Fin.val e)
      have hv' : v.succ ≠ k := fun e => njk (by rw [← e]; simp [v]; omega)
      rw [ordFacet_congr φ (show (⟨j, _⟩ : Fin (n + 3)) = v.succ from Fin.ext (by simp [v]; omega))
        _ hv', ordFacet_congr φ (show (⟨i, _⟩ : Fin (n + 3)) = u.castSucc from rfl) _ hu']
      change S.face n u.val (S.ordinaryDegree (n + 1) (φ.app _ (SSet.horn.face k v.succ hv'))) =
        S.face n v.val (S.ordinaryDegree (n + 1) (φ.app _ (SSet.horn.face k u.castSucc hu')))
      rw [← S.ordinary_face, ← S.ordinary_face]
      apply congrArg (S.ordinaryDegree n)
      rw [← FunctorToTypes.naturality _ _ φ, ← FunctorToTypes.naturality _ _ φ]
      apply congrArg (φ.app _)
      exact horn_face_compat k u v (by change i ≤ j - 1; omega) hu' hv'

lemma toNativeHorn_facet_lt (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary) (e : ℕ → S.Simplex n)
    (j : Fin (n + 2)) (hj : j ≠ k) :
    (toNativeHorn φ e).facet j.val (fun h => hj (Fin.ext h)) = ordFacet φ j hj := by
  change (if h : j.val ≤ n + 1 then _ else _) = _
  rw [dite_eq_left (by have := j.isLt; omega)]

lemma toNativeHorn_facet_extra (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary)
    (e : ℕ → S.Simplex n) (j : ℕ) (hj : n + 2 + j ≠ k.val) :
    (toNativeHorn φ e).facet (n + 2 + j) hj = e j := by
  change (if h : n + 2 + j ≤ n + 1 then _ else _) = _
  rw [dite_eq_right (by omega)]
  congr 1; omega

/-- The face family of a native horn, as maps `Δ[n] ⟶ S.ordinary`. -/
noncomputable def family (H : Horn S n k.val) (j : Fin (n + 2)) (hj : j ≠ k) :
    (Δ[n] : SSet.{0}) ⟶ S.ordinary :=
  SSet.yonedaEquiv.symm ((S.ordinaryDegree n).symm (H.facet j.val (fun e => hj (Fin.ext e))))

lemma family_compat (H : Horn S n k.val) : SSet.horn.IsCompatible (family H) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro a b ha hb hab
    simp only [family, stdSimplex.δ_comp_yonedaEquiv_symm]
    apply congrArg SSet.yonedaEquiv.symm
    apply (S.ordinaryDegree n).injective
    change S.ordinaryDegree n (S.ordinary.map (SimplexCategory.δ _).op _) =
      S.ordinaryDegree n (S.ordinary.map (SimplexCategory.δ _).op _)
    rw [S.ordinary_face, S.ordinary_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hc : (∀ {i j : Nat} (_hi : i ≤ n + 2) (_hj : j ≤ n + 2)
        (hmi : i ≠ k.val) (hmj : j ≠ k.val), i < j →
        S.face n i (H.facet j hmj) = S.face n (j - 1) (H.facet i hmi)) := @H.compatibility
    have := hc (i := a.val) (j := b.val) (by have := a.isLt; omega) (by have := b.isLt; omega)
      (fun e => ha (Fin.ext e)) (fun e => hb (Fin.ext e)) hab
    simp only [Fin.val_pred, Fin.coe_castPred]
    exact this.symm

/-- The ordinary horn part of a native horn. -/
noncomputable def toOrd (H : Horn S n k.val) : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary :=
  (family_compat H).desc

lemma toOrd_app_face (H : Horn S n k.val) (j : Fin (n + 2)) (hj : j ≠ k) :
    (toOrd H).app _ (SSet.horn.face k j hj) =
      (S.ordinaryDegree n).symm (H.facet j.val (fun e => hj (Fin.ext e))) := by
  rw [app_face, toOrd, SSet.horn.IsCompatible.ι_desc, family, Equiv.apply_symm_apply]

lemma ordFacet_toOrd (H : Horn S n k.val) (j : Fin (n + 2)) (hj : j ≠ k) :
    ordFacet (toOrd H) j hj = H.facet j.val (fun e => hj (Fin.ext e)) := by
  rw [ordFacet, toOrd_app_face, Equiv.apply_symm_apply]

/-- The extras of a native horn: the facets at `n + 2 + j`. -/
def extrasOf (H : Horn S n k.val) (j : ℕ) : S.Simplex n :=
  H.facet (n + 2 + j) (by have := k.isLt; omega)

/-- **Native horns are ordinary horns with countably many extras.** -/
noncomputable def nativeHornEquiv (S : SimplicialSet) (n : ℕ) (k : Fin (n + 2)) :
    Horn S n k.val ≃ ((Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary) × (ℕ → S.Simplex n) where
  toFun H := (toOrd H, extrasOf H)
  invFun p := toNativeHorn p.1 p.2
  left_inv H := by
    apply horn_ext
    intro i hi
    by_cases h : i ≤ n + 1
    · have := toNativeHorn_facet_lt (toOrd H) (extrasOf H) ⟨i, by omega⟩
        (fun e => hi (congrArg Fin.val e))
      exact this.trans (ordFacet_toOrd H _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + 2 + j := ⟨i - (n + 2), by omega⟩
      exact toNativeHorn_facet_extra _ _ j hi
  right_inv p := by
    obtain ⟨φ, e⟩ := p
    show (toOrd (toNativeHorn φ e), extrasOf (toNativeHorn φ e)) = (φ, e)
    refine Prod.ext ?_ (funext fun j => toNativeHorn_facet_extra φ e j (by have := k.isLt; omega))
    apply SSet.horn.hom_ext
    intro j hj
    change (toOrd (toNativeHorn φ e)).app _ _ = _
    rw [toOrd_app_face, toNativeHorn_facet_lt, ordFacet, Equiv.symm_apply_apply]

@[simp]
lemma toOrd_toNativeHorn (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary) (e : ℕ → S.Simplex n) :
    toOrd (toNativeHorn φ e) = φ :=
  congrArg Prod.fst ((nativeHornEquiv S n k).apply_symm_apply (φ, e))

@[simp]
lemma extrasOf_toNativeHorn (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary) (e : ℕ → S.Simplex n) :
    extrasOf (toNativeHorn φ e) = e :=
  congrArg Prod.snd ((nativeHornEquiv S n k).apply_symm_apply (φ, e))

@[simp]
lemma toNativeHorn_toOrd (H : Horn S n k.val) : toNativeHorn (toOrd H) (extrasOf H) = H :=
  (nativeHornEquiv S n k).symm_apply_apply H

/-- **Native horns are decorated horns** with countably many extras, as maps out of
`Λ[n+1,k] ⨿ ∐ (_ : ℕ), Δ[n]`. -/
noncomputable def nativeHornDomEquiv (S : SimplicialSet) (n : ℕ) (k : Fin (n + 2)) :
    Horn S n k.val ≃ (Decorated.dom n k ℕ ⟶ S.ordinary) :=
  (nativeHornEquiv S n k).trans
    ((Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.refl ℕ) (S.ordinaryDegree n).symm)).trans
      (Decorated.domEquiv n k ℕ S.ordinary).symm)

@[simp]
lemma inl_nativeHornDomEquiv (H : Horn S n k.val) :
    coprod.inl ≫ nativeHornDomEquiv S n k H = toOrd H := by
  simp [nativeHornDomEquiv]
  rfl

/-! ### Native fillers are extensions along the decorated horn inclusion -/

/-- `σ` is a native filler of `H`: it has the prescribed in-range faces. -/
def IsNativeFiller {m : ℕ} (H : Horn S n m) (σ : S.Simplex (n + 1)) : Prop :=
  ∀ {i : ℕ} (_ : i ≤ n + 1) (hne : i ≠ m), S.face n i σ = H.facet i hne

lemma app_face_simplex (σ : S.Simplex (n + 1)) (j : Fin (n + 2)) (hj : j ≠ k) :
    ((SSet.horn.{0} (n + 1) k).ι ≫ SSet.yonedaEquiv.symm ((S.ordinaryDegree (n + 1)).symm σ)).app _
      (SSet.horn.face k j hj) = (S.ordinaryDegree n).symm (S.face n j.val σ) := by
  rw [app_face, SSet.horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply, Equiv.eq_symm_apply]
  change S.ordinaryDegree n (S.ordinary.map (SimplexCategory.δ j).op _) = _
  rw [S.ordinary_face, Equiv.apply_symm_apply]

/-- A native simplex fills a native horn iff, read as an ordinary simplex, it extends the
ordinary horn part. -/
theorem isNativeFiller_iff (H : Horn S n k.val) (σ : S.Simplex (n + 1)) :
    IsNativeFiller H σ ↔
      (SSet.horn.{0} (n + 1) k).ι ≫ SSet.yonedaEquiv.symm ((S.ordinaryDegree (n + 1)).symm σ) =
        toOrd H := by
  constructor
  · intro hσ
    apply SSet.horn.hom_ext
    intro j hj
    rw [app_face_simplex, toOrd_app_face]
    exact congrArg _ (hσ (by have := j.isLt; omega) _)
  · intro h i hi hne
    have := congrArg (fun φ => φ.app _ (SSet.horn.face k ⟨i, by omega⟩
      (fun e => hne (congrArg Fin.val e)))) h
    simp only [app_face_simplex, toOrd_app_face] at this
    exact (S.ordinaryDegree n).symm.injective this

/-- **Exact extension in the native interface.** The native fillers of a native horn `H` are in
bijection with the extensions, along the decorated horn inclusion
`Λ[n+1,k] ⨿ ∐ℕ Δ[n] ⟶ Δ[n+1] ⨿ ∐ℕ Δ[n]`, of the decorated horn corresponding to `H`. -/
noncomputable def nativeFillerEquiv (H : Horn S n k.val) :
    { σ : S.Simplex (n + 1) // IsNativeFiller H σ } ≃
      { f : Decorated.cod n ℕ ⟶ S.ordinary //
        Decorated.hornι n k ℕ ≫ f = nativeHornDomEquiv S n k H } :=
  (Equiv.subtypeEquiv ((S.ordinaryDegree (n + 1)).symm.trans SSet.yonedaEquiv.symm)
    (fun σ => (isNativeFiller_iff H σ).trans (by
      rw [inl_nativeHornDomEquiv]; rfl))).trans
    (Decorated.extensionEquiv (nativeHornDomEquiv S n k H)).symm

/-! ### The strict data bridge -/

/-- Native chosen fillers on a native simplicial set: exactly the data of
`ExtensionalKan.KanComplex` beyond its simplicial set. -/
structure NativeFill (S : SimplicialSet) where
  fill : ∀ {n missing : ℕ}, Horn S n missing → S.Simplex (n + 1)
  fill_spec : ∀ {n missing : ℕ} (H : Horn S n missing) {i : ℕ} (_ : i ≤ n + 1)
    (hmi : i ≠ missing), S.face n i (fill H) = H.facet i hmi

/-- Decorated chosen fillers on a Mathlib simplicial set: a filler for every ordinary horn and
every countable family of extra simplices of the horn's dimension. -/
structure DecoratedFill (X : SSet.{0}) where
  fill : ∀ {n : ℕ} {i : Fin (n + 2)}, ((Λ[n + 1, i] : SSet.{0}) ⟶ X) → (ℕ → X _⦋n⦌) →
    ((Δ[n + 1] : SSet.{0}) ⟶ X)
  fill_spec : ∀ {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{0}) ⟶ X) (e : ℕ → X _⦋n⦌),
    (SSet.horn.{0} (n + 1) i).ι ≫ fill h e = h

@[ext]
lemma NativeFill.ext' {F G : NativeFill S}
    (h : ∀ {n m : ℕ} (H : Horn S n m), F.fill H = G.fill H) : F = G := by
  obtain ⟨f, _⟩ := F
  obtain ⟨g, _⟩ := G
  have : @f = @g := by
    funext n m H
    exact h H
  subst this
  rfl

@[ext]
lemma DecoratedFill.ext' {X : SSet.{0}} {D D' : DecoratedFill X}
    (h : ∀ {n : ℕ} {i : Fin (n + 2)} (φ : (Λ[n + 1, i] : SSet.{0}) ⟶ X) (e : ℕ → X _⦋n⦌),
      D.fill φ e = D'.fill φ e) : D = D' := by
  obtain ⟨f, _⟩ := D
  obtain ⟨g, _⟩ := D'
  have : @f = @g := by
    funext n i φ e
    exact h φ e
  subst this
  rfl

/-- The native filler data of a native Kan complex. -/
def _root_.HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.nativeFill (K : KanComplex) :
    NativeFill K.toSimplicialSet :=
  ⟨K.fill, K.fill_spec⟩

/-- The native Kan complex with given native filler data. -/
def NativeFill.kan (F : NativeFill S) : KanComplex where
  toSimplicialSet := S
  fill := F.fill
  fill_spec := F.fill_spec

lemma NativeFill.kan_nativeFill (F : NativeFill S) : F.kan.nativeFill = F := rfl

lemma kan_nativeFill (K : KanComplex) : K.nativeFill.kan = K := rfl

/-- Read native fillers as a single simplex of `S.ordinary`. -/
noncomputable def toSimplexMap (σ : S.Simplex (n + 1)) : (Δ[n + 1] : SSet.{0}) ⟶ S.ordinary :=
  SSet.yonedaEquiv.symm ((S.ordinaryDegree (n + 1)).symm σ)

lemma toSimplexMap_injective : Function.Injective (toSimplexMap (S := S) (n := n)) :=
  fun _ _ h => (S.ordinaryDegree (n + 1)).symm.injective (SSet.yonedaEquiv.symm.injective h)

/-- Native fillers as decorated fillers. -/
noncomputable def NativeFill.toDecorated (F : NativeFill S) : DecoratedFill S.ordinary where
  fill {n i} h e := toSimplexMap (F.fill (toNativeHorn h (fun j => S.ordinaryDegree n (e j))))
  fill_spec {n i} h e := by
    have := (isNativeFiller_iff (toNativeHorn h (fun j => S.ordinaryDegree n (e j))) _).1
      (fun hi hne => F.fill_spec _ hi hne)
    rw [toOrd_toNativeHorn] at this
    exact this

/-- The missing index of a native horn, as an element of `Fin (n + 2)`. -/
abbrev missingFin {m : ℕ} (H : Horn S n m) : Fin (n + 2) := ⟨m, by have := H.missing_le; omega⟩

/-- Decorated fillers as native fillers. -/
noncomputable def DecoratedFill.toNative (D : DecoratedFill S.ordinary) : NativeFill S where
  fill {n m} H := S.ordinaryDegree (n + 1) (SSet.yonedaEquiv
    (D.fill (toOrd (k := missingFin H) H)
      (fun j => (S.ordinaryDegree n).symm (extrasOf (k := missingFin H) H j))))
  fill_spec {n m} H := by
    intro i hi hne
    refine (isNativeFiller_iff (k := missingFin H) H _).2 ?_ hi hne
    simp only [Equiv.symm_apply_apply]
    exact D.fill_spec _ _

lemma NativeFill.toDecorated_fill (F : NativeFill S) {i : Fin (n + 2)}
    (h : (Λ[n + 1, i] : SSet.{0}) ⟶ S.ordinary) (e : ℕ → S.ordinary _⦋n⦌) :
    F.toDecorated.fill h e =
      toSimplexMap (F.fill (toNativeHorn h (fun j => S.ordinaryDegree n (e j)))) := rfl

lemma NativeFill.toDecorated_fill_toOrd (F : NativeFill S) (H : Horn S n k.val) :
    F.toDecorated.fill (toOrd H) (fun j => (S.ordinaryDegree n).symm (extrasOf H j)) =
      toSimplexMap (F.fill H) := by
  rw [NativeFill.toDecorated_fill]
  simp only [Equiv.apply_symm_apply]
  rw [toNativeHorn_toOrd]

/-- **The strict data bridge.** Native filler functions on `S` are the same as decorated
filler functions on `S.ordinary`. -/
noncomputable def fillEquiv (S : SimplicialSet) : NativeFill S ≃ DecoratedFill S.ordinary where
  toFun := NativeFill.toDecorated
  invFun := DecoratedFill.toNative
  left_inv F := by
    apply NativeFill.ext'
    intro n m H
    change S.ordinaryDegree (n + 1) (SSet.yonedaEquiv (F.toDecorated.fill
      (toOrd (k := missingFin H) H)
      (fun j => (S.ordinaryDegree n).symm (extrasOf (k := missingFin H) H j)))) = _
    rw [NativeFill.toDecorated_fill_toOrd (k := missingFin H)]
    simp [toSimplexMap]
  right_inv D := by
    apply DecoratedFill.ext'
    intro n i h e
    rw [NativeFill.toDecorated_fill]
    change SSet.yonedaEquiv.symm ((S.ordinaryDegree (n + 1)).symm (S.ordinaryDegree (n + 1)
      (SSet.yonedaEquiv (D.fill (toOrd (k := i) (toNativeHorn h _))
        (fun j => (S.ordinaryDegree n).symm (extrasOf (k := i) (toNativeHorn h _) j)))))) = _
    simp only [Equiv.symm_apply_apply, toOrd_toNativeHorn, extrasOf_toNativeHorn,
      Equiv.symm_apply_apply]

/-! ### Strict maps -/

/-- The image of a native horn under a native simplicial map. -/
def hornMap {T : SimplicialSet} (p : NativeSimplicialMap S T) {d m : ℕ} (H : Horn S d m) :
    Horn T d m where
  missing_le := H.missing_le
  facet i hi := p.simplex d (H.facet i hi)
  compatibility := by
    cases d with
    | zero => trivial
    | succ d =>
      intro i j hi hj hmi hmj hij
      have hc : (∀ {i j : Nat} (_hi : i ≤ d + 2) (_hj : j ≤ d + 2)
          (hmi : i ≠ m) (hmj : j ≠ m), i < j →
          S.face d i (H.facet j hmj) = S.face d (j - 1) (H.facet i hmi)) := @H.compatibility
      rw [← p.face_comm _ _ (by omega), ← p.face_comm _ _ (by omega)]
      exact congrArg _ (hc hi hj hmi hmj hij)

/-- A native map preserves native chosen fillers (including their dependence on extras). -/
def NativeStrict {T : SimplicialSet} (p : NativeSimplicialMap S T) (F : NativeFill S)
    (G : NativeFill T) : Prop :=
  ∀ {n m : ℕ} (H : Horn S n m), p.simplex (n + 1) (F.fill H) = G.fill (hornMap p H)

/-- An ordinary map preserves decorated chosen fillers. -/
def DecoratedStrict {X Y : SSet.{0}} (f : X ⟶ Y) (D : DecoratedFill X) (D' : DecoratedFill Y) :
    Prop :=
  ∀ {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{0}) ⟶ X) (e : ℕ → X _⦋n⦌),
    D.fill h e ≫ f = D'.fill (h ≫ f) (fun j => f.app _ (e j))

variable {T : SimplicialSet}

lemma ordinary_app_symm (p : NativeSimplicialMap S T) (x : S.Simplex n) :
    p.ordinary.app _ ((S.ordinaryDegree n).symm x) = (T.ordinaryDegree n).symm (p.simplex n x) := by
  rw [Equiv.eq_symm_apply, NativeSimplicialMap.ordinary_degree, Equiv.apply_symm_apply]

lemma toSimplexMap_comp (p : NativeSimplicialMap S T) (σ : S.Simplex (n + 1)) :
    toSimplexMap σ ≫ p.ordinary = toSimplexMap (p.simplex (n + 1) σ) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp, toSimplexMap, toSimplexMap, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ordinary_app_symm]

lemma hornMap_toNativeHorn (p : NativeSimplicialMap S T)
    (φ : (Λ[n + 1, k] : SSet.{0}) ⟶ S.ordinary) (e : ℕ → S.Simplex n) :
    hornMap p (toNativeHorn φ e) = toNativeHorn (φ ≫ p.ordinary) (fun j => p.simplex n (e j)) := by
  apply horn_ext
  intro i hi
  change p.simplex n ((toNativeHorn φ e).facet i hi) = _
  by_cases h : i ≤ n + 1
  · rw [toNativeHorn_facet_lt φ e ⟨i, by omega⟩ (fun eq => hi (congrArg Fin.val eq)),
      toNativeHorn_facet_lt _ _ ⟨i, by omega⟩ (fun eq => hi (congrArg Fin.val eq)),
      ordFacet, ordFacet, NatTrans.comp_app, types_comp_apply,
      NativeSimplicialMap.ordinary_degree]
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + 2 + j := ⟨i - (n + 2), by omega⟩
    rw [toNativeHorn_facet_extra, toNativeHorn_facet_extra]

lemma toOrd_hornMap (p : NativeSimplicialMap S T) (H : Horn S n k.val) :
    toOrd (hornMap p H) = toOrd H ≫ p.ordinary := by
  conv_lhs => rw [← toNativeHorn_toOrd H, hornMap_toNativeHorn, toOrd_toNativeHorn]

lemma extrasOf_hornMap (p : NativeSimplicialMap S T) (H : Horn S n k.val) :
    extrasOf (hornMap p H) = fun j => p.simplex n (extrasOf H j) := rfl

/-- **Strictness bridge.** A native simplicial map preserves native chosen fillers iff its
ordinary map preserves the corresponding decorated chosen fillers. -/
theorem strict_iff (p : NativeSimplicialMap S T) (F : NativeFill S) (G : NativeFill T) :
    NativeStrict p F G ↔ DecoratedStrict p.ordinary (fillEquiv S F) (fillEquiv T G) := by
  constructor
  · intro hp n i h e
    change F.toDecorated.fill h e ≫ p.ordinary = G.toDecorated.fill _ _
    rw [NativeFill.toDecorated_fill, NativeFill.toDecorated_fill, toSimplexMap_comp, hp,
      hornMap_toNativeHorn]
    congr 3
    funext j
    rw [NativeSimplicialMap.ordinary_degree]
  · intro hp n m H
    let k : Fin (n + 2) := missingFin H
    apply toSimplexMap_injective
    rw [← toSimplexMap_comp, ← NativeFill.toDecorated_fill_toOrd (k := k),
      ← NativeFill.toDecorated_fill_toOrd (k := k)]
    have := hp (n := n) (i := k) (toOrd (k := k) H)
      (fun j => (S.ordinaryDegree n).symm (extrasOf (k := k) H j))
    refine this.trans ?_
    change G.toDecorated.fill _ _ = G.toDecorated.fill _ _
    rw [toOrd_hornMap, extrasOf_hornMap]
    congr 2
    funext j
    exact ordinary_app_symm p _

end NativeDecorated

end NaturalCoherence
