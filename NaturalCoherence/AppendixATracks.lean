import Mathlib
import AutomaticCoherence.NativeGeometricBiequivalence
import AutomaticCoherence.NativeGeometricWhiskering
import AutomaticCoherence.NativeGeometricTetrahedronEquation
import AutomaticCoherence.NativeRealizedTrackReflection
import AutomaticCoherence.EqualDurationContextSplit
import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanHigher2

/-!
# Appendix A track calculation: the inner-right front face is the identity

This file computes, in genuine topological track classes on the realization of a native Kan
complex, the two back triangles of the pentagon comparison and deduces that the inner-right
front `2`-cell `J := KanComplex.pentagonInnerRightFrontPath2 p q r s` is joined to the reflexive
`2`-cell by a native `Path3` ("`JF = id`").

Route (each step is a separate declaration):

1. **Split-duration transport** (`SplitDuration`). For a path `Γ` and two warps `w, w'` of the
   unit interval, every track of the form `Γ ∘ h` with `h : w.Homotopy w'` has the same class
   (`warpClass_unique`, the interval is convex). The split-duration warps of
   `EqualDuration.splitWarp n m` give the transport `transport Γ (n, m) (n', m')` between the
   split concatenations; its normalized defect `defect` is the identity (`defect_eq_id`), and
   the transport satisfies the cocycle law on every triple and composes along any word of
   durations (`transport_trans`, `transport_self`, `defect_cocycle`). The Mathlib associator
   and both unitors are such warp tracks (`transAssoc_warp`, `reflTrans_warp`,
   `transRefl_warp`): they are word-compatible split-duration transports.
2. **Faithfulness of whiskering by a fixed path** (`whiskerLeft_injective_of_reversal`, generic
   in a Mathlib bicategory; `horizontal_left_injective` for paths, using the reversal `p.symm`).
3. **The four word-compatible faces of each back filler**. `tetClasses` turns the geometric
   tetrahedron equation of any native tetrahedron into an equation of classes. It is applied to
   the actual filler tetrahedra of `assocTriangle`, `whiskerLeftCompTriangle`,
   `whiskerRightTriangle`, `pentagonRightBackTriangle` and `pentagonInnerBackTriangle`
   (`assocTriangle_class`, …).
4. **Two back tracks**: `backTracks_agree` (generic bicategory lemma: the pentagon, the three
   associator naturalities and the interchange law) gives
   `realized_innerBack_eq_rightBack`: the realized classes of the inner and right back
   triangles coincide.
5. **Cancellation**: the candidate tetrahedron `pentagonInnerRightReflCandidateTetrahedron`, with
   faces `J`, `refl`, right back, inner back, gives
   `[inner back] = (p ◁ [J]) ≫ [right back]` (`realized_innerBack_eq_whisker_front`). With 4 and
   2, `[J] = 𝟙` (`realized_front_class_eq_id`), and the realization reflects tracks
   (`KanComplex.path3_iff_relative_realized_tracks`), so
   **`innerRightFront_refl`**: `Nonempty (K.Path3 J (K.reflPath2 (q · (r · s))))`.

Consequences through the repository's own adapters: `backComparison_refl` and `pentagon_path3`.

**Relation to the explicit witness.** `NaturalCoherence.NKan.pentagonWitnessExplicit` (section 17
of `STATUS.md`) and the repository's `pentagonWitness_native` produce the pentagon `3`-cell from an
explicit (resp. chosen) reflexive back tetrahedron, entirely inside the Kan complex. The present
route does not use either: it does not import `FixedPentagon.lean` or
`NativePentagonShells.lean`, and the test file checks that the closure of constants used by
`innerRightFront_refl` contains neither `pentagonWitness_native`,
`pentagonReflexiveBackTetrahedron` nor `pentagonBackExplicit`. The price is that the result is a
`Nonempty` (it passes through the realization and the singular-unit track reflection), while the
explicit witness is an actual `3`-simplex with strict naturality.

The manuscript is not in the repository; the names above are this file's own and are not a map
of the manuscript's numbered statements.
-/

open CategoryTheory Bicategory
open scoped unitInterval

namespace NaturalCoherence.AppendixA

/-! ### 2. Faithful whiskering and the back-track algebra in an arbitrary bicategory -/

section Generic

universe w v u
variable {B : Type u} [Bicategory.{w, v} B]

/-- Left whiskering by a `1`-cell `f` with a reversal `g` (an invertible `2`-cell
`g ≫ f ≅ 𝟙`) is injective on `2`-cells. -/
theorem whiskerLeft_injective_of_reversal {a b c : B} (f : a ⟶ b) (g : b ⟶ a)
    (e₀ : g ≫ f ≅ 𝟙 b) {h k : b ⟶ c} {η θ : h ⟶ k} (e : f ◁ η = f ◁ θ) : η = θ := by
  have e1 : (g ≫ f) ◁ η = (g ≫ f) ◁ θ := by
    rw [comp_whiskerLeft, comp_whiskerLeft, e]
  have e2 : 𝟙 b ◁ η = 𝟙 b ◁ θ := by
    apply (cancel_epi (e₀.hom ▷ h)).1
    rw [← whisker_exchange, ← whisker_exchange, e1]
  simpa using e2

/-- The two back tracks agree. The hypotheses are the six tetrahedron equations (and the
comparison `A1 ≫ As = cP_QR`) that the realized native cells satisfy; the conclusion uses the
pentagon, the three naturalities of the associator and the interchange law. -/
theorem backTracks_agree {a b c d e : B}
    {P : a ⟶ b} {Q : b ⟶ c} {R : c ⟶ d} {S : d ⟶ e}
    {PQ : a ⟶ c} {QR : b ⟶ d} {RS : c ⟶ e} {PQ_R : a ⟶ d} {P_QR : a ⟶ d} {Q_RS : b ⟶ e}
    {PQR_S : a ⟶ e}
    (cPQ : P ≫ Q ≅ PQ) (cQR : Q ≫ R ≅ QR) (cRS : R ≫ S ≅ RS) (cPQ_R : PQ ≫ R ≅ PQ_R)
    (cP_QR : P ≫ QR ≅ P_QR) (cQ_RS : Q ≫ RS ≅ Q_RS) (cPQR_S : PQ_R ≫ S ≅ PQR_S)
    (A1 : P ≫ QR ⟶ PQ_R) (A2 : PQ ≫ RS ⟶ PQR_S) (L : QR ≫ S ⟶ Q_RS)
    (As : PQ_R ⟶ P_QR) (W : P_QR ≫ S ⟶ PQR_S)
    (Rt It : P ≫ Q_RS ⟶ PQR_S) (hLi : IsIso L)
    (hA1 : cPQ.hom ▷ R ≫ cPQ_R.hom = (α_ P Q R).hom ≫ P ◁ cQR.hom ≫ A1)
    (hA2 : cPQ_R.hom ▷ S ≫ cPQR_S.hom = (α_ PQ R S).hom ≫ PQ ◁ cRS.hom ≫ A2)
    (hR : cPQ.hom ▷ RS ≫ A2 = (α_ P Q RS).hom ≫ P ◁ cQ_RS.hom ≫ Rt)
    (hL : cQR.hom ▷ S ≫ L = (α_ Q R S).hom ≫ Q ◁ cRS.hom ≫ cQ_RS.hom)
    (hAs : A1 ≫ As = cP_QR.hom)
    (hW : As ▷ S ≫ W = cPQR_S.hom)
    (hI : cP_QR.hom ▷ S ≫ W = (α_ P QR S).hom ≫ P ◁ L ≫ It) :
    It = Rt := by
  have := hLi
  have E1 : (α_ P QR S).hom ≫ P ◁ L ≫ It = A1 ▷ S ≫ cPQR_S.hom := by
    rw [← hI, ← hAs, comp_whiskerRight, Category.assoc, hW]
  have E2 : (α_ P Q R).hom ▷ S ≫ (P ◁ cQR.hom) ▷ S ≫ A1 ▷ S ≫ cPQR_S.hom =
      (α_ P Q R).hom ▷ S ≫ (P ◁ cQR.hom) ▷ S ≫ (α_ P QR S).hom ≫ P ◁ L ≫ Rt := by
    have w1 : (α_ P Q R).hom ▷ S ≫ (P ◁ cQR.hom) ▷ S ≫ A1 ▷ S =
        (cPQ.hom ▷ R) ▷ S ≫ cPQ_R.hom ▷ S := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← hA1,
        comp_whiskerRight]
    calc _ = ((α_ P Q R).hom ▷ S ≫ (P ◁ cQR.hom) ▷ S ≫ A1 ▷ S) ≫ cPQR_S.hom := by
            simp only [Category.assoc]
      _ = (cPQ.hom ▷ R) ▷ S ≫ (α_ PQ R S).hom ≫ PQ ◁ cRS.hom ≫ A2 := by
            rw [w1, Category.assoc, hA2]
      _ = (α_ (P ≫ Q) R S).hom ≫ (P ≫ Q) ◁ cRS.hom ≫ cPQ.hom ▷ RS ≫ A2 := by
            rw [← Category.assoc, associator_naturality_left, Category.assoc,
              ← Category.assoc (cPQ.hom ▷ (R ≫ S)), ← whisker_exchange, Category.assoc]
      _ = (α_ (P ≫ Q) R S).hom ≫ (α_ P Q (R ≫ S)).hom ≫ P ◁ Q ◁ cRS.hom ≫
            P ◁ cQ_RS.hom ≫ Rt := by
            rw [hR, ← Category.assoc ((P ≫ Q) ◁ cRS.hom), associator_naturality_right,
              Category.assoc]
      _ = (α_ P Q R).hom ▷ S ≫ (α_ P (Q ≫ R) S).hom ≫ P ◁ ((α_ Q R S).hom ≫
            Q ◁ cRS.hom ≫ cQ_RS.hom) ≫ Rt := by
            rw [← Category.assoc (α_ (P ≫ Q) R S).hom, ← pentagon]
            simp only [whiskerLeft_comp, Category.assoc]
      _ = _ := by
            rw [← hL, whiskerLeft_comp]
            simp only [Category.assoc, associator_naturality_middle_assoc]
  have E2' : A1 ▷ S ≫ cPQR_S.hom = (α_ P QR S).hom ≫ P ◁ L ≫ Rt :=
    (cancel_epi _).1 ((cancel_epi _).1 E2)
  rw [← E1] at E2'
  exact (cancel_epi _).1 ((cancel_epi _).1 E2')

/-- Cancellation: if `It = (P ◁ J) ≫ Rt` and the two back tracks agree, then `P ◁ J = 𝟙`, hence
`J = 𝟙` when `P` has a reversal. -/
theorem front_eq_id_of_cancellation {a b c : B} {P : a ⟶ b} {X : b ⟶ c} {Y : a ⟶ c} (g : b ⟶ a)
    (e₀ : g ≫ P ≅ 𝟙 b) (J : X ⟶ X) (It Rt : P ≫ X ⟶ Y) [IsIso Rt]
    (hcand : It = P ◁ J ≫ Rt) (hback : It = Rt) : J = 𝟙 X := by
  apply whiskerLeft_injective_of_reversal P g e₀
  rw [whiskerLeft_id]
  apply (cancel_mono Rt).1
  rw [← hcand, hback, Category.id_comp]

end Generic

open HigherLambdaModel.Lambda.ExtensionalKan GeometricTrack GeometricTrackClasses

/-! ### 1. Split-duration transport and its normalized defect -/

namespace SplitDuration

open unitInterval

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- The identity warp of the interval. -/
noncomputable abbrev idWarp : Path (0 : I) 1 := EqualDuration.stdPath

/-- `Γ` run along the warp `w`. -/
noncomputable abbrev along (Γ : Path x y) (w : Path (0 : I) 1) : Path x y :=
  Γ.reparam w w.continuous w.source w.target

/-- Every track of the form `Γ ∘ h`, for a homotopy of warps `h : w.Homotopy w'`, has the same
genuine track class: the space of warps is convex. -/
theorem warpClass_unique (Γ : Path x y) {w w' : Path (0 : I) 1}
    (H H' : (along Γ w).Homotopy (along Γ w')) (h h' : w.Homotopy w')
    (eH : ∀ z, H z = Γ (h z)) (eH' : ∀ z, H' z = Γ (h' z)) :
    classOf H = classOf H' := by
  apply (classOf_eq_iff _ _).mpr
  exact ⟨((compareInterval h h').compContinuousMap Γ.toContinuousMap).cast
    (ContinuousMap.ext fun z => (eH z).symm) (ContinuousMap.ext fun z => (eH' z).symm)⟩

/-- The canonical warp homotopy from `w` to the identity warp (Mathlib's reparametrization
homotopy of the identity warp, reversed). -/
noncomputable def toId (w : Path (0 : I) 1) : w.Homotopy idWarp :=
  ((Path.Homotopy.reparam idWarp w w.continuous w.source w.target).cast rfl (Path.ext rfl)).symm

/-- The canonical track from `Γ` along `w` to `Γ` itself (Mathlib's reparametrization, reversed). -/
noncomputable def toBase (Γ : Path x y) (w : Path (0 : I) 1) : (along Γ w).Homotopy Γ :=
  (Path.Homotopy.reparam Γ w w.continuous w.source w.target).symm

theorem toBase_apply (Γ : Path x y) (w : Path (0 : I) 1) (z : I × I) :
    toBase Γ w z = Γ (toId w z) := rfl

theorem along_idWarp (Γ : Path x y) : along Γ idWarp = Γ := Path.ext rfl

/-- The transport between two warps: through the identity warp. -/
noncomputable def transport (Γ : Path x y) (w w' : Path (0 : I) 1) :
    PObj (along Γ w) ⟶ PObj (along Γ w') :=
  classOf (toBase Γ w) ≫ Groupoid.inv (classOf (toBase Γ w'))

/-- Any warp homotopy realizes the transport. -/
theorem warpTrack_eq_transport (Γ : Path x y) {w w' : Path (0 : I) 1} (h : w.Homotopy w')
    (H : (along Γ w).Homotopy (along Γ w')) (eH : ∀ z, H z = Γ (h z)) :
    classOf H = transport Γ w w' := by
  have key : classOf H = classOf ((toBase Γ w).trans (toBase Γ w').symm) := by
    apply warpClass_unique Γ H _ h ((toId w).trans (toId w').symm) eH
    intro z
    simp only [Path.Homotopy.trans_apply, Path.Homotopy.symm_apply]
    split_ifs <;> rfl
  rw [key, classOf_trans, classOf_symm]
  rfl

/-- The same, for a track whose ends are equal (not definitionally) to the two warped paths. -/
theorem warpTrack_eq_transport' (Γ : Path x y) {w w' : Path (0 : I) 1} {α β : Path x y}
    (hα : along Γ w = α) (hβ : along Γ w' = β) (h : w.Homotopy w') (H : α.Homotopy β)
    (eH : ∀ z, H z = Γ (h z)) :
    classOf H = eqToHom (congrArg PObj hα.symm) ≫ transport Γ w w' ≫
      eqToHom (congrArg PObj hβ) := by
  subst hα hβ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact warpTrack_eq_transport Γ h H eH

theorem transport_self (Γ : Path x y) (w : Path (0 : I) 1) :
    transport Γ w w = 𝟙 _ :=
  Groupoid.comp_inv _

theorem transport_trans (Γ : Path x y) (w w' w'' : Path (0 : I) 1) :
    transport Γ w w' ≫ transport Γ w' w'' = transport Γ w w'' := by
  simp only [transport, Category.assoc]
  rw [← Category.assoc (Groupoid.inv _), Groupoid.inv_comp, Category.id_comp]

/-- The normalized defect of three warps: the loop of transports. -/
noncomputable def defect (Γ : Path x y) (w₁ w₂ w₃ : Path (0 : I) 1) :
    PObj (along Γ w₁) ⟶ PObj (along Γ w₁) :=
  transport Γ w₁ w₂ ≫ transport Γ w₂ w₃ ≫ transport Γ w₃ w₁

theorem defect_eq_id (Γ : Path x y) (w₁ w₂ w₃ : Path (0 : I) 1) :
    defect Γ w₁ w₂ w₃ = 𝟙 _ := by
  rw [defect, transport_trans, transport_trans, transport_self]

/-- The loop of three warp tracks chosen freely (each an arbitrary homotopy of warps, not the
canonical one through the identity warp) is trivial: the defect of arbitrary warp tracks
vanishes. -/
theorem defect_of_warpTracks (Γ : Path x y) {w₁ w₂ w₃ : Path (0 : I) 1}
    (h₁₂ : w₁.Homotopy w₂) (h₂₃ : w₂.Homotopy w₃) (h₃₁ : w₃.Homotopy w₁)
    (H₁₂ : (along Γ w₁).Homotopy (along Γ w₂)) (H₂₃ : (along Γ w₂).Homotopy (along Γ w₃))
    (H₃₁ : (along Γ w₃).Homotopy (along Γ w₁))
    (e₁₂ : ∀ z, H₁₂ z = Γ (h₁₂ z)) (e₂₃ : ∀ z, H₂₃ z = Γ (h₂₃ z))
    (e₃₁ : ∀ z, H₃₁ z = Γ (h₃₁ z)) :
    classOf H₁₂ ≫ classOf H₂₃ ≫ classOf H₃₁ = 𝟙 _ := by
  rw [warpTrack_eq_transport Γ h₁₂ H₁₂ e₁₂, warpTrack_eq_transport Γ h₂₃ H₂₃ e₂₃,
    warpTrack_eq_transport Γ h₃₁ H₃₁ e₃₁]
  exact defect_eq_id Γ w₁ w₂ w₃

/-- Cocycle law of the defect on the four faces of a `3`-simplex of warps:
`ξ(1,2,3) ≫ ξ(1,3,4) = ξ(1,2,4) ≫ (conjugate of ξ(2,3,4))`. -/
theorem defect_cocycle (Γ : Path x y) (w₁ w₂ w₃ w₄ : Path (0 : I) 1) :
    defect Γ w₁ w₂ w₃ ≫ defect Γ w₁ w₃ w₄ =
      defect Γ w₁ w₂ w₄ ≫ (transport Γ w₁ w₂ ≫ defect Γ w₂ w₃ w₄ ≫ transport Γ w₂ w₁) := by
  simp only [defect_eq_id, Category.id_comp, transport_trans, transport_self]

/-- Split-duration concatenation: `γ` for duration `n`, then `δ` for duration `m`, through the
existing `EqualDuration.splitWarp`. -/
noncomputable def splitConcat (γ : Path x y) (δ : Path y z) (n m : ℕ) (hn : 0 < n)
    (hm : 0 < m) : Path x z :=
  along (γ.trans δ) (EqualDuration.splitWarp n m hn hm)

/-- Split-duration transport between two duration splits of the same pair of paths. -/
noncomputable def splitTransport (γ : Path x y) (δ : Path y z) {n m n' m' : ℕ} (hn : 0 < n)
    (hm : 0 < m) (hn' : 0 < n') (hm' : 0 < m') :
    PObj (splitConcat γ δ n m hn hm) ⟶ PObj (splitConcat γ δ n' m' hn' hm') :=
  transport (γ.trans δ) _ _

theorem splitTransport_trans (γ : Path x y) (δ : Path y z) {n m n' m' n'' m'' : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hn' : 0 < n') (hm' : 0 < m') (hn'' : 0 < n'') (hm'' : 0 < m'') :
    splitTransport γ δ hn hm hn' hm' ≫ splitTransport γ δ hn' hm' hn'' hm'' =
      splitTransport γ δ hn hm hn'' hm'' :=
  transport_trans _ _ _ _

/-- The track from a split-duration concatenation to the equal-duration one is the transport
to the identity warp. -/
theorem splitConcat_toBase (γ : Path x y) (δ : Path y z) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    classOf (toBase (γ.trans δ) (EqualDuration.splitWarp n m hn hm)) =
      transport (γ.trans δ) _ idWarp ≫ eqToHom (congrArg PObj (along_idWarp _)) :=
  warpTrack_eq_transport' _ rfl (along_idWarp _) (toId _) _ (fun _ => rfl) |>.trans
    (by simp only [eqToHom_refl, Category.id_comp])

/-- The warp of Mathlib's associator. -/
noncomputable def assocWarp : Path (0 : I) 1 where
  toFun t := ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
  target' := Subtype.ext Path.Homotopy.transAssocReparamAux_one

/-- Word compatibility of the Mathlib associator: it is the split-duration transport of the
right-bracketed word `p · (q · r)` from the associator warp to the identity warp. -/
theorem transAssoc_eq_transport {w : X} (p : Path x y) (q : Path y z) (r : Path z w) :
    classOf (Path.Homotopy.transAssoc p q r) =
      eqToHom (congrArg PObj (Path.Homotopy.trans_assoc_reparam p q r)) ≫
        transport (p.trans (q.trans r)) assocWarp idWarp ≫
          eqToHom (congrArg PObj (along_idWarp _)) :=
  warpTrack_eq_transport' _ (Path.Homotopy.trans_assoc_reparam p q r).symm (along_idWarp _)
    (toId assocWarp) _ (fun _ => rfl)

/-- The warp of Mathlib's right unitor. -/
noncomputable def transReflWarp : Path (0 : I) 1 where
  toFun t := ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext Path.Homotopy.transReflReparamAux_zero
  target' := Subtype.ext Path.Homotopy.transReflReparamAux_one

/-- Word compatibility of the Mathlib right unitor. -/
theorem transRefl_eq_transport (p : Path x y) :
    classOf (Path.Homotopy.transRefl p) =
      eqToHom (congrArg PObj (Path.Homotopy.trans_refl_reparam p)) ≫
        transport p transReflWarp idWarp ≫ eqToHom (congrArg PObj (along_idWarp _)) :=
  warpTrack_eq_transport' _ (Path.Homotopy.trans_refl_reparam p).symm (along_idWarp _)
    (toId transReflWarp) _ (fun _ => rfl)

end SplitDuration

/-! ### Faithful whiskering in the geometric path bicategory -/

section Paths

variable {X : Type*} [TopologicalSpace X]

noncomputable local instance instAppendixAPathBicategory : Bicategory (GeometricPathVertex X) :=
  pathBicategory X

/-- Whiskering by a fixed geometric path is faithful on genuine track classes; the inverse uses
the reversal `p.symm` and the Mathlib cancellation homotopy `p.symm · p ≃ refl`. -/
theorem horizontal_left_injective {a b c : X} (p : Path a b) {q r : Path b c}
    {f g : PObj q ⟶ PObj r}
    (e : horizontal (𝟙 (PObj p)) f = horizontal (𝟙 (PObj p)) g) : f = g :=
  whiskerLeft_injective_of_reversal (B := GeometricPathVertex X)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (PObj p) (PObj p.symm)
    (geomIso (classOf (Path.Homotopy.reflSymmTrans p).symm)) (h := PObj q) (k := PObj r) e

end Paths

/-! ### The four word-compatible faces of each native filler tetrahedron -/

variable (K : KanComplex)

section Tetrahedra

variable {K}
variable {a b c d : K.Obj}
variable {p01 : K.PathSpace a b} {p02 : K.PathSpace a c} {p03 : K.PathSpace a d}
variable {p12 : K.PathSpace b c} {p13 : K.PathSpace b d} {p23 : K.PathSpace c d}
variable {τ0 : K.Triangle p12 p13 p23} {τ1 : K.Triangle p02 p03 p23}
variable {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}

/-- The class form of the geometric tetrahedron equation of an actual native tetrahedron. -/
theorem tetClasses (T : K.Tetrahedron τ0 τ1 τ2 τ3) :
    horizontal (classOf (K.realizedTriangleHomotopy τ3)) (𝟙 (PObj (K.realizedEdge p23))) ≫
        classOf (K.realizedTriangleHomotopy τ1) =
      classOf (Path.Homotopy.transAssoc (K.realizedEdge p01) (K.realizedEdge p12)
          (K.realizedEdge p23)) ≫
        horizontal (𝟙 (PObj (K.realizedEdge p01))) (classOf (K.realizedTriangleHomotopy τ0)) ≫
          classOf (K.realizedTriangleHomotopy τ2) := by
  have h := (classOf_eq_iff _ _).mpr (K.geometric_tetrahedron_equation T)
  simpa only [classOf_trans, classOf_hcomp, classOf_refl, Category.assoc] using h

end Tetrahedra

/-- Realized class of a native triangle. -/
noncomputable abbrev tri {a b c : K.Obj} {p : K.PathSpace a b} {m : K.PathSpace a c}
    {q : K.PathSpace b c} (τ : K.Triangle p m q) :
    PObj ((K.realizedEdge p).trans (K.realizedEdge q)) ⟶ PObj (K.realizedEdge m) :=
  classOf (K.realizedTriangleHomotopy τ)

theorem tri_isIso {a b c : K.Obj} {p : K.PathSpace a b} {m : K.PathSpace a c}
    {q : K.PathSpace b c} (τ : K.Triangle p m q) : IsIso (tri K τ) :=
  ⟨⟨Groupoid.inv _, Groupoid.comp_inv _, Groupoid.inv_comp _⟩⟩

/-- Realized chosen compositor. -/
noncomputable abbrev comp {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    PObj ((K.realizedEdge p).trans (K.realizedEdge q)) ⟶ PObj (K.realizedEdge (K.compPath p q)) :=
  tri K (K.compTriangle p q)

/-- The class of a realized right whiskering triangle: `[α]⁻¹ ▷ s` followed by the chosen
compositor. Equivalently `[α] ▷ s ≫ [whiskerRightTriangle α s] = [comp x s]`. -/
theorem whiskerRightTriangle_class {a b c : K.Obj} {x y : K.PathSpace a b} (α : K.Path2 x y)
    (s : K.PathSpace b c) :
    horizontal (classOf (K.realizedPath2 α)) (𝟙 (PObj (K.realizedEdge s))) ≫
        tri K (K.whiskerRightTriangle α s) = comp K x s := by
  let Y := K.realizedEdge y
  let E := K.realizedEdge (K.reflPath b)
  let S := K.realizedEdge s
  let hE : E = Path.refl _ := K.realizedRefl b
  let H := classOf (K.realizedPath2 α)
  let B := horizontal (classOf (rightUnitAt Y E hE)) (𝟙 (PObj S))
  have h := tetClasses (K.whiskerRightTriangleFillerTetrahedron α s)
  rw [K.realized_pinched_transport (K.symmPath2 α), K.realized_source_degenerate_transport,
    K.realized_symm_transport, ← Category.assoc, ambientTriangleAt Y E S hE,
    ← Category.id_comp (𝟙 (PObj S)), horizontal_comp] at h
  have j : horizontal (Groupoid.inv H) (𝟙 (PObj S)) ≫ comp K x s =
      tri K (K.whiskerRightTriangle α s) := by
    apply (cancel_epi B).mp
    simp only [Category.assoc, Category.id_comp] at h ⊢
    exact h
  change horizontal H (𝟙 (PObj S)) ≫ tri K (K.whiskerRightTriangle α s) = comp K x s
  rw [← j, ← Category.assoc, ← horizontal_comp, Groupoid.comp_inv, Category.id_comp,
    horizontal_id, Category.id_comp]

/-- `assocTriangle`: its realized class `A` satisfies
`(comp p q ▷ r) ≫ comp (pq) r = α ≫ (p ◁ comp q r) ≫ A`. -/
theorem assocTriangle_class {a b c d : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) :
    horizontal (comp K p q) (𝟙 (PObj (K.realizedEdge r))) ≫ comp K (K.compPath p q) r =
      classOf (Path.Homotopy.transAssoc (K.realizedEdge p) (K.realizedEdge q)
          (K.realizedEdge r)) ≫
        horizontal (𝟙 (PObj (K.realizedEdge p))) (comp K q r) ≫
          tri K (K.assocTriangle p q r) :=
  tetClasses (K.assocTriangleFillerTetrahedron p q r)

theorem whiskerLeftCompTriangle_class {b c d e : K.Obj} (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    horizontal (comp K q r) (𝟙 (PObj (K.realizedEdge s))) ≫
        tri K (K.whiskerLeftCompTriangle q r s) =
      classOf (Path.Homotopy.transAssoc (K.realizedEdge q) (K.realizedEdge r)
          (K.realizedEdge s)) ≫
        horizontal (𝟙 (PObj (K.realizedEdge q))) (comp K r s) ≫
          comp K q (K.compPath r s) :=
  tetClasses (K.whiskerLeftCompTriangleFillerTetrahedron q r s)

variable {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
  (r : K.PathSpace c d) (s : K.PathSpace d e)

/-- The four faces of the right back filler. -/
theorem rightBack_class :
    horizontal (comp K p q) (𝟙 (PObj (K.realizedEdge (K.compPath r s)))) ≫
        tri K (K.assocTriangle (K.compPath p q) r s) =
      classOf (Path.Homotopy.transAssoc (K.realizedEdge p) (K.realizedEdge q)
          (K.realizedEdge (K.compPath r s))) ≫
        horizontal (𝟙 (PObj (K.realizedEdge p))) (comp K q (K.compPath r s)) ≫
          tri K (K.pentagonRightBackTriangle p q r s) :=
  tetClasses (K.pentagonRightBackFillerTetrahedron p q r s)

/-- The four faces of the inner back filler. -/
theorem innerBack_class :
    horizontal (comp K p (K.compPath q r)) (𝟙 (PObj (K.realizedEdge s))) ≫
        tri K (K.whiskerRightTriangle (K.associatorPath2 p q r) s) =
      classOf (Path.Homotopy.transAssoc (K.realizedEdge p) (K.realizedEdge (K.compPath q r))
          (K.realizedEdge s)) ≫
        horizontal (𝟙 (PObj (K.realizedEdge p))) (tri K (K.whiskerLeftCompTriangle q r s)) ≫
          tri K (K.pentagonInnerBackTriangle p q r s) :=
  tetClasses (K.pentagonInnerBackFillerTetrahedron p q r s)

section Back

noncomputable local instance instAppendixANativePathBicategory {X : Type*} [TopologicalSpace X] :
    Bicategory (GeometricPathVertex X) := pathBicategory X

/-- **The two back tracks agree**: the realized classes of the inner and the right back
triangles are equal. -/
theorem realized_innerBack_eq_rightBack :
    tri K (K.pentagonInnerBackTriangle p q r s) = tri K (K.pentagonRightBackTriangle p q r s) := by
  let X := K.toSimplicialSet.realization
  let V := fun x : K.Obj => (⟨K.toSimplicialSet.realizedVertex x⟩ : GeometricPathVertex X)
  let E := fun {x y : K.Obj} (u : K.PathSpace x y) => (PObj (K.realizedEdge u) : V x ⟶ V y)
  exact backTracks_agree (B := GeometricPathVertex X)
    (a := V a) (b := V b) (c := V c) (d := V d) (e := V e)
    (P := E p) (Q := E q) (R := E r) (S := E s) (PQ := E (K.compPath p q))
    (QR := E (K.compPath q r)) (RS := E (K.compPath r s))
    (PQ_R := E (K.compPath (K.compPath p q) r)) (P_QR := E (K.compPath p (K.compPath q r)))
    (Q_RS := E (K.compPath q (K.compPath r s)))
    (PQR_S := E (K.compPath (K.compPath (K.compPath p q) r) s))
    (geomIso (comp K p q)) (geomIso (comp K q r)) (geomIso (comp K r s))
    (geomIso (comp K (K.compPath p q) r)) (geomIso (comp K p (K.compPath q r)))
    (geomIso (comp K q (K.compPath r s))) (geomIso (comp K (K.compPath (K.compPath p q) r) s))
    (tri K (K.assocTriangle p q r)) (tri K (K.assocTriangle (K.compPath p q) r s))
    (tri K (K.whiskerLeftCompTriangle q r s)) (classOf (K.realizedPath2 (K.associatorPath2 p q r)))
    (tri K (K.whiskerRightTriangle (K.associatorPath2 p q r) s))
    (tri K (K.pentagonRightBackTriangle p q r s)) (tri K (K.pentagonInnerBackTriangle p q r s))
    (tri_isIso K (K.whiskerLeftCompTriangle q r s))
    (assocTriangle_class K p q r) (assocTriangle_class K (K.compPath p q) r s)
    (rightBack_class K p q r s) (whiskerLeftCompTriangle_class K q r s)
    (by
      change tri K (K.assocTriangle p q r) ≫
        classOf (K.realizedPath2 (K.trianglePath2 _ _)) = comp K p (K.compPath q r)
      rw [K.realized_triangle_comparison_transport, ← Category.assoc, Groupoid.comp_inv,
        Category.id_comp])
    (whiskerRightTriangle_class K (K.associatorPath2 p q r) s)
    (innerBack_class K p q r s)

end Back

/-- **Cancellation through the candidate tetrahedron** (faces `J`, `refl`, right back, inner
back): `[inner back] = (p ◁ [J]) ≫ [right back]`. -/
theorem realized_innerBack_eq_whisker_front :
    tri K (K.pentagonInnerBackTriangle p q r s) =
      horizontal (𝟙 (PObj (K.realizedEdge p)))
          (classOf (K.realizedPath2 (K.pentagonInnerRightFrontPath2 p q r s))) ≫
        tri K (K.pentagonRightBackTriangle p q r s) := by
  let P := K.realizedEdge p
  let Q' := K.realizedEdge (K.compPath q (K.compPath r s))
  let E := K.realizedEdge (K.reflPath e)
  let hE : E = Path.refl _ := K.realizedRefl e
  have h := tetClasses (K.pentagonInnerRightReflCandidateTetrahedron p q r s)
  have rid := K.realized_pinched_transport
    (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))
  rw [K.realized_identity_transport, classOf_refl, Category.comp_id] at rid
  have as := rightUnitAt_assoc P Q' E hE
  simp only [classOf_hcomp, classOf_refl] at as
  have nat := rightUnitAt_natural
    (K.realizedTriangleHomotopy (K.pentagonInnerBackTriangle p q r s)) E hE
  simp only [classOf_hcomp, classOf_refl] at nat
  rw [rid, K.realized_pinched_transport (K.pentagonInnerRightFrontPath2 p q r s),
    ← Category.id_comp (𝟙 (PObj P)), horizontal_comp] at h
  simp only [Category.assoc] at h
  rw [← Category.assoc (classOf (Path.Homotopy.transAssoc _ _ _)), as, nat] at h
  exact (cancel_epi _).1 h

/-- **`JF = id`** in genuine track classes: the realized class of the inner-right front
`2`-cell is the identity. -/
theorem realized_front_class_eq_id :
    classOf (K.realizedPath2 (K.pentagonInnerRightFrontPath2 p q r s)) = 𝟙 _ := by
  apply horizontal_left_injective (K.realizedEdge p)
  rw [horizontal_id]
  have h1 := realized_innerBack_eq_whisker_front K p q r s
  rw [realized_innerBack_eq_rightBack K p q r s] at h1
  exact (cancel_mono _).1 (h1.symm.trans (Category.id_comp _).symm)

/-- **Appendix A conclusion**: the inner-right front `2`-cell, with its specified faces (the
front face of the `Horn[2,0]` filler whose other faces are `refl`, the right back triangle and
the inner back triangle), is joined to the reflexive `2`-cell by a native `Path3`. -/
theorem innerRightFront_refl :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  rw [realized_front_class_eq_id, K.realized_identity_transport, classOf_refl]

/-- The back-comparison contraction, through the repository's adapter. -/
theorem backComparison_refl :
    Nonempty (K.Path3
      (K.trianglePath2 (K.pentagonInnerBackTriangle p q r s)
        (K.pentagonRightBackTriangle p q r s))
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))) :=
  (innerRightFront_refl K p q r s).map
    (K.pentagonBackComparisonReflPath3OfFrontPath3 p q r s)

/-- The native pentagon `3`-cell, through the repository's adapter, obtained without the chosen
or explicit reflexive back tetrahedron. -/
theorem pentagon_path3 :
    Nonempty (K.Path3
      (K.transPath2 (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s)))
      (K.transPath2
        (K.transPath2 (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))) :=
  (innerRightFront_refl K p q r s).map
    (K.pentagonPath3OfInnerRightFrontReflPath3 p q r s)

end NaturalCoherence.AppendixA
