import NaturalCoherence.GNerveProduct
import NaturalCoherence.Tracks
import NaturalCoherence.LambdaRestricted

/-!
# Reduction lists in single-object models, `K(A, 2)` fibres, and a term-indexed disjoint union

Everything here is about the repository's own syntax (`Term`, `BetaStep`, `EtaStep`,
`BetaEtaStep`), its archived proof-relevant reduction lists `HigherTerms.ReductionSeq` and their
archived interpretation `reductionSeq_in_Theory1` / `homotopy2_in_Theory2` /
`reductionSeq_in_eq_in_Theory2` (`ExtensionalKanHigher.lean`). None of these is redefined or
replaced by a hypothesis.

## 1. Interpreted reduction lists at single-object models (any `ExtensionalKanComplex`)

An extensional Kan complex has one object (`LambdaFullRetract.lean`). Call it `pt X` and write
`e = reflPath (pt X)` for the degenerate edge.
* `betaEtaStep_simplex`, `betaStep_root_simplex`, `etaStep_root_simplex`: a generating step
  (in particular a root β- or η-redex) is interpreted by the degenerate edge, both on its own
  source and as `e`.
* `E X k`: the **reflexive recursion** `E 0 = e`, `E (k + 1) = e ⋆ E k` (`⋆` = the chosen
  `compPath`; the step edge is the *left* factor, the remaining list the right factor).
  **`reductionSeq_simplex`**: a list of `k` generating steps, ending with the terminal
  reflexivity `refl`, is interpreted by `E X k`. `reductionSeq_refl_simplex` (terminal
  reflexivity is `e`), `reductionSeq_step_simplex` (unfolding one step). This is the recursion
  of the archived interpreter; it is *not* the constant `e`: `E X (k + 1)` is the composite edge
  read off a chosen filler. In the fibres of §3 all edges coincide, but the archived comparison
  between a `k`-step list and its one-shot degenerate interpretation carries `-(k • c)`.
* Concrete lists: `Diamond.route₁`, `Diamond.route₂` (two different actual two-step β-lists
  `(I x)(I y) ⟶ x y`, contracting the left or the right redex first; `route₁_ne_route₂`) and the
  diamond `Diamond.cell` built by the repository's own `Homotopy2.ofDiamond` from the actual
  single steps. `Unbalanced.route₁` (one step) and `Unbalanced.route₂` (two steps) are the
  outer-first and inner-first lists of `(λ_. t) (I u) ⟶ t`, instantiated at `t = I` and `t = K`.

## 2. Fixed conventions for transported faces

Paths of a native Kan complex are `PathSpace a b` (`d₁` = source, `d₀` = target), `2`-cells are
`Path2 p q` (`d₂ = p`, `d₁ = q`, `d₀` = the degenerate edge at the target), `3`-cells are `Path3`
(`d₂` = source `2`-cell, `d₁` = target `2`-cell, `d₀`, `d₃` degenerate). When two parallel paths
`m n` are equal, the *trivial comparison* is `eqPath2 h := h ▸ reflPath2 m : Path2 m n`, i.e.
the reflexive `2`-cell with its `d₁` face transported along `h`. "The comparison `ω` is trivial"
always means `Nonempty (Path3 ω (eqPath2 h))`; by proof irrelevance this does not depend on `h`.

## 3. `K(A, 2)` with a constant composition choice

`KA2c A c` is the native `KA2Kan A` with its chosen inner `2`-horn filler replaced by the triangle
with label `c` (all inner horns of `K(A, 2)` are the same horn, since edges are unique, so a
filler choice for them *is* a constant `c`; `KA2Kan_eq_KA2c` shows that the classically chosen
`KA2Kan A` is `KA2c A c₀` for `c₀ = classicalChoice A`). `c = 0` is the **normalized** choice.
`KA2E A c` is the single-object extensional model on it.
* Labels of all recipes are forced (`val_compTriangle`, `val_symmPath2`, `val_transPath2`,
  `val_trianglePath2`, `val_whiskerLeftPath2`), and `nonempty_path3_iff`.
* **`val_reductionSeq_in_eq`**: the archived comparison between the structural interpretation of
  a list `p` and its one-shot degenerate interpretation carries `-(p.length • c)`.
* **`val_diamond`**: the archived interpretation of `Homotopy2.ofDiamond p₁ p₂ q₁ q₂` carries
  `(concat p₂ q₂).length • c - (concat p₁ q₁).length • c`. Hence (`diamond_trivial_iff`) it is
  trivial iff that difference vanishes: always for the balanced diamond, iff `c = 0` for the
  unbalanced one; for `A = ℤ`, `c = 1` the unbalanced diamond is not trivial.

## 4. The disjoint union over βη-classes

`sigmaKan K` is the disjoint union of an arbitrary family of native Kan complexes. It is a native
Kan complex: every horn, **including the `1`-horns** `Λ[1, i]` (`n = 0`), is filled
(`sigmaKan_fill_spec`, `sigmaKan_oneHorn`); the fill is computed in the component of the horn
(`hornComp_facet`). `ι d` is a strict map (it preserves the chosen fillers). Comparison cells
between included data come from the fibre (`path2_of_iota`) and `Path3` is reflected
(`nonempty_path3_iota_iff`).

`TKan A c = sigmaKan (fun d : TM => KA2c (A d) (c d))` for **any** family of coefficient groups
`A : TM → Type` over the βη term model `TM` (`LambdaRestricted.lean`).
* `tVertexEquiv : (TKan A c).Obj ≃ TM` (from the general `vertexEquiv`); `termVertex M` is the vertex of the admissible term-model
  interpretation `termModel.den M generic`; **`vertexEquiv_termVertex`** (it is `[M]`),
  **`termVertex_eq_iff`** (`termVertex M = termVertex N ↔ M =βη N`), `vertexEquiv_den` (any
  valuation). Only the vertex level is compared: no higher cell of `TKan` is claimed to
  interpret a term.
* `listPath`: an actual reduction list `p : ReductionSeq M N`, interpreted in the fibre over `[M]`
  and included; its endpoints are the term vertices of `M` and `N` (`listPath_source`,
  `listPath_target`), and its simplex is `E k` of the fibre (`listPath_simplex`).
  `diamond_trivial_iff_total`, `unbalancedI_total_iff`, `unbalancedK_total_iff`,
  `diamond_total_trivial`: the diamond criteria read in the total space.
* **I versus K** (`IK.A`: `ℤ` over `[I]`, the zero group `ZMod 1` elsewhere; constant choice
  `1` everywhere): the unbalanced diamond over `[I]` is **not** trivial in the total space
  (`IK.not_trivial_I`), over `[K]` it is (`IK.trivial_K`); `[I] ≠ [K]` (Church–Rosser). With the
  normalized choice `0` both are trivial (`IK.trivial_I_normalized`). In the `[I]` fibre the
  comparison labels are exactly `ℤ` (`IK.label_surj_I`), in the `[K]` fibre every two parallel
  `2`-cells are joined by a `Path3` (`IK.path3_K`).
-/

namespace NaturalCoherence.LambdaKan

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open HigherLambdaModel.Lambda.HigherTerms
open NaturalCoherence.Lambda

/-! ## 1. Interpreted reduction lists at single-object models -/

section SingleObject

variable (X : ExtensionalKanComplex)

/-- The unique object of an extensional Kan complex. -/
noncomputable def pt : X.Obj := (reflexiveObjUnique X.toReflexiveKanComplex).default

lemma eq_pt (a : X.Obj) : a = pt X := (reflexiveObjUnique X.toReflexiveKanComplex).uniq a

/-- The reflexive recursion: `E 0 = e`, `E (k + 1) = e ⋆ E k`. -/
noncomputable def E : ℕ → X.PathSpace (pt X) (pt X)
  | 0 => X.reflPath (pt X)
  | k + 1 => X.compPath (X.reflPath (pt X)) (E k)

@[simp] lemma E_zero : E X 0 = X.reflPath (pt X) := rfl

@[simp] lemma E_succ (k : ℕ) : E X (k + 1) = X.compPath (X.reflPath (pt X)) (E X k) := rfl

/-- The chosen composite depends only on the simplices of its factors. -/
lemma compPath_simplex_congr (Y : NKan) {a b c a' b' c' : Y.Obj}
    {p : Y.PathSpace a b} {q : Y.PathSpace b c} {p' : Y.PathSpace a' b'}
    {q' : Y.PathSpace b' c'} (hp : p.simplex = p'.simplex) (hq : q.simplex = q'.simplex) :
    (Y.compPath p q).simplex = (Y.compPath p' q').simplex := by
  have ha : a = a' := by rw [← p.source, ← p'.source, hp]
  have hb : b = b' := by rw [← p.target, ← p'.target, hp]
  have hc : c = c' := by rw [← q.target, ← q'.target, hq]
  subst ha hb hc
  obtain rfl : p = p' := NKan.pathSpace_ext hp
  obtain rfl : q = q' := NKan.pathSpace_ext hq
  rfl

/-- **A generating step is interpreted by the degenerate edge on its source.** -/
theorem betaEtaStep_simplex_source {M N : Term} (h : BetaEtaStep M N)
    (ρ : Valuation X.toReflexiveKanComplex) :
    (betaEtaStep_in_Theory1 X M N h ρ).simplex =
      (X.reflPath (interpret X.toReflexiveKanComplex ρ M)).simplex := rfl

/-- **A generating step is interpreted by the degenerate edge `e` at the unique object.** -/
theorem betaEtaStep_simplex {M N : Term} (h : BetaEtaStep M N)
    (ρ : Valuation X.toReflexiveKanComplex) :
    (betaEtaStep_in_Theory1 X M N h ρ).simplex = (X.reflPath (pt X)).simplex := by
  rw [betaEtaStep_simplex_source, eq_pt X (interpret X.toReflexiveKanComplex ρ M)]

/-- The same for an inverse step. -/
theorem betaEtaStepInv_simplex {M N : Term} (h : BetaEtaStep N M)
    (ρ : Valuation X.toReflexiveKanComplex) :
    (betaEtaStepInv_in_Theory1 X M N h ρ).simplex = (X.reflPath (pt X)).simplex := by
  change X.degen 0 0 (interpret X.toReflexiveKanComplex ρ M) = _
  rw [eq_pt X (interpret X.toReflexiveKanComplex ρ M)]
  rfl

/-- A root β-redex `(λM)N ⟶ M[N]` is interpreted by `e`. -/
theorem betaStep_root_simplex (M N : Term) (ρ : Valuation X.toReflexiveKanComplex) :
    (betaEtaStep_in_Theory1 X _ _ (BetaEtaStep.beta (BetaStep.beta M N)) ρ).simplex =
      (X.reflPath (pt X)).simplex :=
  betaEtaStep_simplex X _ ρ

/-- A root η-redex `λ. M 0 ⟶ M↓` is interpreted by `e`. -/
theorem etaStep_root_simplex (M : Term) (hM : ¬ Term.hasFreeVar 0 M = true)
    (ρ : Valuation X.toReflexiveKanComplex) :
    (betaEtaStep_in_Theory1 X _ _ (BetaEtaStep.eta (EtaStep.eta M hM)) ρ).simplex =
      (X.reflPath (pt X)).simplex :=
  betaEtaStep_simplex X _ ρ

/-- Terminal reflexivity is interpreted by `e = E 0`. -/
theorem reductionSeq_refl_simplex (M : Term) (ρ : Valuation X.toReflexiveKanComplex) :
    (reductionSeq_in_Theory1 X (ReductionSeq.refl M) ρ).simplex = (E X 0).simplex := by
  change X.degen 0 0 (interpret X.toReflexiveKanComplex ρ M) = _
  rw [eq_pt X (interpret X.toReflexiveKanComplex ρ M)]
  rfl

/-- One step of the archived interpreter: the step edge is the left factor. -/
theorem reductionSeq_step_simplex {M N P : Term} (s : BetaEtaStep M N) (rest : ReductionSeq N P)
    (ρ : Valuation X.toReflexiveKanComplex) :
    (reductionSeq_in_Theory1 X (ReductionSeq.step s rest) ρ).simplex =
      (X.compPath (betaEtaStep_in_Theory1 X M N s ρ) (reductionSeq_in_Theory1 X rest ρ)).simplex :=
  rfl

/-- **An actual list of `k` generating steps with terminal reflexivity is interpreted by
`E X k`**, where `E 0 = e` and `E (k + 1) = e ⋆ E k`. -/
theorem reductionSeq_simplex {M N : Term} (p : ReductionSeq M N)
    (ρ : Valuation X.toReflexiveKanComplex) :
    (reductionSeq_in_Theory1 X p ρ).simplex = (E X p.length).simplex := by
  induction p with
  | refl M => exact reductionSeq_refl_simplex X M ρ
  | step s rest ih =>
    change (X.compPath (betaEtaStep_in_Theory1 X _ _ s ρ) (reductionSeq_in_Theory1 X rest ρ)).simplex
      = (X.compPath (X.reflPath (pt X)) (E X rest.length)).simplex
    exact compPath_simplex_congr X.toKanComplex (betaEtaStep_simplex X s ρ) ih
  | stepInv s rest ih =>
    change (X.compPath (betaEtaStepInv_in_Theory1 X _ _ s ρ)
        (reductionSeq_in_Theory1 X rest ρ)).simplex
      = (X.compPath (X.reflPath (pt X)) (E X rest.length)).simplex
    exact compPath_simplex_congr X.toKanComplex (betaEtaStepInv_simplex X s ρ) ih

end SingleObject

/-! ### Concrete actual lists -/

open Term in
/-- The first term an actual list moves to (its source if it is `refl`). -/
def firstTarget : {M N : Term} → ReductionSeq M N → Term
  | M, _, .refl _ => M
  | _, _, .step (N := N) _ _ => N
  | _, _, .stepInv (N := N) _ _ => N

namespace Diamond

open Term

/-- `(I x)(I y)` with `x = var 0`, `y = var 1`. -/
def M : Term := app (app I (var 0)) (app I (var 1))
/-- The left redex contracted. -/
def N₁ : Term := app (var 0) (app I (var 1))
/-- The right redex contracted. -/
def N₂ : Term := app (app I (var 0)) (var 1)
/-- `x y`. -/
def P : Term := app (var 0) (var 1)

/-- Contract the left redex. -/
theorem s₁ : BetaEtaStep M N₁ := .beta (.appL (.beta (var 0) (var 0)))
/-- Then the right redex. -/
theorem t₁ : BetaEtaStep N₁ P := .beta (.appR (.beta (var 0) (var 1)))
/-- Contract the right redex. -/
theorem s₂ : BetaEtaStep M N₂ := .beta (.appR (.beta (var 0) (var 1)))
/-- Then the left redex. -/
theorem t₂ : BetaEtaStep N₂ P := .beta (.appL (.beta (var 0) (var 0)))

/-- Left redex first. -/
def route₁ : ReductionSeq M P := .step s₁ (.step t₁ (.refl P))
/-- Right redex first. -/
def route₂ : ReductionSeq M P := .step s₂ (.step t₂ (.refl P))

theorem route₁_length : route₁.length = 2 := rfl
theorem route₂_length : route₂.length = 2 := rfl

/-- The two actual lists are different (they pass through different terms). -/
theorem route₁_ne_route₂ : route₁ ≠ route₂ := by
  intro h
  have : firstTarget route₁ = firstTarget route₂ := congrArg firstTarget h
  exact absurd this (by decide)

/-- **The diamond**, built by the repository's `Homotopy2.ofDiamond` from the actual single
steps; its boundary is literally `route₁`, `route₂`. -/
def cell : Homotopy2 route₁ route₂ :=
  Homotopy2.ofDiamond (ReductionSeq.single s₁) (ReductionSeq.single s₂)
    (ReductionSeq.single t₁) (ReductionSeq.single t₂)

end Diamond

namespace Unbalanced

open Term

/-- `(λ_. t) (I I)` for a closed body `t` (de Bruijn: `t` does not mention the bound index). -/
def M (t : Term) : Term := app (lam t) (app I I)
/-- The inner redex `I I` contracted. -/
def N (t : Term) : Term := app (lam t) I

/-- Over `I`: the outer redex at once. -/
theorem outerI : BetaEtaStep (M I) I := .beta (.beta I (app I I))
/-- Over `I`: the inner redex first. -/
theorem innerI : BetaEtaStep (M I) (N I) := .beta (.appR (.beta (var 0) I))
/-- Over `I`: then the outer redex. -/
theorem outerI' : BetaEtaStep (N I) I := .beta (.beta I I)

/-- One step. -/
def route₁I : ReductionSeq (M I) I := .step outerI (.refl I)
/-- Two steps. -/
def route₂I : ReductionSeq (M I) I := .step innerI (.step outerI' (.refl I))

/-- The unbalanced diamond over `I`, by the repository's `Homotopy2.ofDiamond`. -/
def cellI : Homotopy2 route₁I route₂I :=
  Homotopy2.ofDiamond (ReductionSeq.single outerI) (ReductionSeq.single innerI)
    (ReductionSeq.refl I) (ReductionSeq.single outerI')

/-- Over `K`: the outer redex at once. -/
theorem outerK : BetaEtaStep (M K) K := .beta (.beta K (app I I))
/-- Over `K`: the inner redex first. -/
theorem innerK : BetaEtaStep (M K) (N K) := .beta (.appR (.beta (var 0) I))
/-- Over `K`: then the outer redex. -/
theorem outerK' : BetaEtaStep (N K) K := .beta (.beta K I)

/-- One step. -/
def route₁K : ReductionSeq (M K) K := .step outerK (.refl K)
/-- Two steps. -/
def route₂K : ReductionSeq (M K) K := .step innerK (.step outerK' (.refl K))

/-- The unbalanced diamond over `K`. -/
def cellK : Homotopy2 route₁K route₂K :=
  Homotopy2.ofDiamond (ReductionSeq.single outerK) (ReductionSeq.single innerK)
    (ReductionSeq.refl K) (ReductionSeq.single outerK')

theorem route₁I_length : route₁I.length = 1 := rfl
theorem route₂I_length : route₂I.length = 2 := rfl
theorem route₁K_length : route₁K.length = 1 := rfl
theorem route₂K_length : route₂K.length = 2 := rfl

/-- The sources are in the classes of `I` and `K`. -/
theorem M_I_conv : BetaEtaConv (M I) I := (ReductionSeq.toBetaEtaConv route₁I)
theorem M_K_conv : BetaEtaConv (M K) K := (ReductionSeq.toBetaEtaConv route₁K)

end Unbalanced

/-! ## 2. The trivial comparison of equal parallel paths -/

/-- The fixed convention: the reflexive `2`-cell on `m`, with its `d₁` face transported along
`h : m = n`. -/
def eqPath2 {Y : NKan} {a b : Y.Obj} {m n : Y.PathSpace a b} (h : m = n) : Y.Path2 m n :=
  h ▸ Y.reflPath2 m

@[simp] lemma eqPath2_rfl {Y : NKan} {a b : Y.Obj} (m : Y.PathSpace a b) :
    eqPath2 (rfl : m = m) = Y.reflPath2 m := rfl

/-- Strict maps carry the trivial comparison to the trivial comparison. -/
lemma Hom.path2_eqPath2 {Y Z : NKan} (F : NKan.Hom Y Z) {a b : Y.Obj} {m n : Y.PathSpace a b}
    (h : m = n) : F.path2 (eqPath2 h) = eqPath2 (congrArg F.path h) := by
  subst h
  exact F.path2_refl m

/-! ## 3. `K(A, 2)` with a constant composition choice -/

section KA2c

variable (A : Type) [AddCommGroup A]

lemma ofLabel_faces (c : A) (Λ : Horn (KA2Kan A).toSimplicialSet 1 1) {i : ℕ} (_hi : i ≤ 2)
    (hmi : i ≠ 1) : (KA2Kan A).face 1 i (KA2.ofLabel.{0} c) = Λ.facet i hmi :=
  Subsingleton.elim (α := (KA2Kan A).Simplex 1) _ _

/-- `K(A, 2)` whose chosen inner `2`-horn filler is the triangle with label `c` (every other
chosen filler is the classical one of `KA2Kan A`). -/
noncomputable def KA2c (c : A) : NKan :=
  NKan.withInnerFill (KA2Kan A) (fun _ => KA2.ofLabel.{0} c)
    (fun Λ _ hi hmi => ofLabel_faces A c Λ hi hmi)

/-- The label of the classically chosen composition triangle of `KA2Kan A`. -/
noncomputable def classicalChoice : A :=
  KA2Kan.val ((KA2Kan A).compSimplex ((KA2Kan A).reflPath (KA2Kan.vertex A))
    ((KA2Kan A).reflPath (KA2Kan.vertex A)))

/-- Replacing the inner filler by the one already chosen changes nothing. -/
theorem withInnerFill_eq_self (Y : NKan) (f : Horn Y.toSimplicialSet 1 1 → Y.Simplex 2)
    (hf : ∀ (Λ : Horn Y.toSimplicialSet 1 1) {i : ℕ} (_hi : i ≤ 2) (hmi : i ≠ 1),
      Y.face 1 i (f Λ) = Λ.facet i hmi)
    (h : ∀ Λ, Y.fill Λ = f Λ) : NKan.withInnerFill Y f hf = Y := by
  obtain ⟨S, fill, spec⟩ := Y
  unfold NKan.withInnerFill
  dsimp only
  congr 1
  funext n m Λ
  match n, m, Λ with
  | 1, 1, Λ => exact (h Λ).symm
  | 0, _, _ => rfl
  | 1, 0, _ => rfl
  | 1, _ + 2, _ => rfl
  | _ + 2, _, _ => rfl

/-- **Normalization of the classical choice**: all inner horns of `K(A, 2)` coincide, so the
classically chosen `KA2Kan A` is `KA2c A c₀` for the constant `c₀ = classicalChoice A`. -/
theorem KA2Kan_eq_KA2c : KA2Kan A = KA2c A (classicalChoice A) := by
  refine (withInnerFill_eq_self _ _ _ fun Λ => ?_).symm
  have hΛ : Λ = (KA2Kan A).compHorn ((KA2Kan A).reflPath (KA2Kan.vertex A))
      ((KA2Kan A).reflPath (KA2Kan.vertex A)) :=
    NKan.horn_ext fun i hi => Subsingleton.elim (α := (KA2Kan A).Simplex 1) _ _
  subst hΛ
  refine KA2.eq_of_val2 ?_
  rw [KA2.val2_ofLabel]
  rfl

namespace KA2c

variable {A} {c : A}

instance : Unique (KA2c A c).Obj where
  default := KA2Kan.vertex A
  uniq _ := Subsingleton.elim (α := (KA2Kan A).Obj) _ _

instance subsingleton_simplex1 : Subsingleton ((KA2c A c).Simplex 1) :=
  KA2Kan.subsingleton_simplex1 (A := A)

/-- All parallel paths are equal (edges are unique). -/
lemma path_eq {a b : (KA2c A c).Obj} (m n : (KA2c A c).PathSpace a b) : m = n :=
  NKan.pathSpace_ext (Subsingleton.elim _ _)

/-- The label of a `2`-simplex. -/
def val (x : (KA2c A c).Simplex 2) : A := KA2.val2 x

lemma val_cocycle (x : (KA2c A c).Simplex 3) :
    val ((KA2c A c).face 2 0 x) - val ((KA2c A c).face 2 1 x) + val ((KA2c A c).face 2 2 x) -
      val ((KA2c A c).face 2 3 x) = 0 :=
  KA2Kan.val_cocycle (A := A) x

lemma val_degen (j : ℕ) (hj : j ≤ 1) (y : (KA2c A c).Simplex 1) :
    val ((KA2c A c).degen 1 j y) = 0 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact KA2Kan.val_degen10 (A := A) y
  · exact KA2Kan.val_degen11 (A := A) y

@[simp] lemma val_reflPath2 {a b : (KA2c A c).Obj} (p : (KA2c A c).PathSpace a b) :
    val ((KA2c A c).reflPath2 p).simplex = 0 := val_degen 1 le_rfl _

@[simp] lemma val_sourceDegenerateTriangle {a b : (KA2c A c).Obj}
    (p : (KA2c A c).PathSpace a b) :
    val ((KA2c A c).sourceDegenerateTriangle p).simplex = 0 := val_degen 0 (by omega) _

@[simp] lemma val_eqPath2 {a b : (KA2c A c).Obj} {m n : (KA2c A c).PathSpace a b}
    (h : m = n) : val (eqPath2 h).simplex = 0 := by
  subst h
  exact val_reflPath2 m

/-- **The chosen composition triangle carries the constant `c`.** -/
@[simp] theorem val_compTriangle {a b d : (KA2c A c).Obj} (p : (KA2c A c).PathSpace a b)
    (q : (KA2c A c).PathSpace b d) : val ((KA2c A c).compTriangle p q).simplex = c :=
  KA2.val2_ofLabel c

theorem val_fill_face1 (Λ : Horn (KA2c A c).toSimplicialSet 2 1) :
    val ((KA2c A c).face 2 1 ((KA2c A c).fill Λ)) =
      val (Λ.facet 0 (by omega)) + val (Λ.facet 2 (by omega)) - val (Λ.facet 3 (by omega)) := by
  have hc := val_cocycle ((KA2c A c).fill Λ)
  rw [(KA2c A c).fill_spec Λ (i := 0) (by omega) (by omega),
    (KA2c A c).fill_spec Λ (i := 2) (by omega) (by omega),
    (KA2c A c).fill_spec Λ (i := 3) (by omega) (by omega)] at hc
  lin_from hc

theorem val_fill_face2 (Λ : Horn (KA2c A c).toSimplicialSet 2 2) :
    val ((KA2c A c).face 2 2 ((KA2c A c).fill Λ)) =
      val (Λ.facet 1 (by omega)) + val (Λ.facet 3 (by omega)) - val (Λ.facet 0 (by omega)) := by
  have hc := val_cocycle ((KA2c A c).fill Λ)
  rw [(KA2c A c).fill_spec Λ (i := 0) (by omega) (by omega),
    (KA2c A c).fill_spec Λ (i := 1) (by omega) (by omega),
    (KA2c A c).fill_spec Λ (i := 3) (by omega) (by omega)] at hc
  lin_from hc

@[simp] theorem val_trianglePath2 {u v w : (KA2c A c).Obj} {p : (KA2c A c).PathSpace u v}
    {m n : (KA2c A c).PathSpace u w} {q : (KA2c A c).PathSpace v w}
    (τ₁ : (KA2c A c).Triangle p m q) (τ₂ : (KA2c A c).Triangle p n q) :
    val ((KA2c A c).trianglePath2 τ₁ τ₂).simplex = val τ₂.simplex - val τ₁.simplex := by
  change val ((KA2c A c).face 2 1 ((KA2c A c).fill ((KA2c A c).triangleComparisonHorn τ₁ τ₂)))
    = _
  rw [val_fill_face1]
  simp only [KanComplex.triangleComparisonHorn, Nat.reduceEqDiff, ↓reduceDIte, val_reflPath2,
    zero_add]

@[simp] theorem val_symmPath2 {u v : (KA2c A c).Obj} {p q : (KA2c A c).PathSpace u v}
    (α : (KA2c A c).Path2 p q) : val ((KA2c A c).symmPath2 α).simplex = -val α.simplex := by
  unfold KanComplex.symmPath2
  dsimp only
  rw [val_fill_face1]
  simp only [Nat.reduceEqDiff, ↓reduceDIte, val_reflPath2, zero_add, zero_sub]

@[simp] theorem val_transPath2 {u v : (KA2c A c).Obj} {p q r : (KA2c A c).PathSpace u v}
    (α : (KA2c A c).Path2 p q) (β : (KA2c A c).Path2 q r) :
    val ((KA2c A c).transPath2 α β).simplex = val α.simplex + val β.simplex := by
  unfold KanComplex.transPath2
  dsimp only
  rw [val_fill_face2]
  simp only [Nat.reduceEqDiff, ↓reduceDIte, val_reflPath2, sub_zero]
  abel

@[simp] theorem val_whiskerLeftPath2 {t u v : (KA2c A c).Obj} (r : (KA2c A c).PathSpace t u)
    {p q : (KA2c A c).PathSpace u v} (α : (KA2c A c).Path2 p q) :
    val ((KA2c A c).whiskerLeftPath2 r α).simplex = val α.simplex := by
  change val ((KA2c A c).face 2 1 ((KA2c A c).fill ((KA2c A c).whiskerLeftHorn r α))) = _
  rw [val_fill_face1]
  simp only [KanComplex.whiskerLeftHorn, Nat.reduceEqDiff, ↓reduceDIte, val_compTriangle]
  abel

/-- A native `Path3` forces equal labels. -/
theorem val_eq_of_path3 {u v : (KA2c A c).Obj} {p q : (KA2c A c).PathSpace u v}
    {α β : (KA2c A c).Path2 p q} (h : (KA2c A c).Path3 α β) : val α.simplex = val β.simplex := by
  have hc := val_cocycle h.simplex
  rw [h.face0, h.face1, h.face2, h.face3, val_reflPath2, val_reflPath2] at hc
  lin_from hc

/-- The same path, in `KA2Kan A` (same simplicial set). -/
def toPath {u v : (KA2c A c).Obj} (p : (KA2c A c).PathSpace u v) : (KA2Kan A).PathSpace u v :=
  ⟨p.simplex, p.source, p.target⟩

/-- The same `2`-cell, in `KA2Kan A`. -/
def toPath2 {u v : (KA2c A c).Obj} {p q : (KA2c A c).PathSpace u v} (α : (KA2c A c).Path2 p q) :
    (KA2Kan A).Path2 (toPath p) (toPath q) :=
  ⟨α.simplex, α.face0, α.face1, α.face2⟩

/-- Equal labels give an explicit `Path3` (the one of `KA2Kan.path3OfVal`). -/
def path3OfVal {u v : (KA2c A c).Obj} {p q : (KA2c A c).PathSpace u v}
    (α β : (KA2c A c).Path2 p q) (h : val α.simplex = val β.simplex) :
    (KA2c A c).Path3 α β :=
  let η := KA2Kan.path3OfVal (toPath2 α) (toPath2 β) h
  ⟨η.simplex, η.face0, η.face1, η.face2, η.face3⟩

/-- **Exact `Path3` labels.** -/
theorem nonempty_path3_iff {u v : (KA2c A c).Obj} {p q : (KA2c A c).PathSpace u v}
    (α β : (KA2c A c).Path2 p q) :
    Nonempty ((KA2c A c).Path3 α β) ↔ val α.simplex = val β.simplex :=
  ⟨fun ⟨h⟩ => val_eq_of_path3 h, fun h => ⟨path3OfVal α β h⟩⟩

/-- The `2`-cell carrying an arbitrary label. -/
def mkPath2 {u v : (KA2c A c).Obj} (p q : (KA2c A c).PathSpace u v) (n : A) :
    (KA2c A c).Path2 p q :=
  let α := KA2Kan.mkPath2 (toPath p) (toPath q) n
  ⟨α.simplex, α.face0, α.face1, α.face2⟩

@[simp] lemma val_mkPath2 {u v : (KA2c A c).Obj} (p q : (KA2c A c).PathSpace u v) (n : A) :
    val (mkPath2 p q n).simplex = n := KA2Kan.val_mkPath2 (toPath p) (toPath q) n

/-- A comparison is trivial iff its label vanishes. -/
theorem trivial_iff {u v : (KA2c A c).Obj} {p q : (KA2c A c).PathSpace u v}
    (ω : (KA2c A c).Path2 p q) (h : p = q) :
    Nonempty ((KA2c A c).Path3 ω (eqPath2 h)) ↔ val ω.simplex = 0 := by
  rw [nonempty_path3_iff, val_eqPath2]

end KA2c

/-- The single-object extensional model on `KA2c A c`. -/
@[reducible] noncomputable def KA2E (c : A) : ExtensionalKanComplex :=
  extensionalOfUnique (KA2c A c)

end KA2c

/-! ### Labels of the archived interpretation in `KA2E A c` -/

section Labels

variable {A : Type} [AddCommGroup A] {c : A}

open KA2c

/-- An equality-generated `2`-conversion carries `0`. -/
theorem val_ofEq {M N : Term} {α β : Theory1 (KA2E A c) M N} (h : α = β)
    (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    val ((Theory2.ofEq (KA2E A c) h) ρ).simplex = 0 := by
  cases h
  exact val_reflPath2 (c := c) _

/-- The archived comparison of a composite of two equality edges with the one-shot equality
edge carries `-c`. -/
theorem val_ofTheoryEqTrans {L M N : Term} (hLM : TheoryEq (KA2E A c) L M)
    (hMN : TheoryEq (KA2E A c) M N) (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    val ((Theory2.ofTheoryEqTrans (KA2E A c) hLM hMN) ρ).simplex = -c := by
  change val ((KA2c A c).symmPath2 ((KA2c A c).trianglePath2
    (theoryEqTransTriangle (KA2E A c) hLM hMN ρ) ((KA2c A c).compTriangle _ _))).simplex = -c
  erw [val_symmPath2, val_trianglePath2, val_compTriangle]
  have : val (theoryEqTransTriangle (KA2E A c) hLM hMN ρ).simplex = 0 :=
    val_degen (c := c) 0 (by omega) _
  rw [this, sub_zero]

/-- **The archived structural-versus-one-shot comparison of an actual list `p` carries
`-(p.length • c)`.** -/
theorem val_reductionSeq_in_eq {M N : Term} (p : ReductionSeq M N)
    (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    val ((reductionSeq_in_eq_in_Theory2 (KA2E A c) p) ρ).simplex = -(p.length • c) := by
  induction p with
  | refl M =>
    rw [reductionSeq_in_eq_in_Theory2]
    erw [val_ofEq]
    simp [ReductionSeq.length]
  | step s rest ih =>
    rw [reductionSeq_in_eq_in_Theory2]
    change val ((KA2c A c).transPath2 ((KA2c A c).whiskerLeftPath2 _ _) _).simplex = _
    erw [val_transPath2, val_whiskerLeftPath2, val_ofTheoryEqTrans, ih]
    simp only [ReductionSeq.length, succ_nsmul]
    abel
  | stepInv s rest ih =>
    rw [reductionSeq_in_eq_in_Theory2]
    change val ((KA2c A c).transPath2 ((KA2c A c).whiskerLeftPath2 _ _) _).simplex = _
    erw [val_transPath2, val_whiskerLeftPath2, val_ofTheoryEqTrans, ih]
    simp only [ReductionSeq.length, succ_nsmul]
    abel

/-- **The archived interpretation of a diamond carries the difference of the lengths times
`c`.** -/
theorem val_diamond {M N₁ N₂ P : Term} (p₁ : ReductionSeq M N₁) (p₂ : ReductionSeq M N₂)
    (q₁ : ReductionSeq N₁ P) (q₂ : ReductionSeq N₂ P)
    (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    val ((homotopy2_in_Theory2 (KA2E A c) (Homotopy2.ofDiamond p₁ p₂ q₁ q₂)) ρ).simplex =
      (ReductionSeq.concat p₂ q₂).length • c - (ReductionSeq.concat p₁ q₁).length • c := by
  change val ((KA2c A c).transPath2 _ ((KA2c A c).transPath2 _ ((KA2c A c).symmPath2 _))).simplex
    = _
  erw [val_transPath2, val_transPath2, val_symmPath2, val_reductionSeq_in_eq, val_reductionSeq_in_eq, val_ofEq]
  abel

/-- **Diamond criterion**: the interpreted diamond is trivial (joined by a `Path3` to the
trivial comparison of the two equal interpreted paths) iff the length difference times `c`
vanishes. -/
theorem diamond_trivial_iff {M N₁ N₂ P : Term} (p₁ : ReductionSeq M N₁)
    (p₂ : ReductionSeq M N₂) (q₁ : ReductionSeq N₁ P) (q₂ : ReductionSeq N₂ P)
    (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    Nonempty ((KA2E A c).Path3
        ((homotopy2_in_Theory2 (KA2E A c) (Homotopy2.ofDiamond p₁ p₂ q₁ q₂)) ρ)
        (eqPath2 (Y := KA2c A c) (path_eq _ _))) ↔
      (ReductionSeq.concat p₂ q₂).length • c - (ReductionSeq.concat p₁ q₁).length • c = 0 := by
  rw [← val_diamond p₁ p₂ q₁ q₂ ρ]
  exact trivial_iff (c := c) _ _

/-- The structural-versus-one-shot comparison of a list is trivial iff `p.length • c = 0`. -/
theorem reductionSeq_in_eq_trivial_iff {M N : Term} (p : ReductionSeq M N)
    (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    Nonempty ((KA2E A c).Path3 ((reductionSeq_in_eq_in_Theory2 (KA2E A c) p) ρ)
        (eqPath2 (Y := KA2c A c) (path_eq _ _))) ↔ p.length • c = 0 := by
  refine (trivial_iff (c := c) _ _).trans ?_
  erw [val_reductionSeq_in_eq]
  exact neg_eq_zero

/-- The balanced diamond is trivial, for every coefficient group and every constant choice. -/
theorem Diamond.cell_trivial (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    Nonempty ((KA2E A c).Path3 ((homotopy2_in_Theory2 (KA2E A c) Diamond.cell) ρ)
        (eqPath2 (Y := KA2c A c) (path_eq _ _))) :=
  (diamond_trivial_iff (c := c) _ _ _ _ ρ).2 (sub_self _)

/-- The unbalanced diamond over `I` is trivial iff `c = 0`. -/
theorem Unbalanced.cellI_trivial_iff (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    Nonempty ((KA2E A c).Path3 ((homotopy2_in_Theory2 (KA2E A c) Unbalanced.cellI) ρ)
        (eqPath2 (Y := KA2c A c) (path_eq _ _))) ↔ c = 0 := by
  refine (diamond_trivial_iff (c := c) _ _ _ _ ρ).trans ?_
  change 2 • c - 1 • c = 0 ↔ _
  rw [two_nsmul, one_nsmul, add_sub_cancel_right]

/-- The unbalanced diamond over `K` is trivial iff `c = 0`. -/
theorem Unbalanced.cellK_trivial_iff (ρ : Valuation (KA2E A c).toReflexiveKanComplex) :
    Nonempty ((KA2E A c).Path3 ((homotopy2_in_Theory2 (KA2E A c) Unbalanced.cellK) ρ)
        (eqPath2 (Y := KA2c A c) (path_eq _ _))) ↔ c = 0 := by
  refine (diamond_trivial_iff (c := c) _ _ _ _ ρ).trans ?_
  change 2 • c - 1 • c = 0 ↔ _
  rw [two_nsmul, one_nsmul, add_sub_cancel_right]

end Labels

/-! ## 4. Disjoint unions of native Kan complexes -/

section Sigma

variable {D : Type} (K : D → NKan)

/-- The disjoint union of a family of native simplicial sets: simplices are pairs. -/
def sigmaSSet : ExtensionalKan.SimplicialSet where
  Simplex n := Σ d, (K d).Simplex n
  face n i x := ⟨x.1, (K x.1).face n i x.2⟩
  degen n i x := ⟨x.1, (K x.1).degen n i x.2⟩
  face_degen0_eq σ := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).face_degen0_eq y)
  face_degen0_succ σ := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).face_degen0_succ y)
  face_face n σ {i j} hij hj := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).face_face n y hij hj)
  face_degen_lt n σ {i j} hij hj := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).face_degen_lt n y hij hj)
  face_degen_eq n σ {i} hi := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).face_degen_eq n y hi)
  face_degen_succ n σ {i} hi := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).face_degen_succ n y hi)
  face_degen_gt n σ {i j} hij hi := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).face_degen_gt n y hij hi)
  degen_degen n σ {i j} hij hj := by
    obtain ⟨d, y⟩ := σ; exact congrArg (Sigma.mk d) ((K d).degen_degen n y hij hj)

variable {K}

/-- A facet index different from `m` (and at most `1`). -/
def i0 (m : ℕ) : ℕ := if m = 0 then 1 else 0

lemma i0_ne (m : ℕ) : i0 m ≠ m := by unfold i0; split <;> omega

lemma i0_le (n m : ℕ) : i0 m ≤ n + 1 := by unfold i0; split <;> omega

/-- The component of a horn (read off one of its facets). -/
def hornComp {n m : ℕ} (Λ : Horn (sigmaSSet K) n m) : D := (Λ.facet (i0 m) (i0_ne m)).1

/-- **All facets of a horn lie in the same component**: for `n = 0` there is only one facet
(`1`-horns), for `n ≥ 1` the horn compatibility glues the facets pairwise. -/
theorem hornComp_facet {n m : ℕ} (Λ : Horn (sigmaSSet K) n m) {i : ℕ} (hi : i ≤ n + 1)
    (hmi : i ≠ m) : (Λ.facet i hmi).1 = hornComp Λ := by
  have hm := Λ.missing_le
  unfold hornComp
  by_cases h : i = i0 m
  · subst h; rfl
  cases n with
  | zero => exfalso; unfold i0 at h; split at h <;> omega
  | succ k =>
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact (congrArg Sigma.fst (Λ.compatibility hi (i0_le _ m) hmi (i0_ne m) hlt)).symm
    · have h' := congrArg Sigma.fst (Λ.compatibility (i0_le _ m) hi (i0_ne m) hmi hgt)
      exact h'

/-- A pair, read in a given component. -/
def sigmaCast {n : ℕ} {d : D} (x : (sigmaSSet K).Simplex n) (h : x.1 = d) : (K d).Simplex n :=
  h ▸ x.2

lemma sigma_eta {n : ℕ} {d : D} (x : (sigmaSSet K).Simplex n) (h : x.1 = d) :
    (⟨d, sigmaCast x h⟩ : (sigmaSSet K).Simplex n) = x := by
  obtain ⟨d', y⟩ := x
  subst h
  rfl

lemma mk_inj {n : ℕ} {d : D} {y z : (K d).Simplex n}
    (h : (⟨d, y⟩ : (sigmaSSet K).Simplex n) = ⟨d, z⟩) : y = z :=
  eq_of_heq (Sigma.mk.inj h).2

open Classical in
/-- A facet read in the component of the horn (an arbitrary facet of that component for
out-of-range indices, which never occur in horn conditions). -/
noncomputable def restrictFacet {n m : ℕ} (Λ : Horn (sigmaSSet K) n m) (i : ℕ) (hmi : i ≠ m) :
    (K (hornComp Λ)).Simplex n :=
  if h : (Λ.facet i hmi).1 = hornComp Λ then sigmaCast _ h
  else sigmaCast (Λ.facet (i0 m) (i0_ne m)) rfl

lemma restrictFacet_eq {n m : ℕ} (Λ : Horn (sigmaSSet K) n m) {i : ℕ} (hi : i ≤ n + 1)
    (hmi : i ≠ m) : restrictFacet Λ i hmi = sigmaCast _ (hornComp_facet Λ hi hmi) :=
  dite_eq_left _

lemma sigma_restrictFacet {n m : ℕ} (Λ : Horn (sigmaSSet K) n m) {i : ℕ} (hi : i ≤ n + 1)
    (hmi : i ≠ m) :
    (⟨hornComp Λ, restrictFacet Λ i hmi⟩ : (sigmaSSet K).Simplex n) = Λ.facet i hmi := by
  rw [restrictFacet_eq Λ hi hmi]
  exact sigma_eta _ _

/-- The horn read in its component. -/
noncomputable def hornRestrict {n m : ℕ} (Λ : Horn (sigmaSSet K) n m) :
    Horn (K (hornComp Λ)).toSimplicialSet n m where
  missing_le := Λ.missing_le
  facet := restrictFacet Λ
  compatibility := by
    cases n with
    | zero => trivial
    | succ k =>
      intro i j hi hj hmi hmj hij
      apply mk_inj (K := K)
      change (sigmaSSet K).face k i ⟨hornComp Λ, restrictFacet Λ j hmj⟩ =
        (sigmaSSet K).face k (j - 1) ⟨hornComp Λ, restrictFacet Λ i hmi⟩
      rw [sigma_restrictFacet Λ hj hmj, sigma_restrictFacet Λ hi hmi]
      exact Λ.compatibility hi hj hmi hmj hij

variable (K)

/-- **The disjoint union is a native Kan complex**: every horn is filled in its component. -/
noncomputable def sigmaKan : NKan where
  toSimplicialSet := sigmaSSet K
  fill := fun Λ => ⟨hornComp Λ, (K (hornComp Λ)).fill (hornRestrict Λ)⟩
  fill_spec := by
    intro n m Λ i hi hmi
    change (⟨hornComp Λ, (K _).face _ i ((K _).fill (hornRestrict Λ))⟩ :
      (sigmaSSet K).Simplex _) = _
    rw [(K _).fill_spec (hornRestrict Λ) hi hmi]
    exact sigma_restrictFacet Λ hi hmi

variable {K}

theorem sigmaKan_fill_spec {n m : ℕ} (Λ : Horn (sigmaKan K).toSimplicialSet n m) {i : ℕ}
    (hi : i ≤ n + 1) (hmi : i ≠ m) : (sigmaKan K).face n i ((sigmaKan K).fill Λ) = Λ.facet i hmi :=
  (sigmaKan K).fill_spec Λ hi hmi

/-- **`1`-horns are filled**: every vertex of a horn `Λ[1, i]` is the corresponding endpoint of
the chosen edge, which lies in the component of that vertex. -/
theorem sigmaKan_oneHorn {m : ℕ} (Λ : Horn (sigmaKan K).toSimplicialSet 0 m) :
    ((sigmaKan K).fill Λ).1 = (Λ.facet (i0 m) (i0_ne m)).1 ∧
      ∀ {i : ℕ} (_ : i ≤ 1) (hmi : i ≠ m), (sigmaKan K).face 0 i ((sigmaKan K).fill Λ) =
        Λ.facet i hmi :=
  ⟨rfl, fun hi hmi => (sigmaKan K).fill_spec Λ hi hmi⟩

variable (K)

/-- The inclusion of a component, a strict map (it preserves the chosen fillers). -/
noncomputable def ι (d : D) : NKan.Hom (K d) (sigmaKan K) where
  map _ y := ⟨d, y⟩
  map_face _ _ _ _ := rfl
  map_degen _ _ _ _ := rfl
  map_fill Λ := by
    have h : hornRestrict (NKan.hornMap (L := sigmaKan K)
        (fun _ y => (⟨d, y⟩ : (sigmaSSet K).Simplex _)) (fun _ _ _ _ => rfl) Λ) = Λ :=
      NKan.horn_ext fun i hi => by
        exact dite_eq_left rfl
    change (⟨d, (K d).fill Λ⟩ : (sigmaSSet K).Simplex _) = ⟨d, (K d).fill _⟩
    rw [h]

variable {K}

/-- **Comparison cells between included paths come from the component.** -/
theorem path2_of_iota (d : D) {a b : (K d).Obj} {p q : (K d).PathSpace a b}
    (ω : (sigmaKan K).Path2 ((ι K d).path p) ((ι K d).path q)) :
    ∃ α : (K d).Path2 p q, (ι K d).path2 α = ω := by
  obtain ⟨⟨d', y⟩, f0, f1, f2⟩ := ω
  have hd : d' = d := congrArg Sigma.fst f1
  subst hd
  exact ⟨⟨y, mk_inj f0, mk_inj f1, mk_inj f2⟩, rfl⟩

/-- **`Path3` is reflected by the inclusion of a component.** -/
theorem nonempty_path3_iota_iff (d : D) {a b : (K d).Obj} {p q : (K d).PathSpace a b}
    (α β : (K d).Path2 p q) :
    Nonempty ((sigmaKan K).Path3 ((ι K d).path2 α) ((ι K d).path2 β)) ↔
      Nonempty ((K d).Path3 α β) := by
  refine ⟨fun ⟨η⟩ => ?_, fun ⟨η⟩ => ⟨(ι K d).path3 η⟩⟩
  obtain ⟨⟨d', y⟩, f0, f1, f2, f3⟩ := η
  have hd : d' = d := congrArg Sigma.fst f1
  subst hd
  exact ⟨⟨y, mk_inj f0, mk_inj f1, mk_inj f2, mk_inj f3⟩⟩

/-- With one vertex in each component, the vertices of the disjoint union are the index set. -/
def vertexEquiv [∀ d, Unique (K d).Obj] : (sigmaKan K).Obj ≃ D where
  toFun x := x.1
  invFun d := ⟨d, default⟩
  left_inv x := by
    obtain ⟨d, y⟩ := x
    exact congrArg (Sigma.mk d) (Unique.uniq _ y).symm
  right_inv _ := rfl

end Sigma

/-! ## 5. The disjoint union of `K(A_d, 2)` over βη-classes -/

section TermIndexed

variable (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d)

/-- `⊔_{d ∈ TM} K(A_d, 2)` with constant composition choices `c d`. -/
noncomputable abbrev TKan : NKan := sigmaKan (fun d => KA2c (A d) (c d))

/-- The vertex over a class. -/
noncomputable def vertex (d : TM) : (TKan A c).Obj := ⟨d, default⟩

/-- **Vertices are the βη-classes.** -/
noncomputable def tVertexEquiv : (TKan A c).Obj ≃ TM :=
  vertexEquiv (K := fun d => KA2c (A d) (c d))

@[simp] lemma tVertexEquiv_vertex (d : TM) : tVertexEquiv A c (vertex A c d) = d := rfl

/-- The vertex of the admissible term-model interpretation of `M` (generic valuation). -/
noncomputable def termVertex (M : Term) : (TKan A c).Obj :=
  vertex A c (termModel.den M generic)

/-- **The vertex of `M` is its βη-class.** -/
theorem vertexEquiv_termVertex (M : Term) : tVertexEquiv A c (termVertex A c M) = cls M :=
  termModel_den_generic M

/-- **Two terms have the same vertex iff they are βη-convertible.** -/
theorem termVertex_eq_iff (M N : Term) :
    termVertex A c M = termVertex A c N ↔ BetaEtaConv M N := by
  rw [← (tVertexEquiv A c).injective.eq_iff, vertexEquiv_termVertex, vertexEquiv_termVertex,
    cls_eq_iff]

/-- At an arbitrary valuation of the term model. -/
theorem vertexEquiv_den (M : Term) (ρ : ℕ → TM) :
    tVertexEquiv A c (vertex A c (termModel.den M ρ)) = cls (inst (rep ρ) M) :=
  termModel_den M ρ

/-- An actual reduction list, interpreted in the single-object fibre over `[M]` and included. -/
noncomputable def listPath {M N : Term} (p : ReductionSeq M N)
    (ρ : Valuation (KA2E (A (cls M)) (c (cls M))).toReflexiveKanComplex) :
    (TKan A c).PathSpace ((ι _ (cls M)).obj (interpret _ ρ M)) ((ι _ (cls M)).obj (interpret _ ρ N)) :=
  (ι (fun d => KA2c (A d) (c d)) (cls M)).path (reductionSeq_in_Theory1 _ p ρ)

theorem listPath_source {M N : Term} (_p : ReductionSeq M N)
    (ρ : Valuation (KA2E (A (cls M)) (c (cls M))).toReflexiveKanComplex) :
    (ι (fun d => KA2c (A d) (c d)) (cls M)).obj (interpret _ ρ M) = termVertex A c M :=
  (tVertexEquiv A c).injective ((vertexEquiv_termVertex A c M).symm)

theorem listPath_target {M N : Term} (p : ReductionSeq M N)
    (ρ : Valuation (KA2E (A (cls M)) (c (cls M))).toReflexiveKanComplex) :
    (ι (fun d => KA2c (A d) (c d)) (cls M)).obj (interpret _ ρ N) = termVertex A c N := by
  refine (tVertexEquiv A c).injective ?_
  rw [vertexEquiv_termVertex]
  exact cls_eq_iff.2 (ReductionSeq.toBetaEtaConv p)

/-- The included list is `E k` of the fibre, as a simplex. -/
theorem listPath_simplex {M N : Term} (p : ReductionSeq M N)
    (ρ : Valuation (KA2E (A (cls M)) (c (cls M))).toReflexiveKanComplex) :
    (listPath A c p ρ).simplex = ⟨cls M, (E (KA2E (A (cls M)) (c (cls M))) p.length).simplex⟩ :=
  congrArg (Sigma.mk (cls M)) (reductionSeq_simplex _ p ρ)

/-- **Diamond criterion in the total space**: the included interpreted diamond is trivial iff
the length difference times `c [M]` vanishes. -/
theorem diamond_trivial_iff_total {M N₁ N₂ P : Term} (p₁ : ReductionSeq M N₁)
    (p₂ : ReductionSeq M N₂) (q₁ : ReductionSeq N₁ P) (q₂ : ReductionSeq N₂ P)
    (ρ : Valuation (KA2E (A (cls M)) (c (cls M))).toReflexiveKanComplex) :
    Nonempty ((TKan A c).Path3
        ((ι (fun d => KA2c (A d) (c d)) (cls M)).path2
          ((homotopy2_in_Theory2 _ (Homotopy2.ofDiamond p₁ p₂ q₁ q₂)) ρ))
        ((ι (fun d => KA2c (A d) (c d)) (cls M)).path2
          (eqPath2 (Y := KA2c (A (cls M)) (c (cls M))) (KA2c.path_eq _ _)))) ↔
      (ReductionSeq.concat p₂ q₂).length • c (cls M) -
        (ReductionSeq.concat p₁ q₁).length • c (cls M) = 0 :=
  (nonempty_path3_iota_iff _ _ _).trans (diamond_trivial_iff p₁ p₂ q₁ q₂ ρ)

end TermIndexed

/-! ### The unbalanced diamond in the total space, at the class of `I` or `K` -/

section TotalUnbalanced

variable (A : TM → Type) [∀ d, AddCommGroup (A d)] (c : ∀ d, A d)

/-- The source of the unbalanced diamond over `I` has the vertex of `I`. -/
theorem termVertex_M_I : termVertex A c (Unbalanced.M Term.I) = termVertex A c Term.I :=
  (termVertex_eq_iff A c _ _).2 Unbalanced.M_I_conv

/-- The source of the unbalanced diamond over `K` has the vertex of `K`. -/
theorem termVertex_M_K : termVertex A c (Unbalanced.M Term.K) = termVertex A c Term.K :=
  (termVertex_eq_iff A c _ _).2 Unbalanced.M_K_conv

/-- `[I] ≠ [K]`, hence the two vertices differ (Church–Rosser). -/
theorem termVertex_I_ne_K : termVertex A c Term.I ≠ termVertex A c Term.K := fun h =>
  I_not_conv_K ((termVertex_eq_iff A c _ _).1 h)

/-- The unbalanced diamond, interpreted in the fibre over `d` and included in the total space,
is trivial iff `c d = 0`. -/
theorem unbalancedI_total_iff (d : TM)
    (ρ : Valuation (KA2E (A d) (c d)).toReflexiveKanComplex) :
    Nonempty ((TKan A c).Path3
        ((ι (fun d => KA2c (A d) (c d)) d).path2
          ((homotopy2_in_Theory2 _ Unbalanced.cellI) ρ))
        ((ι (fun d => KA2c (A d) (c d)) d).path2
          (eqPath2 (Y := KA2c (A d) (c d)) (KA2c.path_eq _ _)))) ↔ c d = 0 :=
  (nonempty_path3_iota_iff _ _ _).trans (Unbalanced.cellI_trivial_iff ρ)

/-- The same for the unbalanced diamond with endpoint `K`. -/
theorem unbalancedK_total_iff (d : TM)
    (ρ : Valuation (KA2E (A d) (c d)).toReflexiveKanComplex) :
    Nonempty ((TKan A c).Path3
        ((ι (fun d => KA2c (A d) (c d)) d).path2
          ((homotopy2_in_Theory2 _ Unbalanced.cellK) ρ))
        ((ι (fun d => KA2c (A d) (c d)) d).path2
          (eqPath2 (Y := KA2c (A d) (c d)) (KA2c.path_eq _ _)))) ↔ c d = 0 :=
  (nonempty_path3_iota_iff _ _ _).trans (Unbalanced.cellK_trivial_iff ρ)

/-- The balanced diamond is trivial in every fibre, for every family and every choice. -/
theorem diamond_total_trivial (d : TM) (ρ : Valuation (KA2E (A d) (c d)).toReflexiveKanComplex) :
    Nonempty ((TKan A c).Path3
        ((ι (fun d => KA2c (A d) (c d)) d).path2 ((homotopy2_in_Theory2 _ Diamond.cell) ρ))
        ((ι (fun d => KA2c (A d) (c d)) d).path2
          (eqPath2 (Y := KA2c (A d) (c d)) (KA2c.path_eq _ _)))) :=
  (nonempty_path3_iota_iff _ _ _).2 (Diamond.cell_trivial ρ)

end TotalUnbalanced

/-! ## 6. `I` versus `K`: an integer fibre and a zero fibre -/

namespace IK

open Classical in
/-- `0` over the class of `I`, `1` elsewhere. -/
noncomputable def n (d : TM) : ℕ := if d = cls Term.I then 0 else 1

/-- The coefficient family: `ZMod 0 = ℤ` over `[I]`, the zero group `ZMod 1` elsewhere. -/
noncomputable abbrev A (d : TM) : Type := ZMod (n d)

/-- The constant choice `1` in every fibre. -/
noncomputable abbrev c1 (d : TM) : A d := 1

/-- The normalized choice `0` in every fibre. -/
noncomputable abbrev c0 (d : TM) : A d := 0

theorem n_I : n (cls Term.I) = 0 := ite_eq_left rfl

theorem cls_K_ne_I : cls Term.K ≠ cls Term.I := fun h =>
  I_not_conv_K (BetaEtaConv.symm' (cls_eq_iff.1 h))

theorem n_K : n (cls Term.K) = 1 := ite_eq_right cls_K_ne_I

/-- **The fibre over `[I]` has integer coefficients.** -/
noncomputable def eI : A (cls Term.I) ≃+* ℤ := ZMod.ringEquivCongr n_I

/-- **The fibre over `[K]` has zero coefficients.** -/
instance subsingleton_K : Subsingleton (A (cls Term.K)) :=
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
  (ZMod.ringEquivCongr n_K).toEquiv.subsingleton

theorem one_ne_zero_I : (1 : A (cls Term.I)) ≠ 0 := fun h => by
  have := congrArg eI h
  rw [map_one, map_zero] at this
  exact one_ne_zero this

/-- **Over `[I]` (choice `1`) the unbalanced diamond is not trivial** in the total space. -/
theorem not_trivial_I
    (ρ : Valuation (KA2E (A (cls Term.I)) (c1 (cls Term.I))).toReflexiveKanComplex) :
    ¬ Nonempty ((TKan A c1).Path3
        ((ι (fun d => KA2c (A d) (c1 d)) (cls Term.I)).path2
          ((homotopy2_in_Theory2 _ Unbalanced.cellI) ρ))
        ((ι (fun d => KA2c (A d) (c1 d)) (cls Term.I)).path2
          (eqPath2 (Y := KA2c (A (cls Term.I)) (c1 (cls Term.I))) (KA2c.path_eq _ _)))) :=
  fun h => one_ne_zero_I ((unbalancedI_total_iff A c1 _ ρ).1 h)

/-- **Over `[K]` (same choice `1`) the unbalanced diamond is trivial**: the fibre has zero
coefficients. -/
theorem trivial_K
    (ρ : Valuation (KA2E (A (cls Term.K)) (c1 (cls Term.K))).toReflexiveKanComplex) :
    Nonempty ((TKan A c1).Path3
        ((ι (fun d => KA2c (A d) (c1 d)) (cls Term.K)).path2
          ((homotopy2_in_Theory2 _ Unbalanced.cellK) ρ))
        ((ι (fun d => KA2c (A d) (c1 d)) (cls Term.K)).path2
          (eqPath2 (Y := KA2c (A (cls Term.K)) (c1 (cls Term.K))) (KA2c.path_eq _ _)))) :=
  (unbalancedK_total_iff A c1 _ ρ).2 (Subsingleton.elim _ _)

/-- **With the normalized choice `0`, the unbalanced diamond over `[I]` is trivial.** -/
theorem trivial_I_normalized
    (ρ : Valuation (KA2E (A (cls Term.I)) (c0 (cls Term.I))).toReflexiveKanComplex) :
    Nonempty ((TKan A c0).Path3
        ((ι (fun d => KA2c (A d) (c0 d)) (cls Term.I)).path2
          ((homotopy2_in_Theory2 _ Unbalanced.cellI) ρ))
        ((ι (fun d => KA2c (A d) (c0 d)) (cls Term.I)).path2
          (eqPath2 (Y := KA2c (A (cls Term.I)) (c0 (cls Term.I))) (KA2c.path_eq _ _)))) :=
  (unbalancedI_total_iff A c0 _ ρ).2 rfl

/-- **Comparison labels in the `[I]` fibre are exactly the integers**: every integer is the
label of a `2`-cell between any two parallel paths, and `Path3` holds iff the integers agree. -/
theorem label_surj_I {c : ∀ d, A d} {u v : (KA2c (A (cls Term.I)) (c (cls Term.I))).Obj}
    (p q : (KA2c (A (cls Term.I)) (c (cls Term.I))).PathSpace u v) (z : ℤ) :
    ∃ α : (KA2c (A (cls Term.I)) (c (cls Term.I))).Path2 p q, eI (KA2c.val α.simplex) = z :=
  ⟨KA2c.mkPath2 p q (eI.symm z), by rw [KA2c.val_mkPath2, RingEquiv.apply_symm_apply]⟩

theorem path3_I_iff {c : ∀ d, A d} {u v : (KA2c (A (cls Term.I)) (c (cls Term.I))).Obj}
    {p q : (KA2c (A (cls Term.I)) (c (cls Term.I))).PathSpace u v}
    (α β : (KA2c (A (cls Term.I)) (c (cls Term.I))).Path2 p q) :
    Nonempty ((KA2c (A (cls Term.I)) (c (cls Term.I))).Path3 α β) ↔
      eI (KA2c.val α.simplex) = eI (KA2c.val β.simplex) := by
  rw [KA2c.nonempty_path3_iff, eI.injective.eq_iff]

/-- **In the `[K]` fibre every two parallel `2`-cells are joined by a `Path3`.** -/
theorem path3_K {c : ∀ d, A d} {u v : (KA2c (A (cls Term.K)) (c (cls Term.K))).Obj}
    {p q : (KA2c (A (cls Term.K)) (c (cls Term.K))).PathSpace u v}
    (α β : (KA2c (A (cls Term.K)) (c (cls Term.K))).Path2 p q) :
    Nonempty ((KA2c (A (cls Term.K)) (c (cls Term.K))).Path3 α β) :=
  (KA2c.nonempty_path3_iff α β).2 (Subsingleton.elim _ _)

/-- The same, read in the total space through the inclusion of the `[K]` fibre. -/
theorem path3_K_total {c : ∀ d, A d} {u v : (KA2c (A (cls Term.K)) (c (cls Term.K))).Obj}
    {p q : (KA2c (A (cls Term.K)) (c (cls Term.K))).PathSpace u v}
    (α β : (KA2c (A (cls Term.K)) (c (cls Term.K))).Path2 p q) :
    Nonempty ((TKan A c).Path3 ((ι (fun d => KA2c (A d) (c d)) (cls Term.K)).path2 α)
      ((ι (fun d => KA2c (A d) (c d)) (cls Term.K)).path2 β)) :=
  (nonempty_path3_iota_iff _ _ _).2 (path3_K α β)

/-- In the total space over `[I]` there are parallel `2`-cells not joined by any `Path3`. -/
theorem not_path3_I_total {c : ∀ d, A d} {u v : (KA2c (A (cls Term.I)) (c (cls Term.I))).Obj}
    (p : (KA2c (A (cls Term.I)) (c (cls Term.I))).PathSpace u v) :
    ¬ Nonempty ((TKan A c).Path3
      ((ι (fun d => KA2c (A d) (c d)) (cls Term.I)).path2
        ((KA2c (A (cls Term.I)) (c (cls Term.I))).reflPath2 p))
      ((ι (fun d => KA2c (A d) (c d)) (cls Term.I)).path2 (KA2c.mkPath2 p p 1))) := by
  intro h
  have h' := (KA2c.nonempty_path3_iff _ _).1
    ((nonempty_path3_iota_iff (K := fun d => KA2c (A d) (c d)) _ _ _).1 h)
  rw [KA2c.val_reflPath2, KA2c.val_mkPath2] at h'
  exact one_ne_zero_I h'.symm

end IK

end NaturalCoherence.LambdaKan
