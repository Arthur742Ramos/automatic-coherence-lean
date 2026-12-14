import NaturalCoherence.Free
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Finite ordinary horn search in the free chosen Kan complex

`Free.lean` builds the free chosen Kan complex `F A` as the sequential colimit of stages
`X 0 = A`, `X (m + 1) = X m` with one `(n + 1)`-simplex attached along every *ordinary* horn
`Λ[n + 1, i] ⟶ X m` that does not factor through `X (m - 1)`. That construction is
noncomputable. This file gives an effective model of the same stages and a search procedure.

**Effective input.** `Raw` is effective simplicial data: degreewise types with decidable equality,
the action of `SimplexCategory` morphisms, and a list of simplices in each degree; `Raw.Lawful`
asks for functoriality and completeness of the lists. So the input is degreewise finite and
effectively enumerated; a finite simplicial set (finitely many nondegenerate simplices) is of
this kind once it is presented by such data. `input h0 : SSet` is the simplicial set it presents.

**Effective stages.** `Raw.step` is computable. Its `d`-simplices are the old ones (`Sum.inl`) and
the cells `Raw.Cell`: effective horn data (missing index `i`, faces with `none` at `i`;
well formed, compatible in the sense of `horn.IsCompatible`, and *new*: some face is not old)
together with a monotone map `s : Fin (d + 1) → Fin (n + 2)` outside the horn. The faces of a cell
that land in the horn are evaluated through the horn data (`Raw.hornValue`). Only horns of
dimension `≤ d + 1` contribute in degree `d` (`dim_le_of_cover`), so every stage is degreewise
finite and `Raw.cellList` enumerates it. `eff R0 m` is the `m`-th effective stage.

**Comparison.** `step_lawful` and `nextIso`: if `R ≅ S.cur` and the old simplices of `R` are
exactly the image of the previous stage, then `R.step` is lawful and `R.step ≅ S.next`
(Mathlib's pushout attaching one cell per new horn), with the old simplices of `R.step` exactly
the image of `S.cur`. The inverse is built from the universal property of the pushout
(`Free.Stage.descNext`). By induction, `stageIso h0 m : eff R0 m ≅ Free.X (input h0) m`.

**Words, check and search.** A word `Word R0 d` is a stage `m` and an effective `d`-simplex
there (a finite-stage horn word). `Word.interp` sends it into `Free.obj (input h0)`;
`interp_injective` (at a fixed stage) and `interp_surjective` (every simplex of `F A` lies in a
finite stage, from `Free.exists_factor`). `wordEq` decides equality of words by comparing at a
common stage (`wordEq_iff`). For boundary words `b : Fin (n + 2) → Word R0 n` and a candidate
`c : Word R0 (n + 1)`, `check b c` is the computable test that the faces of `c` are the `b j`;
`check_iff` proves it is sound and complete. `cands N d` lists all words of stage `≤ N`
(`mem_cands`: a fair, cumulative enumeration), `search b N` returns the first candidate there that
passes the check. `search_sound`, `search_complete` (termination whenever a filler exists in the
ordinary free construction), `exists_search_iff` and `findFiller` (the unbounded search with
`Nat.find`).

**Scope.** Only ordinary horns. The countably decorated horns of sections 27 and 32 (a horn with
`ℕ`-indexed extra simplices) are *not* claimed to be effectively enumerable, and nothing here is
about `DecoratedFree`. The search is a semi-decision procedure: it terminates exactly when a filler
exists, and does not decide non-existence. The effective inputs in the examples
(`subSimplex`, `effHorn`) are given by their effective data; no isomorphism with Mathlib's
`Δ[k]` or `Λ[k, i]` is proved here.
-/

set_option autoImplicit false

open CategoryTheory Limits Simplicial SSet Opposite

namespace NaturalCoherence

namespace HornSearch

/-! ## Lists of all functions -/

/-- All functions `Fin k → α` with values in the list `l`. -/
def allFuns {α : Type} (l : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => l.flatMap fun a => (allFuns l k).map (Fin.cons a)

lemma mem_allFuns {α : Type} (l : List α) :
    ∀ (k : ℕ) (f : Fin k → α), (∀ x, f x ∈ l) → f ∈ allFuns l k
  | 0, f, _ => by
    simp only [allFuns, List.mem_singleton]
    funext x; exact x.elim0
  | k + 1, f, hf => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, hf 0, Fin.tail f, mem_allFuns l k _ (fun x => hf _), Fin.cons_self_tail f⟩

/-! ## Effective simplicial data -/

/-- Effective simplicial data: degreewise types with decidable equality, the action of
`SimplexCategory` morphisms, a list of simplices in each degree, and a Boolean predicate `old`
(the simplices coming from the previous stage). No laws are part of the data. -/
structure Raw where
  /-- The `d`-simplices. -/
  S : ℕ → Type
  /-- Decidable equality of `d`-simplices. -/
  deq : ∀ d, DecidableEq (S d)
  /-- The simplicial operators. -/
  act : ∀ {d e : ℕ}, (⦋e⦌ ⟶ ⦋d⦌) → S d → S e
  /-- A list of `d`-simplices (complete when the data is lawful). -/
  enum : ∀ d, List (S d)
  /-- Simplices coming from the previous stage. -/
  old : ∀ d, S d → Bool

attribute [instance] Raw.deq

namespace Raw

variable (R : Raw)

/-- The laws: functoriality of the action and completeness of the lists. -/
structure Lawful : Prop where
  act_id : ∀ d (x : R.S d), R.act (𝟙 ⦋d⦌) x = x
  act_comp : ∀ {d e f : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (θ' : ⦋f⦌ ⟶ ⦋e⦌) (x : R.S d),
    R.act (θ' ≫ θ) x = R.act θ' (R.act θ x)
  enum_complete : ∀ d (x : R.S d), x ∈ R.enum d

/-- The simplicial set of lawful effective data. -/
def toSSet (h : R.Lawful) : SSet.{0} where
  obj Δ := R.S Δ.unop.len
  map f := ↾(R.act f.unop)
  map_id Δ := by ext x; exact h.act_id _ x
  map_comp f g := by ext x; exact h.act_comp f.unop g.unop x

/-! ### Horn data -/

/-- Effective compatibility of horn faces, matching `horn.IsCompatible`. -/
def Compat : (n : ℕ) → Fin (n + 2) → (Fin (n + 2) → Option (R.S n)) → Prop
  | 0, _, _ => True
  | n + 1, i, x => ∀ (j k : Fin (n + 3)), j ≠ i → k ≠ i → ∀ (hjk : j < k),
      (x j).map (R.act (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))) =
        (x k).map (R.act (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))))

instance decCompat : ∀ (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → Option (R.S n)),
    Decidable (R.Compat n i x)
  | 0, _, _ => isTrue trivial
  | n + 1, i, x => inferInstanceAs (Decidable (∀ (j k : Fin (n + 3)), j ≠ i → k ≠ i →
      ∀ (hjk : j < k), (x j).map (R.act (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))) =
        (x k).map (R.act (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))))))

/-- Effective horn data `Λ[n + 1, i] → R`: the missing index and the faces (`none` at `i`). -/
structure HornD (n : ℕ) where
  /-- The missing face. -/
  i : Fin (n + 2)
  /-- The faces; `none` exactly at `i`. -/
  faces : Fin (n + 2) → Option (R.S n)
  deriving DecidableEq

/-- Well-formed, compatible, new horn data. -/
def HornD.Good {R : Raw} {n : ℕ} (h : R.HornD n) : Prop :=
  (∀ k, (h.faces k).isSome = decide (k ≠ h.i)) ∧ R.Compat n h.i h.faces ∧
    ∃ k x, h.faces k = some x ∧ R.old n x = false

instance {n : ℕ} (h : R.HornD n) : Decidable h.Good :=
  inferInstanceAs (Decidable ((∀ k, (h.faces k).isSome = decide (k ≠ h.i)) ∧
    R.Compat n h.i h.faces ∧ ∃ k x, h.faces k = some x ∧ R.old n x = false))

/-- The `k`-th face of well-formed horn data, `k ≠ i`. -/
def HornD.face {R : Raw} {n : ℕ} (h : R.HornD n)
    (hwf : ∀ k, (h.faces k).isSome = decide (k ≠ h.i)) (k : Fin (n + 2)) (hk : k ≠ h.i) :
    R.S n :=
  (h.faces k).get (by rw [hwf]; simpa using hk)

lemma HornD.faces_eq {R : Raw} {n : ℕ} (h : R.HornD n)
    (hwf : ∀ k, (h.faces k).isSome = decide (k ≠ h.i)) (k : Fin (n + 2)) (hk : k ≠ h.i) :
    h.faces k = some (h.face hwf k hk) := by
  simp [HornD.face]

/-- The factorization of a monotone map missing `k` through the face `δ k`. -/
def factor {e n : ℕ} (t : Fin (e + 1) →o Fin (n + 2)) (k : Fin (n + 2)) : ⦋e⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom t ≫ SimplexCategory.σ (Fin.predAbove (Fin.last n) k)

lemma factor_spec {e n : ℕ} (t : Fin (e + 1) →o Fin (n + 2)) (k : Fin (n + 2))
    (hk : ∀ x, t x ≠ k) : factor t k ≫ SimplexCategory.δ k = SimplexCategory.mkHom t := by
  obtain ⟨θ', h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (SimplexCategory.mkHom t) k hk
  ext x : 3
  suffices ∀ j ≠ k, k.succAbove ((Fin.predAbove (Fin.last n) k).predAbove j) = j by
    dsimp [factor, SimplexCategory.δ, SimplexCategory.σ]
    exact this _ (hk _)
  intro j hj
  cases k using Fin.lastCases <;> simp [hj]

/-- The predicate selecting the face used to evaluate a horn at a simplex. -/
def MissFace {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) → Fin (n + 2)) (k : Fin (n + 2)) :
    Prop :=
  k ≠ i ∧ ∀ x, t x ≠ k

instance {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) → Fin (n + 2)) :
    DecidablePred (MissFace i t) := fun k =>
  inferInstanceAs (Decidable (k ≠ i ∧ ∀ x, t x ≠ k))

/-- The least face index `k ≠ i` missed by `t` (a computable search, reducible by the kernel). -/
def firstMiss {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) → Fin (n + 2))
    (ht : ∃ k, MissFace i t k) : Fin (n + 2) :=
  ((List.finRange (n + 2)).find? fun k => decide (MissFace i t k)).get (by
    rw [List.find?_isSome]
    obtain ⟨k, hk⟩ := ht
    exact ⟨k, List.mem_finRange k, decide_eq_true hk⟩)

lemma firstMiss_spec {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) → Fin (n + 2))
    (ht : ∃ k, MissFace i t k) : MissFace i t (firstMiss i t ht) :=
  of_decide_eq_true (p := MissFace i t (firstMiss i t ht))
    (List.find?_some (p := fun k => decide (MissFace i t k)) (Option.some_get _).symm)

/-- The value of horn data at a simplex `t` of the horn (computed through the least
face that contains `t`). -/
def hornValue {n e : ℕ} (h : R.HornD n) (hwf : ∀ k, (h.faces k).isSome = decide (k ≠ h.i))
    (t : Fin (e + 1) →o Fin (n + 2)) (ht : ∃ k, MissFace h.i t k) : R.S e :=
  R.act (factor t (firstMiss h.i t ht)) (h.face hwf _ (firstMiss_spec h.i t ht).1)

/-! ### Cells -/

/-- A nondegenerate-or-degenerate simplex of an attached cell: horn data, and a simplex `s` of
`Δ[n + 1]` that is not in the horn. -/
structure Cell (d : ℕ) where
  /-- The horn dimension (the cell has dimension `n + 1`). -/
  n : ℕ
  /-- The horn. -/
  h : R.HornD n
  /-- The horn is well formed, compatible and new. -/
  good : h.Good
  /-- The simplex of `Δ[n + 1]`. -/
  s : Fin (d + 1) → Fin (n + 2)
  mono : Monotone s
  /-- `s` is not in the horn: it hits every vertex except possibly `i`. -/
  cover : ∀ k, k ≠ h.i → ∃ x, s x = k

variable {R}

/-- The underlying sigma data of a cell. -/
def Cell.toSig {d : ℕ} (c : R.Cell d) : Σ n : ℕ, R.HornD n × (Fin (d + 1) → Fin (n + 2)) :=
  ⟨c.n, c.h, c.s⟩

lemma Cell.toSig_injective {d : ℕ} : Function.Injective (Cell.toSig (R := R) (d := d)) := by
  rintro ⟨n, h, g, s, m, c⟩ ⟨n', h', g', s', m', c'⟩ e
  simp only [toSig, Sigma.mk.inj_iff] at e
  obtain ⟨rfl, e⟩ := e
  simp only [heq_eq_eq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

instance {d : ℕ} : DecidableEq (R.Cell d) := fun a b =>
  decidable_of_iff (a.toSig = b.toSig) Cell.toSig_injective.eq_iff

lemma Cell.ext' {d : ℕ} {a b : R.Cell d} (hn : a.n = b.n) (hh : HEq a.h b.h) (hs : HEq a.s b.s) :
    a = b := by
  obtain ⟨n, h, g, s, m, c⟩ := a
  obtain ⟨n', h', g', s', m', c'⟩ := b
  dsimp at hn; subst hn
  cases hh; cases hs; rfl

/-- Membership in the horn `Λ[n + 1, i]`, effectively. -/
def InHorn {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) → Fin (n + 2)) : Prop :=
  ∃ k, MissFace i t k

instance {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) → Fin (n + 2)) :
    Decidable (InHorn i t) := inferInstanceAs (Decidable (∃ k, MissFace i t k))

lemma cover_of_not_inHorn {e n : ℕ} {i : Fin (n + 2)} {t : Fin (e + 1) → Fin (n + 2)}
    (ht : ¬ InHorn i t) : ∀ k, k ≠ i → ∃ x, t x = k := by
  intro k hk
  by_contra hx
  push Not at hx
  exact ht ⟨k, hk, hx⟩

/-- The action on the next stage. -/
def stepAct {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) : R.S d ⊕ R.Cell d → R.S e ⊕ R.Cell e
  | .inl x => .inl (R.act θ x)
  | .inr c =>
    let t : Fin (e + 1) →o Fin (c.n + 2) := ⟨c.s ∘ θ.toOrderHom, c.mono.comp θ.toOrderHom.monotone⟩
    if ht : InHorn c.h.i t then .inl (R.hornValue c.h c.good.1 t ht)
    else .inr ⟨c.n, c.h, c.good, t, t.monotone, cover_of_not_inHorn ht⟩

/-- The restriction of a cell simplex along `θ`. -/
def Cell.restrict {d e : ℕ} (c : R.Cell d) (θ : ⦋e⦌ ⟶ ⦋d⦌) : Fin (e + 1) →o Fin (c.n + 2) :=
  ⟨c.s ∘ θ.toOrderHom, c.mono.comp θ.toOrderHom.monotone⟩

lemma stepAct_inl {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (x : R.S d) :
    stepAct θ (.inl x : R.S d ⊕ R.Cell d) = .inl (R.act θ x) := rfl

lemma stepAct_inr_pos {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (c : R.Cell d)
    (h : InHorn c.h.i (c.restrict θ)) :
    stepAct θ (.inr c : R.S d ⊕ R.Cell d) = .inl (R.hornValue c.h c.good.1 (c.restrict θ) h) :=
  dite_eq_left h

lemma stepAct_inr_neg {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (c : R.Cell d)
    (h : ¬ InHorn c.h.i (c.restrict θ)) :
    stepAct θ (.inr c : R.S d ⊕ R.Cell d) =
      .inr ⟨c.n, c.h, c.good, c.restrict θ, (c.restrict θ).monotone, cover_of_not_inHorn h⟩ :=
  dite_eq_right h

variable (R)

/-- All good horn data of dimension `n + 1`. -/
def hornList (n : ℕ) : List {h : R.HornD n // h.Good} :=
  (List.finRange (n + 2)).flatMap fun i =>
    (allFuns (none :: (R.enum n).map some) (n + 2)).filterMap fun f =>
      if hg : (⟨i, f⟩ : R.HornD n).Good then some ⟨⟨i, f⟩, hg⟩ else none

/-- All simplices of `Δ[n + 1]` in degree `d` outside the horn `Λ[n + 1, i]`. -/
def sList (d n : ℕ) (i : Fin (n + 2)) :
    List {s : Fin (d + 1) → Fin (n + 2) // Monotone s ∧ ∀ k, k ≠ i → ∃ x, s x = k} :=
  (allFuns (List.finRange (n + 2)) (d + 1)).filterMap fun s =>
    if hs : Monotone s ∧ ∀ k, k ≠ i → ∃ x, s x = k then some ⟨s, hs⟩ else none

/-- All cells in degree `d` (only horns of dimension `≤ d + 1` contribute). -/
def cellList (d : ℕ) : List (R.Cell d) :=
  (List.range (d + 1)).flatMap fun n =>
    (R.hornList n).flatMap fun h =>
      (sList d n h.1.i).map fun s => ⟨n, h.1, h.2, s.1, s.2.1, s.2.2⟩

/-- Decidable equality of a sum without casts of `Decidable` values (so that the kernel can
evaluate it on simplices given by functions). -/
def sumDecEq {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (α ⊕ β)
  | .inl a, .inl b => decidable_of_iff (a = b) Sum.inl_injective.eq_iff.symm
  | .inr a, .inr b => decidable_of_iff (a = b) Sum.inr_injective.eq_iff.symm
  | .inl _, .inr _ => isFalse Sum.inl_ne_inr
  | .inr _, .inl _ => isFalse Sum.inr_ne_inl

/-- The next stage: attach one cell along every new horn. -/
def step : Raw where
  S d := R.S d ⊕ R.Cell d
  deq _ := sumDecEq
  act θ := stepAct θ
  enum d := (R.enum d).map .inl ++ (R.cellList d).map .inr
  old _ x := x.isLeft

end Raw

/-! ## Semantic lemmas about horns -/

section Semantic

open Raw

variable {X : SSet.{0}}

/-- The element of `Δ[n]` given by a monotone map. -/
abbrev simp' {d n : ℕ} (t : Fin (d + 1) →o Fin (n + 1)) : (Δ[n] : SSet.{0}) _⦋d⦌ :=
  stdSimplex.objMk t

lemma inHorn_iff {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) →o Fin (n + 2)) :
    InHorn i t ↔ simp' t ∈ (horn.{0} (n + 1) i).obj (op ⦋e⦌) := by
  rw [mem_horn_iff_notMem_range]
  simp only [InHorn, MissFace, Set.mem_range, not_exists, exists_prop]
  rfl

lemma horn_face_val {n : ℕ} (i k : Fin (n + 2)) (hk : k ≠ i) :
    (horn.face.{0} i k hk).1 = stdSimplex.objEquiv.symm (SimplexCategory.δ k) := rfl

/-- A simplex of the horn, given by a monotone map missing `k ≠ i`, is a degeneracy-face image
of the `k`-th face. -/
lemma horn_elem_eq {e n : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) →o Fin (n + 2))
    (k : Fin (n + 2)) (hk : MissFace i t k) (ht) :
    (⟨simp' t, ht⟩ : (Λ[n + 1, i] : SSet.{0}) _⦋e⦌) =
      (Λ[n + 1, i] : SSet.{0}).map (factor t k).op (horn.face i k hk.1) := by
  apply Subtype.ext
  change simp' t = (Δ[n + 1] : SSet.{0}).map (factor t k).op (horn.face i k hk.1).1
  rw [horn_face_val, stdSimplex.map_objEquiv_symm, Quiver.Hom.unop_op, factor_spec t k hk.2]
  rfl

/-- Evaluation of a horn at a simplex through any face containing it. -/
lemma horn_app_eq {e n : ℕ} {i : Fin (n + 2)} (g : (Λ[n + 1, i] : SSet.{0}) ⟶ X)
    (t : Fin (e + 1) →o Fin (n + 2)) (k : Fin (n + 2)) (hk : MissFace i t k) (ht) :
    g.app _ (⟨simp' t, ht⟩ : (Λ[n + 1, i] : SSet.{0}) _⦋e⦌) =
      X.map (factor t k).op (g.app _ (horn.face i k hk.1)) := by
  rw [horn_elem_eq i t k hk ht, NatTrans.naturality_apply]

/-- `yonedaEquiv` of a face inclusion followed by a horn map. -/
lemma horn_face_app {n : ℕ} {i : Fin (n + 2)} (g : (Λ[n + 1, i] : SSet.{0}) ⟶ X)
    (k : Fin (n + 2)) (hk : k ≠ i) :
    g.app _ (horn.face i k hk) = yonedaEquiv (horn.ι i k hk ≫ g) := by
  rw [yonedaEquiv_comp, horn.yonedaEquiv_ι]

/-- A horn factors through a monomorphism iff all its faces do. -/
lemma horn_factors_iff {P : SSet.{0}} (inc : P ⟶ X) [Mono inc] {n : ℕ} {i : Fin (n + 2)}
    (h : (Λ[n + 1, i] : SSet.{0}) ⟶ X) :
    (∃ g, g ≫ inc = h) ↔ ∀ k (hk : k ≠ i), ∃ y, inc.app _ y = h.app _ (horn.face i k hk) := by
  constructor
  · rintro ⟨g, rfl⟩ k hk
    exact ⟨g.app _ (horn.face i k hk), rfl⟩
  · intro H
    choose y hy using H
    let f : ∀ k (_ : k ≠ i), (Δ[n] : SSet.{0}) ⟶ P := fun k hk => yonedaEquiv.symm (y k hk)
    have hf : ∀ k hk, f k hk ≫ inc = horn.ι i k hk ≫ h := by
      intro k hk
      simp only [f, yonedaEquiv_symm_comp, hy, horn_face_app, Equiv.symm_apply_apply]
    have hc : horn.IsCompatible f := by
      obtain _ | n := n
      · trivial
      · intro j k hj hk hjk
        rw [← cancel_mono inc, Category.assoc, Category.assoc, hf, hf]
        simpa only [Category.assoc] using
          (horn.isCompatible_iff _).1 (horn.IsCompatible.of_hom h) j k hj hk hjk
    refine ⟨hc.desc, horn.hom_ext' fun k hk => ?_⟩
    rw [horn.IsCompatible.ι_desc_assoc, hf]

end Semantic

/-! ## One stage: the effective step models the pushout -/

section Step

open Raw

lemma dim_le_of_cover {d n : ℕ} {i : Fin (n + 2)} (s : Fin (d + 1) → Fin (n + 2))
    (hs : ∀ k, k ≠ i → ∃ x, s x = k) : n < d + 1 := by
  have h1 : Finset.univ.erase i ⊆ Finset.univ.image s := by
    intro k hk
    obtain ⟨x, rfl⟩ := hs k (Finset.ne_of_mem_erase hk)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  have h3 := Finset.card_image_le (s := Finset.univ) (f := s)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

lemma mem_cellList (R : Raw) (hR : R.Lawful) {d : ℕ} (c : R.Cell d) : c ∈ R.cellList d := by
  simp only [cellList, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨c.n, dim_le_of_cover c.s c.cover, ⟨c.h, c.good⟩, ?_, ⟨c.s, c.mono, c.cover⟩, ?_, rfl⟩
  · simp only [hornList, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
    refine ⟨c.h.i, c.h.faces, mem_allFuns _ _ _ fun k => ?_, by rw [dite_eq_left c.good]⟩
    cases hk : c.h.faces k with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hR.enum_complete _ x))
  · simp only [sList, List.mem_filterMap]
    exact ⟨c.s, mem_allFuns _ _ _ fun k => List.mem_finRange _,
      by rw [dite_eq_left ⟨c.mono, c.cover⟩]⟩

variable {R : Raw} (hR : R.Lawful) {S : Free.Stage.{0}} (Ψ : R.toSSet hR ≅ S.cur)

/-- The interpretation of an effective simplex. -/
abbrev ψ {d : ℕ} (x : R.S d) : S.cur _⦋d⦌ := Ψ.hom.app (op ⦋d⦌) x

/-- The effective code of a simplex. -/
abbrev ψinv {d : ℕ} (y : S.cur _⦋d⦌) : R.S d := Ψ.inv.app (op ⦋d⦌) y

lemma ψinv_ψ {d : ℕ} (x : R.S d) : ψinv hR Ψ (ψ hR Ψ x) = x :=
  congrFun (congrArg (fun f => (f : R.S d → R.S d)) (congrArg (fun f => f.app (op ⦋d⦌))
    Ψ.hom_inv_id)) x

lemma ψ_ψinv {d : ℕ} (y : S.cur _⦋d⦌) : ψ hR Ψ (ψinv hR Ψ y) = y :=
  congrFun (congrArg (fun f => (f : S.cur _⦋d⦌ → S.cur _⦋d⦌)) (congrArg (fun f => f.app (op ⦋d⦌))
    Ψ.inv_hom_id)) y

lemma ψ_injective {d : ℕ} : Function.Injective (ψ hR Ψ (d := d)) := fun a b h => by
  rw [← ψinv_ψ hR Ψ a, h, ψinv_ψ]

lemma ψ_act {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (x : R.S d) :
    ψ hR Ψ (R.act θ x) = S.cur.map θ.op (ψ hR Ψ x) :=
  NatTrans.naturality_apply Ψ.hom θ.op x

lemma ψinv_map {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (y : S.cur _⦋d⦌) :
    ψinv hR Ψ (S.cur.map θ.op y) = R.act θ (ψinv hR Ψ y) :=
  NatTrans.naturality_apply Ψ.inv θ.op y

/-- The faces of the semantic horn of effective horn data. -/
noncomputable def semFaces {n : ℕ} (h : R.HornD n) (hg : h.Good) (k : Fin (n + 2))
    (hk : k ≠ h.i) : (Δ[n] : SSet.{0}) ⟶ S.cur :=
  yonedaEquiv.symm (ψ hR Ψ (h.face hg.1 k hk))

lemma semFaces_compat {n : ℕ} (h : R.HornD n) (hg : h.Good) :
    horn.IsCompatible (semFaces hR Ψ h hg) := by
  obtain _ | n := n
  · trivial
  · intro j k hj hk hjk
    simp only [semFaces, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    have := hg.2.1 j k hj hk hjk
    rw [h.faces_eq hg.1 j hj, h.faces_eq hg.1 k hk] at this
    simp only [Option.map_some, Option.some.injEq] at this
    simp only [SimplicialObject.δ, ← ψ_act, this]

/-- The semantic horn of effective horn data. -/
noncomputable def semHorn {n : ℕ} (h : R.HornD n) (hg : h.Good) :
    (Λ[n + 1, h.i] : SSet.{0}) ⟶ S.cur :=
  (semFaces_compat hR Ψ h hg).desc

lemma semHorn_face {n : ℕ} (h : R.HornD n) (hg : h.Good) (k : Fin (n + 2)) (hk : k ≠ h.i) :
    (semHorn hR Ψ h hg).app _ (horn.face h.i k hk) = ψ hR Ψ (h.face hg.1 k hk) := by
  rw [horn_face_app, semHorn, horn.IsCompatible.ι_desc, semFaces, Equiv.apply_symm_apply]

lemma semHorn_app {n e : ℕ} (h : R.HornD n) (hg : h.Good) (t : Fin (e + 1) →o Fin (n + 2))
    (ht : InHorn h.i t) (hm) :
    (semHorn hR Ψ h hg).app _ (⟨simp' t, hm⟩ : (Λ[n + 1, h.i] : SSet.{0}) _⦋e⦌) =
      ψ hR Ψ (R.hornValue h hg.1 t ht) := by
  rw [horn_app_eq _ t _ (firstMiss_spec _ _ ht), semHorn_face]
  exact (ψ_act hR Ψ _ _).symm

lemma horn_map_simp' {n e f : ℕ} (i : Fin (n + 2)) (t : Fin (e + 1) →o Fin (n + 2))
    (θ : ⦋f⦌ ⟶ ⦋e⦌) (hm) (hm') :
    (Λ[n + 1, i] : SSet.{0}).map θ.op (⟨simp' t, hm⟩ : (Λ[n + 1, i] : SSet.{0}) _⦋e⦌) =
      ⟨simp' (t.comp θ.toOrderHom), hm'⟩ := by
  apply Subtype.ext
  change (Δ[n + 1] : SSet.{0}).map θ.op (simp' t) = simp' (t.comp θ.toOrderHom)
  rw [stdSimplex.map_objEquiv_symm]
  rfl

lemma inHorn_comp {n e f : ℕ} {i : Fin (n + 2)} {t : Fin (e + 1) → Fin (n + 2)}
    (ht : InHorn i t) (θ : Fin (f + 1) → Fin (e + 1)) : InHorn i (t ∘ θ) := by
  obtain ⟨k, hk, hx⟩ := ht
  exact ⟨k, hk, fun x => hx _⟩

include hR Ψ in
lemma hornValue_comp {n e f : ℕ} (h : R.HornD n) (hg : h.Good) (t : Fin (e + 1) →o Fin (n + 2))
    (ht : InHorn h.i t) (θ : ⦋f⦌ ⟶ ⦋e⦌) (ht') :
    R.hornValue h hg.1 (t.comp θ.toOrderHom) ht' = R.act θ (R.hornValue h hg.1 t ht) := by
  apply ψ_injective hR Ψ
  have hm := (inHorn_iff h.i t).1 ht
  have hm' := (inHorn_iff h.i _).1 ht'
  rw [← semHorn_app hR Ψ h hg _ ht' hm', ψ_act, ← semHorn_app hR Ψ h hg _ ht hm,
    ← NatTrans.naturality_apply, horn_map_simp' _ _ _ _ hm']

include hR Ψ in
lemma step_lawful : R.step.Lawful where
  act_id d x := by
    rcases x with x | c
    · exact congrArg Sum.inl (hR.act_id d x)
    · have hn : ¬ InHorn c.h.i (c.restrict (𝟙 ⦋d⦌)) := fun ⟨k, hk, hx⟩ =>
        (fun ⟨x, hx'⟩ => hx x hx') (c.cover k hk)
      show stepAct (R := R) (𝟙 ⦋d⦌) (Sum.inr c) = Sum.inr c
      rw [stepAct_inr_neg _ _ hn]
      rfl
  act_comp θ θ' x := by
    rcases x with x | c
    · exact congrArg Sum.inl (hR.act_comp θ θ' x)
    · show stepAct (R := R) (θ' ≫ θ) (Sum.inr c) = stepAct θ' (stepAct θ (Sum.inr c))
      by_cases h1 : InHorn c.h.i (c.restrict θ)
      · have h2 : InHorn c.h.i (c.restrict (θ' ≫ θ)) := inHorn_comp h1 θ'.toOrderHom
        rw [stepAct_inr_pos _ _ h1, stepAct_inr_pos _ _ h2, stepAct_inl]
        exact congrArg Sum.inl (hornValue_comp hR Ψ c.h c.good (c.restrict θ) h1 θ' h2)
      · rw [stepAct_inr_neg _ _ h1]
        by_cases h2 : InHorn c.h.i (c.restrict (θ' ≫ θ))
        · rw [stepAct_inr_pos _ _ h2]
          exact (stepAct_inr_pos (R := R) θ' ⟨c.n, c.h, c.good, c.restrict θ,
            (c.restrict θ).monotone, cover_of_not_inHorn h1⟩ h2).symm
        · rw [stepAct_inr_neg _ _ h2]
          exact (stepAct_inr_neg (R := R) θ' ⟨c.n, c.h, c.good, c.restrict θ,
            (c.restrict θ).monotone, cover_of_not_inHorn h1⟩ h2).symm
  enum_complete d x := by
    rcases x with x | c
    · exact List.mem_append_left _ (List.mem_map_of_mem (hR.enum_complete d x))
    · exact List.mem_append_right _ (List.mem_map_of_mem (mem_cellList R hR c))

end Step

section StepIso

open Raw

variable {R : Raw} (hR : R.Lawful) {S : Free.Stage.{0}} (Ψ : R.toSSet hR ≅ S.cur) [Mono S.inc]
  (hold : ∀ d (x : R.S d), R.old d x = true ↔ ∃ y, S.inc.app (op ⦋d⦌) y = ψ hR Ψ x)

lemma simp'_asOrderHom {n d : ℕ} (s : (Δ[n] : SSet.{0}) _⦋d⦌) :
    simp' (stdSimplex.asOrderHom s) = s := rfl

lemma stdSimplex_map_simp' {n e f : ℕ} (t : Fin (e + 1) →o Fin (n + 1)) (θ : ⦋f⦌ ⟶ ⦋e⦌) :
    (Δ[n] : SSet.{0}).map θ.op (simp' t) = simp' (t.comp θ.toOrderHom) := by
  rw [stdSimplex.map_objEquiv_symm]
  rfl

lemma face_ne_of_some {n : ℕ} {h : R.HornD n} (hg : h.Good) {k : Fin (n + 2)} {x : R.S n}
    (hk : h.faces k = some x) : k ≠ h.i := by
  intro e
  have := hg.1 k
  rw [hk, e] at this
  simp at this

include hold in
lemma not_factors_semHorn {n : ℕ} (h : R.HornD n) (hg : h.Good) :
    ¬ ∃ g, g ≫ S.inc = semHorn hR Ψ h hg := by
  rw [horn_factors_iff]
  intro H
  obtain ⟨k, x, hk, hx⟩ := hg.2.2
  have hki := face_ne_of_some hg hk
  obtain ⟨y, hy⟩ := H k hki
  rw [semHorn_face] at hy
  have hfx : h.face hg.1 k hki = x := by
    have := h.faces_eq hg.1 k hki
    rw [hk] at this
    exact (Option.some.inj this).symm
  rw [hfx] at hy
  have := (hold n x).2 ⟨y, hy⟩
  rw [hx] at this
  exact Bool.false_ne_true this

/-- The new horn of a cell. -/
noncomputable def newOf {d : ℕ} (c : R.Cell d) : S.New :=
  ⟨⟨c.n, c.h.i, semHorn hR Ψ c.h c.good⟩, not_factors_semHorn hR Ψ hold c.h c.good⟩

/-- The interpretation of the next effective stage, degreewise. -/
noncomputable def nextFun (d : ℕ) : R.S d ⊕ R.Cell d → S.next _⦋d⦌
  | .inl x => S.toNext.app _ (ψ hR Ψ x)
  | .inr c => (S.cell (newOf hR Ψ hold c)).app (op ⦋d⦌) (simp' ⟨c.s, c.mono⟩)

lemma nextFun_natural {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (x : R.S d ⊕ R.Cell d) :
    nextFun hR Ψ hold e (stepAct θ x) = S.next.map θ.op (nextFun hR Ψ hold d x) := by
  rcases x with x | c
  · show S.toNext.app _ (ψ hR Ψ (R.act θ x)) = S.next.map θ.op (S.toNext.app _ (ψ hR Ψ x))
    rw [ψ_act]
    exact NatTrans.naturality_apply S.toNext θ.op _
  · by_cases h : InHorn c.h.i (c.restrict θ)
    · rw [stepAct_inr_pos _ _ h]
      have hm := (inHorn_iff c.h.i (c.restrict θ)).1 h
      show S.toNext.app _ (ψ hR Ψ _) =
        S.next.map θ.op ((S.cell (newOf hR Ψ hold c)).app _ (simp' ⟨c.s, c.mono⟩))
      rw [← NatTrans.naturality_apply, stdSimplex_map_simp', ← semHorn_app hR Ψ c.h c.good _ h hm]
      have := congrArg (fun f => f.app (op ⦋e⦌)
        (⟨simp' (c.restrict θ), hm⟩ : (Λ[c.n + 1, c.h.i] : SSet.{0}) _⦋e⦌))
        (S.horn_cell (newOf hR Ψ hold c))
      exact this.symm
    · rw [stepAct_inr_neg _ _ h]
      show (S.cell _).app _ (simp' _) =
        S.next.map θ.op ((S.cell (newOf hR Ψ hold c)).app _ (simp' ⟨c.s, c.mono⟩))
      rw [← NatTrans.naturality_apply, stdSimplex_map_simp']
      rfl

/-- The interpretation of the next effective stage. -/
noncomputable def nextHom : R.step.toSSet (step_lawful hR Ψ) ⟶ S.next where
  app Δ := ↾(nextFun hR Ψ hold Δ.unop.len)
  naturality Δ Δ' f := by
    ext x
    exact nextFun_natural hR Ψ hold f.unop x

/-- The inclusion of the effective stage into the next one. -/
def inlMap : R.toSSet hR ⟶ R.step.toSSet (step_lawful hR Ψ) where
  app _ := ↾(Sum.inl)
  naturality _ _ _ := rfl

/-- The effective horn data of a semantic new horn. -/
noncomputable def dataOf (N : S.New) : R.HornD N.1.n :=
  ⟨N.1.i, fun k => if hk : k = N.1.i then none else
    some (ψinv hR Ψ (N.1.map.app _ (horn.face N.1.i k hk)))⟩

omit [Mono S.inc] in
lemma map_face_δ {n : ℕ} {i : Fin (n + 3)} (g : (Λ[n + 2, i] : SSet.{0}) ⟶ S.cur)
    (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    S.cur.map (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))).op
        (g.app _ (horn.face i j hj)) =
      S.cur.map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))).op
        (g.app _ (horn.face i k hk)) := by
  have e := (horn.isCompatible_iff _).1 (horn.IsCompatible.of_hom g) j k hj hk hjk
  have hj' : horn.ι i j hj ≫ g = SSet.yonedaEquiv.symm (g.app _ (horn.face i j hj)) := by
    rw [horn_face_app, Equiv.symm_apply_apply]
  have hk' : horn.ι i k hk ≫ g = SSet.yonedaEquiv.symm (g.app _ (horn.face i k hk)) := by
    rw [horn_face_app, Equiv.symm_apply_apply]
  rw [hj', hk', stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at e
  exact SSet.yonedaEquiv.symm.injective e

include hold in
lemma dataOf_good (N : S.New) : (dataOf hR Ψ N).Good := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · by_cases hk : k = N.1.i <;> simp [dataOf, hk]
  · obtain ⟨⟨n, i, g⟩, hN⟩ := N
    obtain _ | n := n
    · trivial
    · intro j k hj hk hjk
      have hj' : j ≠ i := hj
      have hk' : k ≠ i := hk
      simp only [dataOf, hj', hk', ↓reduceDIte, Option.map_some]
      rw [← ψinv_map, ← ψinv_map, map_face_δ g j k hj hk hjk]
  · obtain ⟨⟨n, i, g⟩, hN⟩ := N
    rw [horn_factors_iff] at hN
    push Not at hN
    obtain ⟨k, hk, hy⟩ := hN
    refine ⟨k, ψinv hR Ψ (g.app _ (horn.face i k hk)), dite_eq_right hk, ?_⟩
    cases h : R.old n (ψinv hR Ψ (g.app _ (horn.face i k hk)))
    · rfl
    · obtain ⟨y, hy'⟩ := (hold n _).1 h
      rw [ψ_ψinv] at hy'
      exact (hy y hy').elim

/-- The cell map of a semantic new horn, degreewise. -/
noncomputable def cellFun (N : S.New) (d : ℕ) (s : (Δ[N.1.n + 1] : SSet.{0}) _⦋d⦌) :
    R.S d ⊕ R.Cell d :=
  if hs : InHorn N.1.i (stdSimplex.asOrderHom s) then
    .inl (ψinv hR Ψ (N.1.map.app _ ⟨s, (inHorn_iff _ _).1 hs⟩))
  else .inr ⟨N.1.n, dataOf hR Ψ N, dataOf_good hR Ψ hold N, stdSimplex.asOrderHom s,
    (stdSimplex.asOrderHom s).monotone, cover_of_not_inHorn hs⟩

omit [Mono S.inc] in
lemma dataOf_face (N : S.New) (hwf) (k : Fin (N.1.n + 2)) (hk : k ≠ N.1.i) :
    (dataOf hR Ψ N).face hwf k hk = ψinv hR Ψ (N.1.map.app _ (horn.face N.1.i k hk)) :=
  Option.some.inj (((dataOf hR Ψ N).faces_eq hwf k hk).symm.trans (dite_eq_right hk))

omit [Mono S.inc] in
lemma hornValue_dataOf (N : S.New) (hwf) {e : ℕ} (t : Fin (e + 1) →o Fin (N.1.n + 2))
    (ht : InHorn N.1.i t) (hm) :
    R.hornValue (dataOf hR Ψ N) hwf t ht = ψinv hR Ψ (N.1.map.app _ ⟨simp' t, hm⟩) := by
  rw [horn_app_eq _ t _ (firstMiss_spec _ _ ht), ψinv_map, ← dataOf_face hR Ψ N hwf]
  rfl

lemma asOrderHom_map {n d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (s : (Δ[n] : SSet.{0}) _⦋d⦌) :
    stdSimplex.asOrderHom ((Δ[n] : SSet.{0}).map θ.op s) =
      (stdSimplex.asOrderHom s).comp θ.toOrderHom := by
  rw [← simp'_asOrderHom s, stdSimplex_map_simp']
  rfl

lemma cellFun_natural (N : S.New) {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌)
    (s : (Δ[N.1.n + 1] : SSet.{0}) _⦋d⦌) :
    cellFun hR Ψ hold N e ((Δ[N.1.n + 1] : SSet.{0}).map θ.op s) =
      stepAct θ (cellFun hR Ψ hold N d s) := by
  by_cases hs : InHorn N.1.i (stdSimplex.asOrderHom s)
  · have hs' : InHorn N.1.i (stdSimplex.asOrderHom ((Δ[N.1.n + 1] : SSet.{0}).map θ.op s)) := by
      rw [asOrderHom_map]; exact inHorn_comp hs _
    rw [cellFun, cellFun, dite_eq_left hs, dite_eq_left hs', stepAct_inl, ← ψinv_map,
      ← NatTrans.naturality_apply]
    rfl
  · rw [cellFun, cellFun, dite_eq_right hs]
    by_cases h2 : InHorn N.1.i (stdSimplex.asOrderHom ((Δ[N.1.n + 1] : SSet.{0}).map θ.op s))
    · rw [dite_eq_left h2]
      have h2' : InHorn (dataOf hR Ψ N).i
          (Cell.restrict (R := R) ⟨N.1.n, dataOf hR Ψ N, dataOf_good hR Ψ hold N,
            stdSimplex.asOrderHom s, (stdSimplex.asOrderHom s).monotone,
            cover_of_not_inHorn hs⟩ θ) := by
        have := h2; rwa [asOrderHom_map] at this
      rw [stepAct_inr_pos _ _ h2']
      refine congrArg Sum.inl (Eq.symm ((hornValue_dataOf hR Ψ N _ _ h2'
        ((inHorn_iff _ _).1 h2')).trans ?_))
      congr 2
    · rw [dite_eq_right h2]
      have h2' : ¬ InHorn (dataOf hR Ψ N).i
          (Cell.restrict (R := R) ⟨N.1.n, dataOf hR Ψ N, dataOf_good hR Ψ hold N,
            stdSimplex.asOrderHom s, (stdSimplex.asOrderHom s).monotone,
            cover_of_not_inHorn hs⟩ θ) := by
        have := h2; rwa [asOrderHom_map] at this
      rw [stepAct_inr_neg _ _ h2']
      congr 2

/-- The cell map of a semantic new horn. -/
noncomputable def cellMap (N : S.New) :
    (Δ[N.1.n + 1] : SSet.{0}) ⟶ R.step.toSSet (step_lawful hR Ψ) where
  app Δ := ↾(cellFun hR Ψ hold N Δ.unop.len)
  naturality Δ Δ' f := by
    ext s
    exact cellFun_natural hR Ψ hold N f.unop s

lemma cellFun_of_mem (N : S.New) {d : ℕ} (s : (Δ[N.1.n + 1] : SSet.{0}) _⦋d⦌)
    (hs : s ∈ (horn.{0} (N.1.n + 1) N.1.i).obj (op ⦋d⦌)) :
    cellFun hR Ψ hold N d s = .inl (ψinv hR Ψ (N.1.map.app _ ⟨s, hs⟩)) :=
  dite_eq_left ((inHorn_iff _ _).2 hs)

lemma horn_cellMap (N : S.New) :
    Λ[N.1.n + 1, N.1.i].ι ≫ cellMap hR Ψ hold N = N.1.map ≫ Ψ.inv ≫ inlMap hR Ψ := by
  ext Δ ⟨s, hs⟩
  exact cellFun_of_mem hR Ψ hold N s hs

/-- The comparison map from the next semantic stage to the next effective stage. -/
noncomputable def nextInv : S.next ⟶ R.step.toSSet (step_lawful hR Ψ) :=
  S.descNext (Ψ.inv ≫ inlMap hR Ψ) (cellMap hR Ψ hold) (horn_cellMap hR Ψ hold)

lemma nextInv_toNext {d : ℕ} (y : S.cur _⦋d⦌) :
    (nextInv hR Ψ hold).app _ (S.toNext.app _ y) = .inl (ψinv hR Ψ y) := by
  have := congrArg (fun f => f.app (op ⦋d⦌) y) (S.toNext_descNext (Ψ.inv ≫ inlMap hR Ψ)
    (cellMap hR Ψ hold) (horn_cellMap hR Ψ hold))
  exact this

lemma nextInv_cell (N : S.New) {d : ℕ} (s : (Δ[N.1.n + 1] : SSet.{0}) _⦋d⦌) :
    (nextInv hR Ψ hold).app _ ((S.cell N).app _ s) = cellFun hR Ψ hold N d s := by
  have := congrArg (fun f => f.app (op ⦋d⦌) s) (S.cell_descNext (Ψ.inv ≫ inlMap hR Ψ)
    (cellMap hR Ψ hold) (horn_cellMap hR Ψ hold) N)
  exact this

omit [Mono S.inc] in
lemma semHorn_dataOf (N : S.New) (hg : (dataOf hR Ψ N).Good) :
    semHorn hR Ψ (dataOf hR Ψ N) hg = N.1.map := by
  apply horn.hom_ext
  intro j hj
  rw [semHorn_face]
  exact (congrArg (ψ hR Ψ) (dataOf_face hR Ψ N _ j hj)).trans (ψ_ψinv hR Ψ _)

lemma newOf_dataOf (N : S.New) {d : ℕ} (s : Fin (d + 1) → Fin (N.1.n + 2)) (hs) (hc) :
    newOf hR Ψ hold (⟨N.1.n, dataOf hR Ψ N, dataOf_good hR Ψ hold N, s, hs, hc⟩ : R.Cell d) =
      N := by
  obtain ⟨⟨n, i, g⟩, hN⟩ := N
  apply Subtype.ext
  exact congrArg (HornIn.mk n i) (semHorn_dataOf hR Ψ ⟨⟨n, i, g⟩, hN⟩ (dataOf_good hR Ψ hold _))

omit [Mono S.inc] in
lemma face_none {n : ℕ} {h : R.HornD n} (hg : h.Good) : h.faces h.i = none := by
  have := hg.1 h.i
  simpa using this

omit [Mono S.inc] in
lemma HornD.ext' {n : ℕ} {a b : R.HornD n} (hi : a.i = b.i) (hf : a.faces = b.faces) : a = b := by
  cases a; cases b; simp_all

lemma dataOf_newOf {d : ℕ} (c : R.Cell d) : dataOf hR Ψ (newOf hR Ψ hold c) = c.h := by
  refine HornD.ext' (n := c.n) rfl ?_
  funext k
  show (if hk : k = c.h.i then none
    else some (ψinv hR Ψ ((semHorn hR Ψ c.h c.good).app _ (horn.face c.h.i k hk)))) = c.h.faces k
  by_cases hk : k = c.h.i
  · rw [dite_eq_left hk, hk, face_none c.good]
  · rw [dite_eq_right hk, semHorn_face, ψinv_ψ, c.h.faces_eq c.good.1 k hk]

lemma nextInv_nextFun {d : ℕ} (x : R.S d ⊕ R.Cell d) :
    (nextInv hR Ψ hold).app _ (nextFun hR Ψ hold d x) = x := by
  rcases x with y | c
  · exact (nextInv_toNext hR Ψ hold _).trans (congrArg Sum.inl (ψinv_ψ hR Ψ y))
  · refine (nextInv_cell hR Ψ hold _ _).trans ?_
    have hn : ¬ InHorn (newOf hR Ψ hold c).1.i (stdSimplex.asOrderHom (simp' ⟨c.s, c.mono⟩)) :=
      fun ⟨k, hk, hx⟩ => (fun ⟨x, hx'⟩ => hx x hx') (c.cover k hk)
    refine (dite_eq_right hn).trans ?_
    exact congrArg Sum.inr (Cell.ext' rfl (heq_of_eq (dataOf_newOf hR Ψ hold c)) HEq.rfl)

omit [Mono S.inc] in
lemma cell_app_eq (M N : S.New) (h : M = N) {d : ℕ} (t : Fin (d + 1) →o Fin (M.1.n + 2))
    (s : (Δ[N.1.n + 1] : SSet.{0}) _⦋d⦌) (hts : ∀ x, (t x).val = (s x).val) :
    (S.cell M).app (op ⦋d⦌) (simp' t) = (S.cell N).app (op ⦋d⦌) s := by
  subst h
  congr 1
  ext x
  exact hts x

lemma nextFun_cellFun (N : S.New) {d : ℕ} (s : (Δ[N.1.n + 1] : SSet.{0}) _⦋d⦌) :
    nextFun hR Ψ hold d (cellFun hR Ψ hold N d s) = (S.cell N).app _ s := by
  by_cases hs : InHorn N.1.i (stdSimplex.asOrderHom s)
  · rw [cellFun, dite_eq_left hs]
    change S.toNext.app _ (ψ hR Ψ (ψinv hR Ψ _)) = _
    rw [ψ_ψinv]
    have := congrArg (fun f => f.app (op ⦋d⦌) (⟨s, (inHorn_iff _ _).1 hs⟩ :
      (Λ[N.1.n + 1, N.1.i] : SSet.{0}) _⦋d⦌)) (S.horn_cell N)
    exact this.symm
  · rw [cellFun, dite_eq_right hs]
    exact cell_app_eq _ _ (newOf_dataOf hR Ψ hold N _ _ _) _ _ fun _ => rfl

/-- The next effective stage is isomorphic to the next semantic stage. -/
noncomputable def nextIso : R.step.toSSet (step_lawful hR Ψ) ≅ S.next where
  hom := nextHom hR Ψ hold
  inv := nextInv hR Ψ hold
  hom_inv_id := by
    ext Δ x
    exact nextInv_nextFun hR Ψ hold x
  inv_hom_id := by
    apply S.next_hom_ext
    · rw [nextInv, S.toNext_descNext_assoc, Category.comp_id, Category.assoc]
      have : inlMap hR Ψ ≫ nextHom hR Ψ hold = Ψ.hom ≫ S.toNext := by ext; rfl
      rw [this, Iso.inv_hom_id_assoc]
    · intro N
      rw [nextInv, S.cell_descNext_assoc, Category.comp_id]
      ext Δ s
      exact nextFun_cellFun hR Ψ hold N s

lemma nextIso_inl {d : ℕ} (x : R.S d) :
    (nextIso hR Ψ hold).hom.app (op ⦋d⦌) (.inl x) = S.toNext.app _ (ψ hR Ψ x) := rfl

lemma nextIso_old {d : ℕ} (x : R.S d ⊕ R.Cell d) :
    R.step.old d x = true ↔ ∃ y, S.toNext.app (op ⦋d⦌) y = (nextIso hR Ψ hold).hom.app (op ⦋d⦌) x := by
  rcases x with x | c
  · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩
  · refine ⟨fun h => absurd h Bool.false_ne_true, fun ⟨y, hy⟩ => ?_⟩
    have := congrArg ((nextInv hR Ψ hold).app (op ⦋d⦌)) hy
    rw [nextInv_toNext] at this
    exact absurd (this.trans (nextInv_nextFun hR Ψ hold (.inr c))) Sum.inl_ne_inr

end StepIso

/-! ## The tower of effective stages -/

section Tower

open Raw

/-- The input with no old simplices (stage `0` has the empty previous stage). -/
def base (R0 : Raw) : Raw := { R0 with old := fun _ _ => false }

/-- The effective stages of the free chosen Kan complex on `R0`. Computable. -/
def eff (R0 : Raw) : ℕ → Raw
  | 0 => base R0
  | m + 1 => (eff R0 m).step

variable {R0 : Raw} (h0 : R0.Lawful)

include h0

lemma base_lawful : (base R0).Lawful := ⟨h0.1, h0.2, h0.3⟩

/-- The input simplicial set `A` presented by the effective data `R0`. -/
def input : SSet.{0} := (base R0).toSSet (base_lawful h0)

instance mono_emptyTo (Y : SSet.{0}) : Mono (Free.emptyTo Y) :=
  ⟨fun g _ _ => by ext Δ x; exact (g.app Δ x).elim⟩

instance mono_stage_inc (m : ℕ) : Mono (Free.stage (input h0) m).inc := by
  cases m with
  | zero => exact mono_emptyTo _
  | succ m => exact (Free.stage (input h0) m).mono_toNext

/-- A stage of the comparison: lawfulness, an isomorphism with the `m`-th stage of the free
construction, and the identification of the old simplices with the previous stage. -/
structure StageIso (m : ℕ) : Type 1 where
  lawful : (eff R0 m).Lawful
  iso : (eff R0 m).toSSet lawful ≅ Free.X (input h0) m
  old : ∀ d (x : (eff R0 m).S d), (eff R0 m).old d x = true ↔
    ∃ y, (Free.stage (input h0) m).inc.app (op ⦋d⦌) y = iso.hom.app (op ⦋d⦌) x

/-- The comparison at every stage. -/
noncomputable def stageIso : (m : ℕ) → StageIso h0 m
  | 0 => ⟨base_lawful h0, Iso.refl _, fun _ _ =>
      ⟨fun h => absurd h Bool.false_ne_true, fun ⟨y, _⟩ => (y : PEmpty).elim⟩⟩
  | m + 1 =>
    let g := stageIso m
    ⟨step_lawful g.lawful g.iso, nextIso g.lawful g.iso g.old,
      fun _ x => nextIso_old g.lawful g.iso g.old x⟩

/-- The interpretation of a stage-`m` code in the free chosen Kan complex. -/
noncomputable def interp {m d : ℕ} (x : (eff R0 m).S d) : (Free.obj (input h0)) _⦋d⦌ :=
  (Free.ιStage (input h0) m).app _ ((stageIso h0 m).iso.hom.app (op ⦋d⦌) x)

lemma interp_inl {m d : ℕ} (x : (eff R0 m).S d) :
    interp h0 (m := m + 1) (.inl x : (eff R0 m).S d ⊕ (eff R0 m).Cell d) = interp h0 x := by
  unfold interp
  change (Free.ιStage _ (m + 1)).app _ ((Free.incl (input h0) m).app _
    ((stageIso h0 m).iso.hom.app (op ⦋d⦌) x)) = _
  rw [← Free.incl_ιStage (input h0) m]
  rfl

lemma interp_act {m d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌) (x : (eff R0 m).S d) :
    interp h0 ((eff R0 m).act θ x) = (Free.obj (input h0)).map θ.op (interp h0 x) := by
  unfold interp
  rw [← NatTrans.naturality_apply]
  congr 1
  exact ψ_act (stageIso h0 m).lawful (stageIso h0 m).iso θ x

lemma interp_injective {m d : ℕ} : Function.Injective (interp h0 (m := m) (d := d)) := by
  intro a b h
  have hi : Function.Injective ((Free.ιStage (input h0) m).app (op ⦋d⦌)) :=
    (mono_iff_injective _).1 inferInstance
  have := hi h
  exact ψ_injective (stageIso h0 m).lawful (stageIso h0 m).iso this

lemma interp_surjective {d : ℕ} (y : (Free.obj (input h0)) _⦋d⦌) :
    ∃ (m : ℕ) (x : (eff R0 m).S d), interp h0 x = y := by
  obtain ⟨m, g, hg⟩ := Free.exists_factor (input h0) (SSet.yonedaEquiv.symm y)
  refine ⟨m, ψinv (stageIso h0 m).lawful (stageIso h0 m).iso (SSet.yonedaEquiv g), ?_⟩
  unfold interp
  have e := ψ_ψinv (stageIso h0 m).lawful (stageIso h0 m).iso (SSet.yonedaEquiv g)
  refine (congrArg ((Free.ιStage (input h0) m).app (op ⦋d⦌)) e).trans ?_
  rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]

end Tower

/-! ## Words, the decidable certificate check and the fair search -/

section Search

open Raw

variable (R0 : Raw)

/-- A finite-stage horn word of degree `d`: a stage and an effective simplex there. -/
abbrev Word (d : ℕ) : Type := Σ m : ℕ, (eff R0 m).S d

variable {R0}

/-- Lift a code by `k` stages (computable: iterated `Sum.inl`). -/
def liftBy {d : ℕ} : {m : ℕ} → (k : ℕ) → (eff R0 m).S d → (eff R0 (m + k)).S d
  | _, 0, x => x
  | _, k + 1, x => (.inl (liftBy k x) : (eff R0 _).S d ⊕ (eff R0 _).Cell d)

/-- Transport a code along an equality of stages. -/
def castStage {d m m' : ℕ} (h : m = m') (x : (eff R0 m).S d) : (eff R0 m').S d := h ▸ x

/-- Decidable equality of words: compare both at the stage `m + m'`. Computable. -/
def wordEq {d : ℕ} (a b : Word R0 d) : Bool :=
  decide (liftBy b.1 a.2 = castStage (Nat.add_comm b.1 a.1) (liftBy a.1 b.2))

/-- The faces of a word. -/
def wordFace {n : ℕ} (j : Fin (n + 2)) (w : Word R0 (n + 1)) : Word R0 n :=
  ⟨w.1, (eff R0 w.1).act (SimplexCategory.δ j) w.2⟩

/-- The decidable candidate check: the faces of the candidate are the given boundary words. -/
def check {n : ℕ} (b : Fin (n + 2) → Word R0 n) (c : Word R0 (n + 1)) : Bool :=
  (List.finRange (n + 2)).all fun j => wordEq (wordFace j c) (b j)

/-- All words of stage `≤ N` in degree `d` (a cumulative, fair enumeration). -/
def cands (N d : ℕ) : List (Word R0 d) :=
  (List.range (N + 1)).flatMap fun m => ((eff R0 m).enum d).map fun x => ⟨m, x⟩

/-- Search among the candidates of stage `≤ N`. Computable. -/
def search {n : ℕ} (b : Fin (n + 2) → Word R0 n) (N : ℕ) : Option (Word R0 (n + 1)) :=
  (cands N (n + 1)).find? (check b)

variable (h0 : R0.Lawful)

/-- The interpretation of a word. -/
noncomputable def Word.interp {d : ℕ} (w : Word R0 d) : (Free.obj (input h0)) _⦋d⦌ :=
  HornSearch.interp h0 w.2

/-- `σ` fills the boundary words `b`. -/
def Fills {n : ℕ} (b : Fin (n + 2) → Word R0 n) (σ : (Free.obj (input h0)) _⦋n + 1⦌) : Prop :=
  ∀ j, (Free.obj (input h0)).δ j σ = (b j).interp h0

lemma interp_liftBy {d m : ℕ} (k : ℕ) (x : (eff R0 m).S d) :
    interp h0 (liftBy k x) = interp h0 x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (interp_inl h0 _).trans ih

lemma interp_castStage {d m m' : ℕ} (h : m = m') (x : (eff R0 m).S d) :
    interp h0 (castStage h x) = interp h0 x := by
  subst h; rfl

lemma wordEq_iff {d : ℕ} (a b : Word R0 d) : wordEq a b = true ↔ a.interp h0 = b.interp h0 := by
  rw [wordEq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg (interp h0) h
    rwa [interp_castStage, interp_liftBy, interp_liftBy] at this
  · intro h
    apply interp_injective h0
    rw [interp_castStage, interp_liftBy, interp_liftBy]
    exact h

lemma wordFace_interp {n : ℕ} (j : Fin (n + 2)) (w : Word R0 (n + 1)) :
    (wordFace j w).interp h0 = (Free.obj (input h0)).δ j (w.interp h0) :=
  interp_act h0 _ _

/-- The check is sound and complete for each candidate. -/
theorem check_iff {n : ℕ} (b : Fin (n + 2) → Word R0 n) (c : Word R0 (n + 1)) :
    check b c = true ↔ Fills h0 b (c.interp h0) := by
  simp only [check, List.all_eq_true, List.mem_finRange, true_implies, wordEq_iff h0,
    wordFace_interp, Fills]

include h0 in
/-- Fairness: every word occurs in the enumeration from its stage on. -/
lemma mem_cands {d N : ℕ} (w : Word R0 d) (hw : w.1 ≤ N) : w ∈ cands N d := by
  obtain ⟨m, x⟩ := w
  simp only [cands, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨m, Nat.lt_succ_of_le hw, x, (stageIso h0 m).lawful.enum_complete d x, rfl⟩

/-- Soundness of the search. -/
theorem search_sound {n : ℕ} (b : Fin (n + 2) → Word R0 n) {N : ℕ} {c : Word R0 (n + 1)}
    (h : search b N = some c) : Fills h0 b (c.interp h0) :=
  (check_iff h0 b c).1 (List.find?_some h)

/-- Completeness and termination of the search, whenever a filler exists in the ordinary
free construction. -/
theorem search_complete {n : ℕ} (b : Fin (n + 2) → Word R0 n)
    (hex : ∃ σ, Fills h0 b σ) : ∃ N, (search b N).isSome := by
  obtain ⟨σ, hσ⟩ := hex
  obtain ⟨m, x, rfl⟩ := interp_surjective h0 σ
  refine ⟨m, ?_⟩
  rw [search, List.find?_isSome]
  exact ⟨⟨m, x⟩, mem_cands h0 ⟨m, x⟩ le_rfl, (check_iff h0 b ⟨m, x⟩).2 hσ⟩

/-- The search succeeds at some bound iff a filler exists. -/
theorem exists_search_iff {n : ℕ} (b : Fin (n + 2) → Word R0 n) :
    (∃ N, (search b N).isSome) ↔ ∃ σ, Fills h0 b σ := by
  refine ⟨fun ⟨N, hN⟩ => ?_, search_complete h0 b⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hN
  exact ⟨_, search_sound h0 b hc⟩

/-- The unbounded search, run with the existence of a filler as its termination proof. It is
computable: `Nat.find` over the decidable predicate `(search b N).isSome`. -/
def findFiller {n : ℕ} (b : Fin (n + 2) → Word R0 n) (h : ∃ N, (search b N).isSome) :
    Word R0 (n + 1) :=
  (search b (Nat.find h)).get (Nat.find_spec h)

theorem findFiller_fills {n : ℕ} (b : Fin (n + 2) → Word R0 n) (hex : ∃ σ, Fills h0 b σ) :
    Fills h0 b ((findFiller b (search_complete h0 b hex)).interp h0) :=
  search_sound h0 b (Option.some_get _).symm

end Search

/-! ## Effective inputs: subcomplexes of standard simplices -/

section Examples

open Raw

/-- The effective subcomplex of `Δ[k]` cut out by a Boolean predicate `P` on monotone maps,
assumed closed under precomposition. The simplices of degree `d` are the monotone maps
`Fin (d + 1) → Fin (k + 1)` satisfying `P`. Finite in every degree. -/
def subSimplex (k : ℕ) (P : ∀ {d : ℕ}, (Fin (d + 1) → Fin (k + 1)) → Bool)
    (hP : ∀ {d e : ℕ} (s : Fin (d + 1) → Fin (k + 1)) (θ : Fin (e + 1) → Fin (d + 1)),
      P s = true → P (s ∘ θ) = true) : Raw where
  S d := {s : Fin (d + 1) → Fin (k + 1) // Monotone s ∧ P s = true}
  deq _ := inferInstance
  act θ s := ⟨s.1 ∘ θ.toOrderHom, s.2.1.comp θ.toOrderHom.monotone, hP _ _ s.2.2⟩
  enum d := (allFuns (List.finRange (k + 1)) (d + 1)).filterMap fun s =>
    if hs : Monotone s ∧ P s = true then some ⟨s, hs⟩ else none
  old _ _ := false

lemma subSimplex_lawful (k : ℕ) (P : ∀ {d : ℕ}, (Fin (d + 1) → Fin (k + 1)) → Bool) (hP) :
    (subSimplex k P hP).Lawful where
  act_id _ _ := rfl
  act_comp _ _ _ := rfl
  enum_complete d s := by
    exact List.mem_filterMap.2
      ⟨s.1, mem_allFuns _ _ _ fun _ => List.mem_finRange _, dite_eq_left s.2⟩

/-- The effective standard simplex `Δ[k]`. -/
def effSimplex (k : ℕ) : Raw := subSimplex k (fun _ => true) (fun _ _ _ => rfl)

/-- The effective horn `Λ[k + 1, i]`: monotone maps missing some vertex `j ≠ i`. -/
def effHorn (k : ℕ) (i : Fin (k + 2)) : Raw :=
  subSimplex (k + 1) (fun s => decide (InHorn i s)) (fun _ θ h => by
    rw [decide_eq_true_iff] at h ⊢
    exact inHorn_comp h θ)

/-- A vertex of a subcomplex of a standard simplex, as a word of stage `0`. -/
def vertexWord {k : ℕ} {P : ∀ {d : ℕ}, (Fin (d + 1) → Fin (k + 1)) → Bool} {hP}
    (v : Fin (k + 1)) (hv : P (fun _ : Fin 1 => v) = true) : Word (subSimplex k P hP) 0 :=
  ⟨0, ⟨fun _ => v, fun _ _ _ => le_rfl, hv⟩⟩

end Examples

end HornSearch

end NaturalCoherence
