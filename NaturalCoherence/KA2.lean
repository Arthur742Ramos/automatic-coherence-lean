import NaturalCoherence.KZ2

/-!
# An explicit `K(A, 2)` for an arbitrary additive commutative group `A`

This generalizes `KZ2.lean` from `ℤ` to any `A` with `[AddCommGroup A]` (no torsion-freeness
is assumed; in particular `A = ZMod 2` is allowed).

* `Cocycle2A.C A k`: normalized `A`-valued `2`-cocycles on `Fin k`. `Cocycle2A.ofCochain` takes
  an *alternating* `1`-cochain (antisymmetric and zero on the diagonal; antisymmetry alone does
  not force the diagonal to vanish when `A` has `2`-torsion).
* `KA2 A`: the simplicial set of these cocycles, functorial by precomposition;
  `kanComplex_KA2`: it is a Kan complex (cone construction at the missing vertex).
* `KA2Kan A`: the native Kan complex (filler function chosen classically; no property of the
  chosen fillers is used except the horn equations).
* `KA2Kan.nonempty_path3_iff`: a native `Path3 α β` exists iff the labels of `α` and `β` in `A`
  agree. `KA2Kan.trackValEquiv`: comparison classes between any two parallel paths are `A`.
  `KA2Kan.val_transPath2`, `KA2Kan.trackVal_compose`: vertical composition adds labels.
* `KA2Kan.pi2MulEquiv`: Mathlib's `π_ 2` of the geometric realization of `KA2Kan A` is
  isomorphic, as a group, to `Multiplicative A`.

Specialization (`KA2.int_eq`, `KA2Kan.int_eq`, `KA2Kan.trackValEquiv_int`,
`KA2Kan.pi2MulEquiv_int`): at `A = ℤ` the construction is definitionally `KZ2`/`KZ2Kan`, and the
generic equivalences agree with the `KZ2Kan` ones, which are kept unchanged.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

/-- Close `X = Y` from `E = 0` when `X - Y` is `E` or `-E` as a formal sum. -/
theorem eq_of_lin {A : Type*} [AddCommGroup A] {X Y E : A} (hE : E = 0)
    (h : X - Y = E ∨ X - Y = -E) : X = Y := by
  rcases h with h | h
  · exact sub_eq_zero.1 (h.trans hE)
  · exact sub_eq_zero.1 (h.trans (by rw [hE, neg_zero]))

/-- `lin_from h`: prove `X = Y` from `h : E = 0` with `X - Y = ±E` checked by `abel`. -/
macro "lin_from " h:term : tactic =>
  `(tactic| (refine eq_of_lin $h ?_; first | (left; abel1) | (right; abel1)))

namespace Cocycle2A

open Cocycle

variable (A : Type) [AddCommGroup A]

/-- Normalized `A`-valued `2`-cocycles on `Fin k`. -/
def C (k : ℕ) : Type :=
  {a : Fin k → Fin k → Fin k → A //
    (∀ p q r s, a q r s - a p r s + a p q s - a p q r = 0) ∧
      (∀ p q, a p p q = 0) ∧ (∀ p q, a p q q = 0) ∧ (∀ p q, a p q p = 0)}

variable {A} {k : ℕ}

lemma C.cocycle (a : C A k) (p q r s : Fin k) :
    a.1 q r s - a.1 p r s + a.1 p q s - a.1 p q r = 0 := a.2.1 p q r s

lemma C.left (a : C A k) (p q : Fin k) : a.1 p p q = 0 := a.2.2.1 p q

lemma C.right (a : C A k) (p q : Fin k) : a.1 p q q = 0 := a.2.2.2.1 p q

lemma C.outer (a : C A k) (p q : Fin k) : a.1 p q p = 0 := a.2.2.2.2 p q

/-- Swapping the last two arguments changes the sign. -/
lemma C.swap12 (a : C A k) (p q r : Fin k) : a.1 p r q = -a.1 p q r := by
  have h := a.cocycle p q r q
  rw [a.outer, a.right] at h
  lin_from h

/-- Swapping the first two arguments changes the sign. -/
lemma C.swap01 (a : C A k) (p q r : Fin k) : a.1 q p r = -a.1 p q r := by
  have h := a.cocycle p q p r
  rw [a.left, a.outer] at h
  lin_from h

/-- The cone formula: `a` is the coboundary of its restriction to the star of `o`. -/
lemma C.cone (a : C A k) (o p q r : Fin k) :
    a.1 p q r = a.1 o q r - a.1 o p r + a.1 o p q := by
  have := a.cocycle o p q r
  lin_from this

/-- The coboundary of an alternating `1`-cochain is a normalized `2`-cocycle. -/
def ofCochain (b : Fin k → Fin k → A) (hb : ∀ p q, b q p = -b p q) (hd : ∀ p, b p p = 0) :
    C A k :=
  ⟨fun p q r => b q r - b p r + b p q,
    ⟨fun _ _ _ _ => by dsimp only; abel,
      fun p q => by simp [hd],
      fun p q => by simp [hd],
      fun p q => by simp [hd, hb p q]⟩⟩

@[simp]
lemma ofCochain_apply (b : Fin k → Fin k → A) (hb : ∀ p q, b q p = -b p q)
    (hd : ∀ p, b p p = 0) (p q r : Fin k) :
    (ofCochain b hb hd).1 p q r = b q r - b p r + b p q := rfl

/-- The zero cocycle. -/
def zero (k : ℕ) : C A k := ofCochain (fun _ _ => 0) (fun _ _ => by simp) (fun _ => rfl)

/-- On `Fin 3`, a normalized `2`-cocycle is determined by its value on `(0, 1, 2)`. -/
lemma C.eq_of_val (a b : C A 3) (h : a.1 0 1 2 = b.1 0 1 2) : a = b := by
  have star : ∀ c : C A 3, ∀ q r : Fin 3, c.1 0 q r =
      if q = 1 ∧ r = 2 then c.1 0 1 2 else if q = 2 ∧ r = 1 then -c.1 0 1 2 else 0 := by
    intro c q r
    have h21 : c.1 0 2 1 = -c.1 0 1 2 := c.swap12 0 1 2
    fin_cases q <;> fin_cases r <;> simp [c.left, c.right, c.outer, h21]
  apply Subtype.ext
  funext p q r
  rw [a.cone 0 p q r, b.cone 0 p q r, star a q r, star a p r, star a p q, star b q r, star b p r,
    star b p q, h]

lemma C.subsingleton_two : Subsingleton (C A 2) := by
  constructor
  intro a b
  apply Subtype.ext
  funext p q r
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [C.left, C.right, C.outer]

section Glue

variable {m : ℕ} {i : Fin (m + 4)} (a : ∀ j : Fin (m + 4), j ≠ i → C A (m + 3))
  (hcomp : ∀ (j l : Fin (m + 4)) (hj : j ≠ i) (hl : l ≠ i) (hjl : j < l) (p q r : Fin (m + 2)),
    (a j hj).1 ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove p)
        ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove q)
        ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove r) =
      (a l hl).1 ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove p)
        ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove q)
        ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove r))

include hcomp in
/-- Two faces agree on any three vertices they share (the case `l < l'`). -/
lemma indep_lt (l l' : Fin (m + 4)) (hl : l ≠ i) (hl' : l' ≠ i) (hll' : l < l')
    (x y z : Fin (m + 4)) (hxl : x ≠ l) (hxl' : x ≠ l') (hyl : y ≠ l) (hyl' : y ≠ l')
    (hzl : z ≠ l) (hzl' : z ≠ l') :
    (a l hl).1 (pos l x hxl) (pos l y hyl) (pos l z hzl) =
      (a l' hl').1 (pos l' x hxl') (pos l' y hyl') (pos l' z hzl') := by
  have key : ∀ w (hwl : w ≠ l) (hwl' : w ≠ l'), ∃ p : Fin (m + 2),
      pos l w hwl = (l'.pred (Fin.ne_zero_of_lt hll')).succAbove p ∧
      pos l' w hwl' = (l.castPred (Fin.ne_last_of_lt hll')).succAbove p := by
    intro w hwl hwl'
    have hne : pos l w hwl ≠ l'.pred (Fin.ne_zero_of_lt hll') := by
      intro h
      apply hwl'
      rw [← succAbove_pos l w hwl, h]
      ext
      have hv : l.val < l'.val := hll'
      rw [val_succAbove]
      simp only [Fin.val_pred]
      split_ifs <;> omega
    refine ⟨pos _ _ hne, (succAbove_pos _ _ _).symm, ?_⟩
    rw [pos_eq_iff, ← succAbove_succAbove l l' hll', succAbove_pos, succAbove_pos]
  obtain ⟨p, hp, hp'⟩ := key x hxl hxl'
  obtain ⟨q, hq, hq'⟩ := key y hyl hyl'
  obtain ⟨r, hr, hr'⟩ := key z hzl hzl'
  rw [hp, hq, hr, hp', hq', hr']
  exact hcomp l l' hl hl' hll' p q r

include hcomp in
lemma indep (l l' : Fin (m + 4)) (hl : l ≠ i) (hl' : l' ≠ i)
    (x y z : Fin (m + 4)) (hxl : x ≠ l) (hxl' : x ≠ l') (hyl : y ≠ l) (hyl' : y ≠ l')
    (hzl : z ≠ l) (hzl' : z ≠ l') :
    (a l hl).1 (pos l x hxl) (pos l y hyl) (pos l z hzl) =
      (a l' hl').1 (pos l' x hxl') (pos l' y hyl') (pos l' z hzl') := by
  rcases lt_trichotomy l l' with h | rfl | h
  · exact indep_lt a hcomp l l' hl hl' h x y z hxl hxl' hyl hyl' hzl hzl'
  · rfl
  · exact (indep_lt a hcomp l' l hl' hl h x y z hxl' hxl hyl' hyl hzl' hzl).symm

/-- The cone `1`-cochain at the missing vertex `i`. -/
noncomputable def coneCochain (q r : Fin (m + 4)) : A :=
  (a (Cocycle2.other i q r) (Cocycle2.other_ne_i i q r)).1
    (pos _ i (Cocycle2.other_ne_i i q r).symm)
    (pos _ q (Cocycle2.other_ne_q i q r).symm) (pos _ r (Cocycle2.other_ne_r i q r).symm)

include hcomp in
lemma coneCochain_antisymm (q r : Fin (m + 4)) : coneCochain a r q = -coneCochain a q r := by
  unfold coneCochain
  rw [indep a hcomp (Cocycle2.other i r q) (Cocycle2.other i q r) (Cocycle2.other_ne_i _ _ _)
    (Cocycle2.other_ne_i _ _ _) i r q
    (Cocycle2.other_ne_i _ _ _).symm (Cocycle2.other_ne_i _ _ _).symm
    (Cocycle2.other_ne_q _ _ _).symm (Cocycle2.other_ne_r _ _ _).symm
    (Cocycle2.other_ne_r _ _ _).symm (Cocycle2.other_ne_q _ _ _).symm, C.swap12]

lemma coneCochain_diag (q : Fin (m + 4)) : coneCochain a q q = 0 := by
  unfold coneCochain
  exact C.right _ _ _

include hcomp in
lemma coneCochain_succAbove (j : Fin (m + 4)) (hj : j ≠ i) (q r : Fin (m + 3)) :
    coneCochain a (j.succAbove q) (j.succAbove r) = (a j hj).1 (pos j i hj.symm) q r := by
  unfold coneCochain
  rw [indep a hcomp _ j _ hj i (j.succAbove q) (j.succAbove r)
    (Cocycle2.other_ne_i _ _ _).symm hj.symm
    (Cocycle2.other_ne_q _ _ _).symm (Fin.succAbove_ne j q) (Cocycle2.other_ne_r _ _ _).symm
    (Fin.succAbove_ne j r), pos_succAbove, pos_succAbove]

include hcomp in
/-- **Gluing normalized `A`-valued `2`-cocycles along a horn** (of dimension at least three). -/
theorem glue : ∃ B : C A (m + 4), ∀ (j : Fin (m + 4)) (hj : j ≠ i) (p q r : Fin (m + 3)),
    B.1 (j.succAbove p) (j.succAbove q) (j.succAbove r) = (a j hj).1 p q r := by
  refine ⟨ofCochain (coneCochain a) (coneCochain_antisymm a hcomp) (coneCochain_diag a),
    fun j hj p q r => ?_⟩
  rw [ofCochain_apply, coneCochain_succAbove a hcomp j hj, coneCochain_succAbove a hcomp j hj,
    coneCochain_succAbove a hcomp j hj, ← C.cone]

end Glue

end Cocycle2A

open Cocycle2A

/-! ### The Kan complex `KA2 A` -/

variable (A : Type) [AddCommGroup A]

/-- The simplicial set of normalized `A`-valued `2`-cocycles: a model of `K(A, 2)`. -/
def KA2 : SSet.{u} where
  obj m := ULift.{u} (Cocycle2A.C A (m.unop.len + 1))
  map θ := ↾fun a => ⟨⟨fun p q r => a.down.1 (θ.unop.toOrderHom p) (θ.unop.toOrderHom q)
      (θ.unop.toOrderHom r),
    ⟨fun _ _ _ _ => a.down.2.1 _ _ _ _, fun _ _ => a.down.2.2.1 _ _,
      fun _ _ => a.down.2.2.2.1 _ _, fun _ _ => a.down.2.2.2.2 _ _⟩⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {A}

/-- A `k`-simplex of `KA2 A` from a cocycle on `Fin (k + 1)`. -/
def KA2.mk {k : ℕ} (a : Cocycle2A.C A (k + 1)) : (KA2.{u} A) _⦋k⦌ := ⟨a⟩

/-- The cocycle of a `k`-simplex of `KA2 A`. -/
def KA2.val {k : ℕ} (x : (KA2.{u} A) _⦋k⦌) : Cocycle2A.C A (k + 1) := x.down

lemma KA2.ext' {k : ℕ} {x y : (KA2.{u} A) _⦋k⦌}
    (h : ∀ p q r, (KA2.val x).1 p q r = (KA2.val y).1 p q r) : x = y := by
  apply ULift.ext
  apply Subtype.ext
  funext p q r
  exact h p q r

lemma KA2_δ_apply {k : ℕ} (j : Fin (k + 2)) (a : (KA2.{u} A) _⦋k + 1⦌) (p q r : Fin (k + 1)) :
    ((KA2 A).δ j a).down.1 p q r = a.down.1 (j.succAbove p) (j.succAbove q) (j.succAbove r) :=
  rfl

instance KA2.subsingleton_one : Subsingleton ((KA2.{u} A) _⦋1⦌) :=
  ⟨fun a b => congrArg ULift.up ((C.subsingleton_two).elim a.down b.down)⟩

instance KA2.subsingleton_zero : Subsingleton ((KA2.{u} A) _⦋0⦌) := by
  constructor
  intro a b
  apply KA2.ext'
  intro p q r
  fin_cases p; fin_cases q
  exact (C.left _ _ _).trans (C.left _ _ _).symm

variable (A) in
/-- `KA2 A` is a Kan complex. -/
instance kanComplex_KA2 : KanComplex (KA2.{u} A) := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    refine ⟨yonedaEquiv.symm (KA2.mk (k := 1) (Cocycle2A.zero 2)), fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact Subsingleton.elim _ _
  | succ n =>
  cases n with
  | zero =>
    refine ⟨yonedaEquiv.symm (KA2.mk (k := 2) (Cocycle2A.zero 3)), fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact Subsingleton.elim (α := (KA2.{u} A) _⦋1⦌) _ _
  | succ m =>
    let a : ∀ j : Fin (m + 4), j ≠ i → Cocycle2A.C A (m + 3) := fun j hj =>
      KA2.val (yonedaEquiv (f j hj))
    have hcomp : ∀ (j l : Fin (m + 4)) (hj : j ≠ i) (hl : l ≠ i) (hjl : j < l)
        (p q r : Fin (m + 2)),
        (a j hj).1 ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove p)
            ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove q)
            ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove r) =
          (a l hl).1 ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove p)
            ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove q)
            ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove r) := by
      intro j l hj hl hjl p q r
      have h := (horn.isCompatible_iff f).1 hf j l hj hl hjl
      rw [← yonedaEquiv.symm_apply_apply (f j hj), ← yonedaEquiv.symm_apply_apply (f l hl),
        stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at h
      exact congrArg (fun x : (KA2.{u} A) _⦋m + 1⦌ => (KA2.val x).1 p q r)
        (yonedaEquiv.symm.injective h)
    obtain ⟨B, hB⟩ := Cocycle2A.glue a hcomp
    refine ⟨yonedaEquiv.symm (KA2.mk (k := m + 3) B), fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact KA2.ext' fun p q r => hB j hj p q r

/-! ### Two-simplices of `KA2 A` carry an element of `A` -/

/-- The label in `A` carried by a `2`-simplex of `KA2 A`. -/
def KA2.val2 (x : (KA2.{u} A) _⦋2⦌) : A := x.down.1 0 1 2

lemma KA2.eq_of_val2 {x y : (KA2.{u} A) _⦋2⦌} (h : KA2.val2 x = KA2.val2 y) : x = y :=
  by cases x; cases y; exact congrArg ULift.up (C.eq_of_val _ _ h)

/-- The alternating `1`-cochain on `Fin 3` with `b 1 2 = n`, `b 2 1 = -n` and zero elsewhere. -/
def labelCochain (n : A) (q r : Fin 3) : A :=
  if q = 1 ∧ r = 2 then n else if q = 2 ∧ r = 1 then -n else 0

lemma labelCochain_antisymm (n : A) (q r : Fin 3) :
    labelCochain n r q = -labelCochain n q r := by
  fin_cases q <;> fin_cases r <;> simp [labelCochain]

lemma labelCochain_diag (n : A) (q : Fin 3) : labelCochain n q q = 0 := by
  fin_cases q <;> simp [labelCochain]

/-- The `2`-simplex of `KA2 A` carrying the label `n`. -/
def KA2.ofLabel (n : A) : (KA2.{u} A) _⦋2⦌ :=
  KA2.mk (ofCochain (labelCochain n) (labelCochain_antisymm n) (labelCochain_diag n))

@[simp]
lemma KA2.val2_ofLabel (n : A) : KA2.val2.{u} (KA2.ofLabel n) = n := by
  simp [KA2.val2, KA2.ofLabel, KA2.mk, labelCochain]

/-- Degenerate `2`-simplices carry `0`. -/
lemma KA2.val2_σ (i : Fin 2) (y : (KA2.{u} A) _⦋1⦌) : KA2.val2 ((KA2 A).σ i y) = 0 := by
  fin_cases i
  · exact C.left y.down 0 1
  · exact C.right y.down 0 1

/-- The cocycle identity on a `3`-simplex, read through its faces. -/
lemma KA2.val2_δ_cocycle (x : (KA2.{u} A) _⦋3⦌) :
    KA2.val2 ((KA2 A).δ 0 x) - KA2.val2 ((KA2 A).δ 1 x) + KA2.val2 ((KA2 A).δ 2 x) -
      KA2.val2 ((KA2 A).δ 3 x) = 0 :=
  C.cocycle x.down 0 1 2 3

/-! ### Native tracks in `KA2 A` -/

variable (A) in
/-- `KA2 A` as a native Kan complex of the repository (filler function chosen classically). -/
noncomputable def KA2Kan : NKan := (ChosenKan.ofKanComplex (KA2.{0} A)).toNKan

namespace KA2Kan

variable (A) in
/-- The (unique) vertex of `KA2Kan A`. -/
def vertex : (KA2Kan A).Obj := KA2.mk (k := 0) (Cocycle2A.zero 1)

instance subsingleton_obj : Subsingleton (KA2Kan A).Obj :=
  inferInstanceAs (Subsingleton ((KA2.{0} A) _⦋0⦌))

instance subsingleton_simplex1 : Subsingleton ((KA2Kan A).Simplex 1) :=
  inferInstanceAs (Subsingleton ((KA2.{0} A) _⦋1⦌))

open HigherLambdaModel.Lambda.ExtensionalKan
open scoped Topology

/-- The label carried by a native `2`-simplex of `KA2Kan A`. -/
def val (x : (KA2Kan A).Simplex 2) : A := KA2.val2 x

lemma face2_eq (j : ℕ) (hj : j ≤ 3) (x : (KA2Kan A).Simplex 3) :
    (KA2Kan A).face 2 j x = (KA2 A).δ ⟨j, by omega⟩ x :=
  ChosenKan.nface_eq (K := ChosenKan.ofKanComplex (KA2.{0} A)) hj x

lemma val_degen11 (y : (KA2Kan A).Simplex 1) : val ((KA2Kan A).degen 1 1 y) = 0 :=
  (congrArg KA2.val2 (ChosenKan.ndegen_eq (K := ChosenKan.ofKanComplex (KA2.{0} A)) (n := 1)
    (i := 1) (by omega) y)).trans (KA2.val2_σ 1 y)

lemma val_degen10 (y : (KA2Kan A).Simplex 1) : val ((KA2Kan A).degen 1 0 y) = 0 :=
  (congrArg KA2.val2 (ChosenKan.ndegen_eq (K := ChosenKan.ofKanComplex (KA2.{0} A)) (n := 1)
    (i := 0) (by omega) y)).trans (KA2.val2_σ 0 y)

/-- The cocycle identity through native faces. -/
lemma val_cocycle (x : (KA2Kan A).Simplex 3) :
    val ((KA2Kan A).face 2 0 x) - val ((KA2Kan A).face 2 1 x) + val ((KA2Kan A).face 2 2 x) -
      val ((KA2Kan A).face 2 3 x) = 0 := by
  unfold val
  rw [face2_eq 0 (by omega) x, face2_eq 1 (by omega) x, face2_eq 2 (by omega) x,
    face2_eq 3 (by omega) x]
  exact KA2.val2_δ_cocycle x

/-- The native `2`-cell between given paths carrying the label `n`. -/
def mkPath2 {a b : (KA2Kan A).Obj} (p q : (KA2Kan A).PathSpace a b) (n : A) :
    (KA2Kan A).Path2 p q where
  simplex := KA2.ofLabel n
  face0 := Subsingleton.elim (α := (KA2.{0} A) _⦋1⦌) _ _
  face1 := Subsingleton.elim (α := (KA2.{0} A) _⦋1⦌) _ _
  face2 := Subsingleton.elim (α := (KA2.{0} A) _⦋1⦌) _ _

@[simp]
lemma val_mkPath2 {a b : (KA2Kan A).Obj} (p q : (KA2Kan A).PathSpace a b) (n : A) :
    val (mkPath2 p q n).simplex = n :=
  KA2.val2_ofLabel n

lemma path2_ext {a b : (KA2Kan A).Obj} {p q : (KA2Kan A).PathSpace a b}
    {α β : (KA2Kan A).Path2 p q} (h : val α.simplex = val β.simplex) : α = β := by
  cases α; cases β
  congr
  exact KA2.eq_of_val2 h

/-- The reflexive `2`-cell carries `0`. -/
@[simp]
lemma val_reflPath2 {a b : (KA2Kan A).Obj} (p : (KA2Kan A).PathSpace a b) :
    val ((KA2Kan A).reflPath2 p).simplex = 0 :=
  val_degen11 _

/-- A native `Path3` forces equal labels. -/
theorem val_eq_of_path3 {a b : (KA2Kan A).Obj} {p q : (KA2Kan A).PathSpace a b}
    {α β : (KA2Kan A).Path2 p q} (h : (KA2Kan A).Path3 α β) : val α.simplex = val β.simplex := by
  have hc := val_cocycle h.simplex
  rw [h.face0, h.face1, h.face2, h.face3, val_reflPath2, val_reflPath2] at hc
  lin_from hc

/-- Conversely, equal labels give an explicit native `Path3`. -/
def path3OfVal {a b : (KA2Kan A).Obj} {p q : (KA2Kan A).PathSpace a b}
    (α β : (KA2Kan A).Path2 p q) (h : val α.simplex = val β.simplex) :
    (KA2Kan A).Path3 α β := by
  let v := val α.simplex
  let c : Fin 4 → Fin 4 → A := fun q r =>
    if q = 0 ∧ r = 3 then -v else if q = 3 ∧ r = 0 then v else 0
  have hc : ∀ q r, c r q = -c q r := by
    intro q r
    fin_cases q <;> fin_cases r <;> simp [c]
  have hd : ∀ q, c q q = 0 := by
    intro q
    fin_cases q <;> simp [c]
  refine
    { simplex := KA2.mk (k := 3) (ofCochain c hc hd)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · refine (face2_eq 0 (by omega) _).trans (KA2.eq_of_val2 ?_)
    rw [show KA2.val2 ((KA2Kan A).reflPath2 ((KA2Kan A).reflPath b)).simplex = 0 from
      val_degen11 _]
    erw [KA2.val2, KA2_δ_apply]
    simp [KA2.mk, c, Fin.succAbove]
  · refine (face2_eq 1 (by omega) _).trans (KA2.eq_of_val2 ?_)
    rw [show KA2.val2 β.simplex = v from h.symm]
    erw [KA2.val2, KA2_δ_apply]
    simp [KA2.mk, c, Fin.succAbove]
  · refine (face2_eq 2 (by omega) _).trans (KA2.eq_of_val2 ?_)
    erw [KA2.val2, KA2_δ_apply]
    simp [KA2.mk, c, v, val, KA2.val2, Fin.succAbove]
  · refine (face2_eq 3 (by omega) _).trans (KA2.eq_of_val2 ?_)
    rw [show KA2.val2 ((KA2Kan A).reflPath2 p).simplex = 0 from val_degen11 _]
    erw [KA2.val2, KA2_δ_apply]
    simp [KA2.mk, c, Fin.succAbove]

/-- **Exact `Path3` labels**: a native `Path3 α β` exists iff `α` and `β` carry the same label. -/
theorem nonempty_path3_iff {a b : (KA2Kan A).Obj} {p q : (KA2Kan A).PathSpace a b}
    (α β : (KA2Kan A).Path2 p q) :
    Nonempty ((KA2Kan A).Path3 α β) ↔ val α.simplex = val β.simplex :=
  ⟨fun ⟨h⟩ => val_eq_of_path3 h, fun h => ⟨path3OfVal α β h⟩⟩

/-- The cocycle identity, solved for face `2`. -/
lemma val_face22 (x : (KA2Kan A).Simplex 3) :
    val ((KA2Kan A).face 2 2 x) =
      val ((KA2Kan A).face 2 1 x) + val ((KA2Kan A).face 2 3 x) -
        val ((KA2Kan A).face 2 0 x) := by
  have hc := val_cocycle x
  lin_from hc

/-- **Vertical composition adds labels**, whatever the chosen filler is. -/
theorem val_transPath2 {a b : (KA2Kan A).Obj} {p q r : (KA2Kan A).PathSpace a b}
    (α : (KA2Kan A).Path2 p q) (β : (KA2Kan A).Path2 q r) :
    val ((KA2Kan A).transPath2 α β).simplex = val α.simplex + val β.simplex := by
  unfold KanComplex.transPath2
  dsimp only
  rw [val_face22, (KA2Kan A).fill_spec _ (i := 0) (by omega) (by omega),
    (KA2Kan A).fill_spec _ (i := 1) (by omega) (by omega),
    (KA2Kan A).fill_spec _ (i := 3) (by omega) (by omega)]
  simp only [one_ne_zero, ↓reduceDIte, val_reflPath2, show (3 : ℕ) ≠ 0 by omega,
    show (3 : ℕ) ≠ 1 by omega]
  abel

/-- The label of a native comparison class (well defined by `val_eq_of_path3`). -/
noncomputable def trackVal {a b : (KA2Kan A).Obj} {p q : (KA2Kan A).PathSpace a b} :
    VerticalClasses.Hom (KA2Kan A) p q → A :=
  Quotient.lift (s := VerticalClasses.relationSetoid (KA2Kan A) p q) (fun α => val α.simplex)
    (fun _ _ h => val_eq_of_path3 h.some)

@[simp]
lemma trackVal_ofPath2 {a b : (KA2Kan A).Obj} {p q : (KA2Kan A).PathSpace a b}
    (α : (KA2Kan A).Path2 p q) :
    trackVal (VerticalClasses.ofPath2 (KA2Kan A) α) = val α.simplex := rfl

/-- **Comparison classes of `KA2Kan A` are `A`**, between any two parallel paths. -/
noncomputable def trackValEquiv {a b : (KA2Kan A).Obj} (p q : (KA2Kan A).PathSpace a b) :
    VerticalClasses.Hom (KA2Kan A) p q ≃ A where
  toFun := trackVal
  invFun n := VerticalClasses.ofPath2 (KA2Kan A) (mkPath2 p q n)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h α =>
      apply (VerticalClasses.equal_iff_path3 (KA2Kan A) _ _).2
      exact (nonempty_path3_iff _ _).2 ((val_mkPath2 p q _).trans (trackVal_ofPath2 α))
  right_inv n := (trackVal_ofPath2 _).trans (val_mkPath2 p q n)

/-- Vertical composition of comparison classes adds labels. -/
theorem trackVal_compose {a b : (KA2Kan A).Obj} {p q r : (KA2Kan A).PathSpace a b}
    (x : VerticalClasses.Hom (KA2Kan A) p q) (y : VerticalClasses.Hom (KA2Kan A) q r) :
    trackVal (VerticalClasses.compose (KA2Kan A) x y) = trackVal x + trackVal y := by
  induction x using Quotient.inductionOn with
  | h α =>
    induction y using Quotient.inductionOn with
    | h β => exact val_transPath2 α β

/-- A nonzero label gives an unequal pair of parallel `2`-tracks. -/
theorem isEmpty_path3_reflPath2 {a b : (KA2Kan A).Obj} (p : (KA2Kan A).PathSpace a b) {n : A}
    (hn : n ≠ 0) : IsEmpty ((KA2Kan A).Path3 ((KA2Kan A).reflPath2 p) (mkPath2 p p n)) :=
  ⟨fun h => hn (by simpa using (val_eq_of_path3 h).symm)⟩

/-- `π₂` of the carrier of `KA2Kan A` is in bijection with `A`, through the torsor action on
the comparison classes of the reflexive path. -/
noncomputable def pi2Equiv (a : (KA2Kan A).Obj) :
    π_ 2 _ ((KA2Kan A).toSimplicialSet.realizedVertex a) ≃ A :=
  Equiv.ofBijective
    (fun g => trackVal (g • VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a)))
    (by
      constructor
      · intro g h hgh
        have hgh' : g • VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a) =
            h • VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a) :=
          (trackValEquiv _ _).injective hgh
        obtain ⟨_, _, hu⟩ := (KA2Kan A).existsUnique_trackPi2Smul
          (VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a))
          (h • VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a))
        exact (hu g hgh').trans (hu h rfl).symm
      · intro n
        obtain ⟨g, hg, _⟩ := (KA2Kan A).existsUnique_trackPi2Smul
          (VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a))
          ((trackValEquiv _ _).symm n)
        exact ⟨g, by
          change trackValEquiv _ _ _ = n
          rw [hg, Equiv.apply_symm_apply]⟩)

/-- The `π₂`-action shifts the label by the label of the acting element. -/
theorem trackVal_smul {a : (KA2Kan A).Obj}
    (g : π_ 2 _ ((KA2Kan A).toSimplicialSet.realizedVertex a))
    (x : VerticalClasses.Hom (KA2Kan A) ((KA2Kan A).reflPath a) ((KA2Kan A).reflPath a)) :
    trackVal (g • x) = trackVal x + pi2Equiv a g := by
  conv_lhs => rw [← VerticalClasses.comp_identity (KA2Kan A) x]
  change trackVal ((Pi2Torsor.pi2MulEquiv _ g) • VerticalClasses.compose (KA2Kan A) x _) = _
  rw [(KA2Kan A).trackSmul_compose, trackVal_compose]
  rfl

/-- **`π₂` of the carrier of `KA2Kan A` is `A`, as a group** (written multiplicatively). -/
noncomputable def pi2MulEquiv (a : (KA2Kan A).Obj) :
    π_ 2 _ ((KA2Kan A).toSimplicialSet.realizedVertex a) ≃* Multiplicative A where
  toEquiv := (pi2Equiv a).trans Multiplicative.ofAdd
  map_mul' g h := by
    change Multiplicative.ofAdd (pi2Equiv a (g * h)) =
      Multiplicative.ofAdd (pi2Equiv a g) * Multiplicative.ofAdd (pi2Equiv a h)
    rw [← ofAdd_add]
    congr 1
    change trackVal ((g * h) • VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a)) = _
    rw [mul_smul, trackVal_smul]
    have : pi2Equiv a h =
        trackVal (h • VerticalClasses.identity (KA2Kan A) ((KA2Kan A).reflPath a)) := rfl
    rw [← this, add_comm]

@[simp]
lemma pi2MulEquiv_apply (a : (KA2Kan A).Obj) (g : π_ 2 _ ((KA2Kan A).toSimplicialSet.realizedVertex a)) :
    pi2MulEquiv a g = Multiplicative.ofAdd (pi2Equiv a g) := rfl

/-- The `π₂`-difference of two endo-classes of the reflexive path is the difference of labels. -/
theorem pi2Equiv_trackDiffPi2 {a : (KA2Kan A).Obj}
    (y x : VerticalClasses.Hom (KA2Kan A) ((KA2Kan A).reflPath a) ((KA2Kan A).reflPath a)) :
    pi2Equiv a ((KA2Kan A).trackDiffPi2 y x) = trackVal y - trackVal x := by
  have h := congrArg trackVal ((KA2Kan A).trackDiffPi2_smul y x)
  rw [trackVal_smul] at h
  rw [← h]
  abel

/-- If `A` is nontrivial, so is `π₂` of the carrier. -/
theorem nontrivial_pi2 [Nontrivial A] (a : (KA2Kan A).Obj) :
    Nontrivial (π_ 2 _ ((KA2Kan A).toSimplicialSet.realizedVertex a)) :=
  (pi2Equiv a).nontrivial

end KA2Kan

/-! ### Verified specialization to `ℤ` -/

/-- At `A = ℤ` the simplicial set is definitionally `KZ2`. -/
theorem KA2.int_eq : KA2.{u} ℤ = KZ2.{u} := rfl

namespace KA2Kan

/-- At `A = ℤ` the native Kan complex is definitionally `KZ2Kan`. -/
theorem int_eq : KA2Kan ℤ = KZ2Kan := rfl

theorem val_int (x : KZ2Kan.Simplex 2) : val (A := ℤ) x = KZ2Kan.val x := rfl

/-- The generic classification of comparison classes specializes to the `KZ2Kan` one. -/
theorem trackValEquiv_int {a b : KZ2Kan.Obj} (p q : KZ2Kan.PathSpace a b) :
    trackValEquiv (A := ℤ) p q = KZ2Kan.trackValEquiv p q := rfl

/-- The generic `π₂` group isomorphism specializes to `KZ2Kan.pi2MulEquivInt`. -/
theorem pi2MulEquiv_int (a : KZ2Kan.Obj) : pi2MulEquiv (A := ℤ) a = KZ2Kan.pi2MulEquivInt a :=
  MulEquiv.ext fun _ => rfl

end KA2Kan

end NaturalCoherence
