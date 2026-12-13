import NaturalCoherence.Circle
import NaturalCoherence.Recipes
import AutomaticCoherence.NativeGeometricPi2Torsor

/-!
# An explicit `K(ℤ, 2)`

* `Cocycle2.C k`: normalized integer `2`-cocycles on `Fin k` (functions `a p q r`, vanishing when
  `p = q`, `q = r` or `p = r`, with `a q r s - a p r s + a p q s - a p q r = 0` for all `p q r s`).
* `KZ2`: the simplicial set whose `m`-simplices are the elements of `Cocycle2.C (m + 1)`,
  functorial by precomposition. Its vertices and edges are unique.
* `kanComplex_KZ2`: it is a Kan complex. Fillers are built by the cone construction at the
  missing vertex (`Cocycle2.glue`).
* `KZ2Kan`: `KZ2` as a native Kan complex of the repository (`ChosenKan.toNKan`, with a filler
  function chosen classically, so no property of the chosen fillers is used below).

Native tracks and the torsor theorem, made concrete:

* `KZ2Kan.val_eq_of_path3`, `KZ2Kan.nonempty_path3_iff`: a native `Path3 α β` exists iff the
  integers carried by the `2`-simplices `α` and `β` agree (read off the cocycle identity on the
  `3`-simplex; the converse is an explicit `3`-simplex).
* `KZ2Kan.trackValEquiv`: native comparison classes between any two parallel paths are in
  bijection with `ℤ`.
* `KZ2Kan.isEmpty_path3_reflPath2_one`: an explicit unequal pair of parallel `2`-tracks
  (the reflexive cell and the cell carrying `1`), and `KZ2Kan.trackDiffPi2_ne_one`: its
  difference in Mathlib's `π_ 2` of the carrier is nontrivial.
* `KZ2Kan.val_transPath2`: vertical composition adds the integers.
* `KZ2Kan.pi2MulEquivInt`: **Mathlib's `π_ 2` of the geometric realization of `KZ2Kan` is
  isomorphic to `ℤ` as a group**, computed through the free and transitive action of
  `NativeGeometricPi2Torsor` (the action commutes with vertical composition, so it is
  translation by the integer of the acting element, `KZ2Kan.trackVal_smul`).
* `KZ2Kan.pi2EquivInt_trackDiffPi2`: the `π₂`-difference of two classes is the difference of
  their integers.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

namespace Cocycle2

open Cocycle

/-- Normalized integer `2`-cocycles on `Fin k`. -/
def C (k : ℕ) : Type :=
  {a : Fin k → Fin k → Fin k → ℤ //
    (∀ p q r s, a q r s - a p r s + a p q s - a p q r = 0) ∧
      (∀ p q, a p p q = 0) ∧ (∀ p q, a p q q = 0) ∧ (∀ p q, a p q p = 0)}

variable {k : ℕ}

lemma C.cocycle (a : C k) (p q r s : Fin k) :
    a.1 q r s - a.1 p r s + a.1 p q s - a.1 p q r = 0 := a.2.1 p q r s

lemma C.left (a : C k) (p q : Fin k) : a.1 p p q = 0 := a.2.2.1 p q

lemma C.right (a : C k) (p q : Fin k) : a.1 p q q = 0 := a.2.2.2.1 p q

lemma C.outer (a : C k) (p q : Fin k) : a.1 p q p = 0 := a.2.2.2.2 p q

/-- Swapping the first two arguments changes the sign. -/
lemma C.swap01 (a : C k) (p q r : Fin k) : a.1 q p r = -a.1 p q r := by
  have h := a.cocycle p q p r
  rw [a.left, a.outer] at h
  omega

/-- Swapping the last two arguments changes the sign. -/
lemma C.swap12 (a : C k) (p q r : Fin k) : a.1 p r q = -a.1 p q r := by
  have h := a.cocycle p q r q
  rw [a.outer, a.right] at h
  omega

/-- The cone formula: `a` is the coboundary of its restriction to the star of `o`. -/
lemma C.cone (a : C k) (o p q r : Fin k) :
    a.1 p q r = a.1 o q r - a.1 o p r + a.1 o p q := by
  have := a.cocycle o p q r
  omega

/-- The coboundary of an antisymmetric `1`-cochain is a normalized `2`-cocycle. -/
def ofCochain (b : Fin k → Fin k → ℤ) (hb : ∀ p q, b q p = -b p q) : C k :=
  ⟨fun p q r => b q r - b p r + b p q,
    ⟨fun _ _ _ _ => by dsimp only; omega,
      fun p q => by dsimp only; have := hb p p; omega,
      fun p q => by dsimp only; have := hb q q; omega,
      fun p q => by dsimp only; have := hb p q; have := hb p p; omega⟩⟩

@[simp]
lemma ofCochain_apply (b : Fin k → Fin k → ℤ) (hb : ∀ p q, b q p = -b p q) (p q r : Fin k) :
    (ofCochain b hb).1 p q r = b q r - b p r + b p q := rfl

/-- On `Fin 3`, a normalized `2`-cocycle is determined by its value on `(0, 1, 2)`. -/
lemma C.eq_of_val (a b : C 3) (h : a.1 0 1 2 = b.1 0 1 2) : a = b := by
  have star : ∀ c : C 3, ∀ q r : Fin 3, c.1 0 q r =
      if q = 1 ∧ r = 2 then c.1 0 1 2 else if q = 2 ∧ r = 1 then -c.1 0 1 2 else 0 := by
    intro c q r
    have h21 : c.1 0 2 1 = -c.1 0 1 2 := c.swap12 0 1 2
    fin_cases q <;> fin_cases r <;> simp [c.left, c.right, c.outer, h21]
  apply Subtype.ext
  funext p q r
  rw [a.cone 0 p q r, b.cone 0 p q r, star a q r, star a p r, star a p q, star b q r, star b p r,
    star b p q, h]

lemma C.subsingleton_two : Subsingleton (C 2) := by
  constructor
  intro a b
  apply Subtype.ext
  funext p q r
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [C.left, C.right, C.outer]

section Glue

variable {m : ℕ} {i : Fin (m + 4)} (a : ∀ j : Fin (m + 4), j ≠ i → C (m + 3))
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

lemma exists_other (i q r : Fin (m + 4)) : ∃ l : Fin (m + 4), l ≠ i ∧ l ≠ q ∧ l ≠ r := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2 h3
  omega

/-- A face missing `i`, `q` and `r`. -/
noncomputable def other (i q r : Fin (m + 4)) : Fin (m + 4) := (exists_other i q r).choose

lemma other_ne_i (i q r : Fin (m + 4)) : other i q r ≠ i := (exists_other i q r).choose_spec.1

lemma other_ne_q (i q r : Fin (m + 4)) : other i q r ≠ q :=
  (exists_other i q r).choose_spec.2.1

lemma other_ne_r (i q r : Fin (m + 4)) : other i q r ≠ r :=
  (exists_other i q r).choose_spec.2.2

/-- The cone `1`-cochain at the missing vertex `i`. -/
noncomputable def coneCochain (q r : Fin (m + 4)) : ℤ :=
  (a (other i q r) (other_ne_i i q r)).1 (pos _ i (other_ne_i i q r).symm)
    (pos _ q (other_ne_q i q r).symm) (pos _ r (other_ne_r i q r).symm)

include hcomp in
lemma coneCochain_antisymm (q r : Fin (m + 4)) : coneCochain a r q = -coneCochain a q r := by
  unfold coneCochain
  rw [indep a hcomp (other i r q) (other i q r) (other_ne_i _ _ _) (other_ne_i _ _ _) i r q
    (other_ne_i _ _ _).symm (other_ne_i _ _ _).symm (other_ne_q _ _ _).symm
    (other_ne_r _ _ _).symm (other_ne_r _ _ _).symm (other_ne_q _ _ _).symm, C.swap12]

include hcomp in
lemma coneCochain_succAbove (j : Fin (m + 4)) (hj : j ≠ i) (q r : Fin (m + 3)) :
    coneCochain a (j.succAbove q) (j.succAbove r) = (a j hj).1 (pos j i hj.symm) q r := by
  unfold coneCochain
  rw [indep a hcomp _ j _ hj i (j.succAbove q) (j.succAbove r) (other_ne_i _ _ _).symm hj.symm
    (other_ne_q _ _ _).symm (Fin.succAbove_ne j q) (other_ne_r _ _ _).symm
    (Fin.succAbove_ne j r), pos_succAbove, pos_succAbove]

include hcomp in
/-- **Gluing normalized `2`-cocycles along a horn** (of dimension at least three). -/
theorem glue : ∃ A : C (m + 4), ∀ (j : Fin (m + 4)) (hj : j ≠ i) (p q r : Fin (m + 3)),
    A.1 (j.succAbove p) (j.succAbove q) (j.succAbove r) = (a j hj).1 p q r := by
  refine ⟨ofCochain (coneCochain a) (coneCochain_antisymm a hcomp), fun j hj p q r => ?_⟩
  rw [ofCochain_apply, coneCochain_succAbove a hcomp j hj, coneCochain_succAbove a hcomp j hj,
    coneCochain_succAbove a hcomp j hj, ← C.cone]

end Glue

end Cocycle2

open Cocycle2

/-! ### The Kan complex `KZ2` -/

/-- The simplicial set of normalized integer `2`-cocycles: a model of `K(ℤ, 2)`. -/
def KZ2 : SSet.{u} where
  obj m := ULift.{u} (Cocycle2.C (m.unop.len + 1))
  map θ := ↾fun a => ⟨⟨fun p q r => a.down.1 (θ.unop.toOrderHom p) (θ.unop.toOrderHom q)
      (θ.unop.toOrderHom r),
    ⟨fun _ _ _ _ => a.down.2.1 _ _ _ _, fun _ _ => a.down.2.2.1 _ _,
      fun _ _ => a.down.2.2.2.1 _ _, fun _ _ => a.down.2.2.2.2 _ _⟩⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A `k`-simplex of `KZ2` from a cocycle on `Fin (k + 1)`. -/
def KZ2.mk {k : ℕ} (a : Cocycle2.C (k + 1)) : KZ2.{u} _⦋k⦌ := ⟨a⟩

/-- The cocycle of a `k`-simplex of `KZ2`. -/
def KZ2.val {k : ℕ} (x : KZ2.{u} _⦋k⦌) : Cocycle2.C (k + 1) := x.down

lemma KZ2.ext' {k : ℕ} {x y : KZ2.{u} _⦋k⦌}
    (h : ∀ p q r, (KZ2.val x).1 p q r = (KZ2.val y).1 p q r) : x = y := by
  apply ULift.ext
  apply Subtype.ext
  funext p q r
  exact h p q r

lemma KZ2_δ_apply {k : ℕ} (j : Fin (k + 2)) (a : KZ2.{u} _⦋k + 1⦌) (p q r : Fin (k + 1)) :
    (KZ2.δ j a).down.1 p q r = a.down.1 (j.succAbove p) (j.succAbove q) (j.succAbove r) := rfl

instance KZ2.subsingleton_one : Subsingleton (KZ2.{u} _⦋1⦌) :=
  ⟨fun a b => congrArg ULift.up ((C.subsingleton_two).elim a.down b.down)⟩

instance KZ2.subsingleton_zero : Subsingleton (KZ2.{u} _⦋0⦌) := by
  constructor
  intro a b
  apply KZ2.ext'
  intro p q r
  fin_cases p; fin_cases q
  exact (C.left _ _ _).trans (C.left _ _ _).symm

/-- `KZ2` is a Kan complex. -/
instance kanComplex_KZ2 : KanComplex KZ2.{u} := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    refine ⟨yonedaEquiv.symm (KZ2.mk (k := 1) (ofCochain (fun _ _ => 0) (fun _ _ => by simp))),
      fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact Subsingleton.elim _ _
  | succ n =>
  cases n with
  | zero =>
    refine ⟨yonedaEquiv.symm (KZ2.mk (k := 2) (ofCochain (fun _ _ => 0) (fun _ _ => by simp))),
      fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact Subsingleton.elim (α := KZ2.{u} _⦋1⦌) _ _
  | succ m =>
    let a : ∀ j : Fin (m + 4), j ≠ i → Cocycle2.C (m + 3) := fun j hj =>
      KZ2.val (yonedaEquiv (f j hj))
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
      exact congrArg (fun x : KZ2.{u} _⦋m + 1⦌ => (KZ2.val x).1 p q r)
        (yonedaEquiv.symm.injective h)
    obtain ⟨A, hA⟩ := glue a hcomp
    refine ⟨yonedaEquiv.symm (KZ2.mk (k := m + 3) A), fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact KZ2.ext' fun p q r => hA j hj p q r

/-! ### Two-simplices of `KZ2` carry an integer -/

/-- The integer carried by a `2`-simplex of `KZ2`. -/
def KZ2.val2 (x : KZ2.{u} _⦋2⦌) : ℤ := x.down.1 0 1 2

lemma KZ2.eq_of_val2 {x y : KZ2.{u} _⦋2⦌} (h : KZ2.val2 x = KZ2.val2 y) : x = y :=
  by cases x; cases y; exact congrArg ULift.up (C.eq_of_val _ _ h)

/-- The `1`-cochain on `Fin 3` with `b 1 2 = n`, `b 2 1 = -n` and zero elsewhere. -/
def intCochain (n : ℤ) (q r : Fin 3) : ℤ :=
  if q = 1 ∧ r = 2 then n else if q = 2 ∧ r = 1 then -n else 0

lemma intCochain_antisymm (n : ℤ) (q r : Fin 3) : intCochain n r q = -intCochain n q r := by
  fin_cases q <;> fin_cases r <;> simp [intCochain]

/-- The `2`-simplex of `KZ2` carrying the integer `n`. -/
def KZ2.ofInt (n : ℤ) : KZ2.{u} _⦋2⦌ :=
  KZ2.mk (ofCochain (intCochain n) (intCochain_antisymm n))

@[simp]
lemma KZ2.val2_ofInt (n : ℤ) : KZ2.val2.{u} (KZ2.ofInt n) = n := by
  simp [KZ2.val2, KZ2.ofInt, KZ2.mk, intCochain]

/-- Degenerate `2`-simplices carry `0`. -/
lemma KZ2.val2_σ (i : Fin 2) (y : KZ2.{u} _⦋1⦌) : KZ2.val2 (KZ2.σ i y) = 0 := by
  fin_cases i
  · exact C.left y.down 0 1
  · exact C.right y.down 0 1

/-- The cocycle identity on a `3`-simplex, read through its faces. -/
lemma KZ2.val2_δ_cocycle (x : KZ2.{u} _⦋3⦌) :
    KZ2.val2 (KZ2.δ 0 x) - KZ2.val2 (KZ2.δ 1 x) + KZ2.val2 (KZ2.δ 2 x) -
      KZ2.val2 (KZ2.δ 3 x) = 0 :=
  C.cocycle x.down 0 1 2 3

/-! ### Native tracks in `KZ2`: an explicit unequal pair -/

/-- `KZ2` as a native Kan complex of the repository (filler function chosen classically). -/
noncomputable def KZ2Kan : NKan := (ChosenKan.ofKanComplex KZ2.{0}).toNKan

namespace KZ2Kan

/-- The (unique) vertex of `KZ2Kan`. -/
def vertex : KZ2Kan.Obj := KZ2.mk (k := 0) (ofCochain (fun _ _ => 0) (fun _ _ => by simp))

instance subsingleton_obj : Subsingleton KZ2Kan.Obj := inferInstanceAs (Subsingleton (KZ2.{0} _⦋0⦌))

open HigherLambdaModel.Lambda.ExtensionalKan
open scoped Topology

/-- The integer carried by a native `2`-simplex of `KZ2Kan`. -/
noncomputable def val (x : KZ2Kan.Simplex 2) : ℤ := KZ2.val2 x

lemma face2_eq (j : ℕ) (hj : j ≤ 3) (x : KZ2Kan.Simplex 3) :
    KZ2Kan.face 2 j x = KZ2.δ ⟨j, by omega⟩ x :=
  ChosenKan.nface_eq (K := ChosenKan.ofKanComplex KZ2.{0}) hj x

lemma val_degen11 (y : KZ2Kan.Simplex 1) : val (KZ2Kan.degen 1 1 y) = 0 :=
  (congrArg KZ2.val2 (ChosenKan.ndegen_eq (K := ChosenKan.ofKanComplex KZ2.{0}) (n := 1) (i := 1)
    (by omega) y)).trans (KZ2.val2_σ 1 y)

/-- All native `Path2`s in `KZ2Kan` between given paths are classified by their integer. -/
def mkPath2 {a b : KZ2Kan.Obj} (p q : KZ2Kan.PathSpace a b) (n : ℤ) : KZ2Kan.Path2 p q where
  simplex := KZ2.ofInt n
  face0 := Subsingleton.elim (α := KZ2.{0} _⦋1⦌) _ _
  face1 := Subsingleton.elim (α := KZ2.{0} _⦋1⦌) _ _
  face2 := Subsingleton.elim (α := KZ2.{0} _⦋1⦌) _ _

@[simp]
lemma val_mkPath2 {a b : KZ2Kan.Obj} (p q : KZ2Kan.PathSpace a b) (n : ℤ) :
    val (mkPath2 p q n).simplex = n :=
  KZ2.val2_ofInt n

lemma path2_ext {a b : KZ2Kan.Obj} {p q : KZ2Kan.PathSpace a b} {α β : KZ2Kan.Path2 p q}
    (h : val α.simplex = val β.simplex) : α = β := by
  cases α; cases β
  congr
  exact KZ2.eq_of_val2 h

/-- A native `Path3` in `KZ2Kan` forces equal integers. -/
theorem val_eq_of_path3 {a b : KZ2Kan.Obj} {p q : KZ2Kan.PathSpace a b}
    {α β : KZ2Kan.Path2 p q} (h : KZ2Kan.Path3 α β) : val α.simplex = val β.simplex := by
  have hc := KZ2.val2_δ_cocycle h.simplex
  have h0 := h.face0
  have h1 := h.face1
  have h2 := h.face2
  have h3 := h.face3
  rw [face2_eq 0 (by omega)] at h0
  rw [face2_eq 1 (by omega)] at h1
  rw [face2_eq 2 (by omega)] at h2
  rw [face2_eq 3 (by omega)] at h3
  change KZ2.δ 0 h.simplex = _ at h0
  change KZ2.δ 1 h.simplex = _ at h1
  change KZ2.δ 2 h.simplex = _ at h2
  change KZ2.δ 3 h.simplex = _ at h3
  rw [h0, h1, h2, h3] at hc
  have e0 : KZ2.val2 (KZ2Kan.reflPath2 (KZ2Kan.reflPath b)).simplex = 0 :=
    val_degen11 _
  have e3 : KZ2.val2 (KZ2Kan.reflPath2 p).simplex = 0 := val_degen11 _
  change val α.simplex = val β.simplex
  unfold val
  omega

/-- Conversely, equal integers give a native `Path3`. -/
noncomputable def path3OfVal {a b : KZ2Kan.Obj} {p q : KZ2Kan.PathSpace a b}
    (α β : KZ2Kan.Path2 p q) (h : val α.simplex = val β.simplex) : KZ2Kan.Path3 α β := by
  let v := val α.simplex
  let c : Fin 4 → Fin 4 → ℤ := fun q r => if q = 0 ∧ r = 3 then -v else if q = 3 ∧ r = 0 then v else 0
  have hc : ∀ q r, c r q = -c q r := by
    intro q r
    fin_cases q <;> fin_cases r <;> simp [c]
  refine
    { simplex := KZ2.mk (k := 3) (ofCochain c hc)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · refine (face2_eq 0 (by omega) _).trans (KZ2.eq_of_val2 ?_)
    rw [show KZ2.val2 (KZ2Kan.reflPath2 (KZ2Kan.reflPath b)).simplex = 0 from val_degen11 _]
    erw [KZ2.val2, KZ2_δ_apply]
    simp [KZ2.mk, c, Fin.succAbove]
  · refine (face2_eq 1 (by omega) _).trans (KZ2.eq_of_val2 ?_)
    rw [show KZ2.val2 β.simplex = v from h.symm]
    erw [KZ2.val2, KZ2_δ_apply]
    simp [KZ2.mk, c, Fin.succAbove]
  · refine (face2_eq 2 (by omega) _).trans (KZ2.eq_of_val2 ?_)
    erw [KZ2.val2, KZ2_δ_apply]
    simp [KZ2.mk, c, v, val, KZ2.val2, Fin.succAbove]
  · refine (face2_eq 3 (by omega) _).trans (KZ2.eq_of_val2 ?_)
    rw [show KZ2.val2 (KZ2Kan.reflPath2 p).simplex = 0 from val_degen11 _]
    erw [KZ2.val2, KZ2_δ_apply]
    simp [KZ2.mk, c, Fin.succAbove]

theorem nonempty_path3_iff {a b : KZ2Kan.Obj} {p q : KZ2Kan.PathSpace a b}
    (α β : KZ2Kan.Path2 p q) : Nonempty (KZ2Kan.Path3 α β) ↔ val α.simplex = val β.simplex :=
  ⟨fun ⟨h⟩ => val_eq_of_path3 h, fun h => ⟨path3OfVal α β h⟩⟩

/-- The reflexive `2`-cell carries `0`. -/
@[simp]
lemma val_reflPath2 {a b : KZ2Kan.Obj} (p : KZ2Kan.PathSpace a b) :
    val (KZ2Kan.reflPath2 p).simplex = 0 :=
  val_degen11 _

/-- The cocycle identity through native faces. -/
lemma val_face22 (x : KZ2Kan.Simplex 3) :
    val (KZ2Kan.face 2 2 x) =
      val (KZ2Kan.face 2 1 x) + val (KZ2Kan.face 2 3 x) - val (KZ2Kan.face 2 0 x) := by
  have hc := KZ2.val2_δ_cocycle x
  unfold val
  rw [face2_eq 0 (by omega) x, face2_eq 1 (by omega) x, face2_eq 2 (by omega) x,
    face2_eq 3 (by omega) x]
  change KZ2.val2 (KZ2.δ 2 x) = KZ2.val2 (KZ2.δ 1 x) + KZ2.val2 (KZ2.δ 3 x) -
    KZ2.val2 (KZ2.δ 0 x)
  omega

/-- Vertical composition of native `2`-cells adds the integers. -/
theorem val_transPath2 {a b : KZ2Kan.Obj} {p q r : KZ2Kan.PathSpace a b}
    (α : KZ2Kan.Path2 p q) (β : KZ2Kan.Path2 q r) :
    val (KZ2Kan.transPath2 α β).simplex = val α.simplex + val β.simplex := by
  unfold KanComplex.transPath2
  dsimp only
  rw [val_face22, KZ2Kan.fill_spec _ (i := 0) (by omega) (by omega),
    KZ2Kan.fill_spec _ (i := 1) (by omega) (by omega),
    KZ2Kan.fill_spec _ (i := 3) (by omega) (by omega)]
  simp only [one_ne_zero, ↓reduceDIte, val_reflPath2, show (3 : ℕ) ≠ 0 by omega,
    show (3 : ℕ) ≠ 1 by omega]
  omega

/-- The integer of a native comparison class (well defined by `val_eq_of_path3`). -/
noncomputable def trackVal {a b : KZ2Kan.Obj} {p q : KZ2Kan.PathSpace a b} :
    VerticalClasses.Hom KZ2Kan p q → ℤ :=
  Quotient.lift (s := VerticalClasses.relationSetoid KZ2Kan p q) (fun α => val α.simplex)
    (fun _ _ h => val_eq_of_path3 h.some)

@[simp]
lemma trackVal_ofPath2 {a b : KZ2Kan.Obj} {p q : KZ2Kan.PathSpace a b} (α : KZ2Kan.Path2 p q) :
    trackVal (VerticalClasses.ofPath2 KZ2Kan α) = val α.simplex := rfl

/-- **Classification of native comparison classes in `KZ2Kan`**: they are the integers. -/
noncomputable def trackValEquiv {a b : KZ2Kan.Obj} (p q : KZ2Kan.PathSpace a b) :
    VerticalClasses.Hom KZ2Kan p q ≃ ℤ where
  toFun := trackVal
  invFun n := VerticalClasses.ofPath2 KZ2Kan (mkPath2 p q n)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h α =>
      apply (VerticalClasses.equal_iff_path3 KZ2Kan _ _).2
      exact (nonempty_path3_iff _ _).2 ((val_mkPath2 p q _).trans (trackVal_ofPath2 α))
  right_inv n := (trackVal_ofPath2 _).trans (val_mkPath2 p q n)

/-- **An explicit unequal pair of parallel `2`-tracks**: the reflexive `2`-cell on `p` and the
`2`-cell carrying `1` have the same boundary but no native `Path3` between them. -/
theorem isEmpty_path3_reflPath2_one {a b : KZ2Kan.Obj} (p : KZ2Kan.PathSpace a b) :
    IsEmpty (KZ2Kan.Path3 (KZ2Kan.reflPath2 p) (mkPath2 p p 1)) :=
  ⟨fun h => by simpa using val_eq_of_path3 h⟩

theorem ofPath2_reflPath2_ne_one {a b : KZ2Kan.Obj} (p : KZ2Kan.PathSpace a b) :
    VerticalClasses.ofPath2 KZ2Kan (KZ2Kan.reflPath2 p) ≠
      VerticalClasses.ofPath2 KZ2Kan (mkPath2 p p 1) := by
  intro h
  simpa using congrArg trackVal h

/-- The `π₂`-difference of the unequal pair is nontrivial in Mathlib's `π₂` of the carrier. -/
theorem trackDiffPi2_ne_one {a b : KZ2Kan.Obj} (p : KZ2Kan.PathSpace a b) :
    KZ2Kan.trackDiffPi2 (VerticalClasses.ofPath2 KZ2Kan (mkPath2 p p 1))
      (VerticalClasses.ofPath2 KZ2Kan (KZ2Kan.reflPath2 p)) ≠ 1 := by
  rw [Ne, KZ2Kan.trackDiffPi2_eq_one_iff_path3]
  exact fun ⟨h⟩ => (isEmpty_path3_reflPath2_one p).false h

/-- **`π₂` of the carrier of `KZ2Kan` is in bijection with `ℤ`**, through the torsor action on
the comparison classes of the reflexive path. -/
noncomputable def pi2EquivInt (a : KZ2Kan.Obj) :
    π_ 2 _ (KZ2Kan.toSimplicialSet.realizedVertex a) ≃ ℤ :=
  Equiv.ofBijective
    (fun g => trackVal (g • VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a)))
    (by
      constructor
      · intro g h hgh
        have hgh' : g • VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a) =
            h • VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a) :=
          (trackValEquiv _ _).injective hgh
        obtain ⟨_, _, hu⟩ := KZ2Kan.existsUnique_trackPi2Smul
          (VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a))
          (h • VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a))
        exact (hu g hgh').trans (hu h rfl).symm
      · intro n
        obtain ⟨g, hg, _⟩ := KZ2Kan.existsUnique_trackPi2Smul
          (VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a))
          ((trackValEquiv _ _).symm n)
        exact ⟨g, by
          change trackValEquiv _ _ _ = n
          rw [hg, Equiv.apply_symm_apply]⟩)

lemma pi2EquivInt_one (a : KZ2Kan.Obj) : pi2EquivInt a 1 = 0 := by
  change trackVal ((1 : π_ 2 _ (KZ2Kan.toSimplicialSet.realizedVertex a)) •
    VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a)) = 0
  rw [one_smul]
  exact val_reflPath2 _

/-- Vertical composition of comparison classes adds the integers. -/
theorem trackVal_compose {a b : KZ2Kan.Obj} {p q r : KZ2Kan.PathSpace a b}
    (x : VerticalClasses.Hom KZ2Kan p q) (y : VerticalClasses.Hom KZ2Kan q r) :
    trackVal (VerticalClasses.compose KZ2Kan x y) = trackVal x + trackVal y := by
  induction x using Quotient.inductionOn with
  | h α =>
    induction y using Quotient.inductionOn with
    | h β => exact val_transPath2 α β

/-- The `π₂`-action shifts the integer by the integer of the acting element. -/
theorem trackVal_smul {a : KZ2Kan.Obj}
    (g : π_ 2 _ (KZ2Kan.toSimplicialSet.realizedVertex a))
    (x : VerticalClasses.Hom KZ2Kan (KZ2Kan.reflPath a) (KZ2Kan.reflPath a)) :
    trackVal (g • x) = trackVal x + pi2EquivInt a g := by
  conv_lhs => rw [← VerticalClasses.comp_identity KZ2Kan x]
  change trackVal ((Pi2Torsor.pi2MulEquiv _ g) • VerticalClasses.compose KZ2Kan x _) = _
  rw [KZ2Kan.trackSmul_compose, trackVal_compose]
  rfl

/-- **`π₂` of the carrier of `KZ2Kan` is `ℤ`, as a group.** -/
noncomputable def pi2MulEquivInt (a : KZ2Kan.Obj) :
    π_ 2 _ (KZ2Kan.toSimplicialSet.realizedVertex a) ≃* Multiplicative ℤ where
  toEquiv := (pi2EquivInt a).trans Multiplicative.ofAdd
  map_mul' g h := by
    change Multiplicative.ofAdd (pi2EquivInt a (g * h)) =
      Multiplicative.ofAdd (pi2EquivInt a g) * Multiplicative.ofAdd (pi2EquivInt a h)
    rw [← ofAdd_add]
    congr 1
    change trackVal ((g * h) • VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a)) = _
    rw [mul_smul, trackVal_smul]
    have : pi2EquivInt a h = trackVal (h • VerticalClasses.identity KZ2Kan (KZ2Kan.reflPath a)) :=
      rfl
    omega

/-- The `π₂`-difference of two endo-classes of the reflexive path, read as an integer. -/
theorem pi2EquivInt_trackDiffPi2 {a : KZ2Kan.Obj}
    (y x : VerticalClasses.Hom KZ2Kan (KZ2Kan.reflPath a) (KZ2Kan.reflPath a)) :
    pi2EquivInt a (KZ2Kan.trackDiffPi2 y x) = trackVal y - trackVal x := by
  have h := congrArg trackVal (KZ2Kan.trackDiffPi2_smul y x)
  rw [trackVal_smul] at h
  omega

/-- **`π₂` of the carrier of `KZ2Kan` is nontrivial** (a non-vacuous instance of the torsor
theorem: the action is free, so the unequal pair gives a nonzero element). -/
theorem nontrivial_pi2 (a : KZ2Kan.Obj) :
    Nontrivial (π_ 2 _ (KZ2Kan.toSimplicialSet.realizedVertex a)) :=
  (pi2EquivInt a).nontrivial

end KZ2Kan

end NaturalCoherence
