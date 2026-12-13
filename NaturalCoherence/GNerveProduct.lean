import NaturalCoherence.KA2

/-!
# The product `N(G) × K(A, 2)` with an arbitrary chosen composition label

For a group `G` and an additive commutative group `A`:

* `Cocycle1G.C G k`: (nonabelian) `G`-valued `1`-cocycles on `Fin k` (`g p q * g q r = g p r`),
  a model of the nerve of `G` (one vertex; an edge is an element of `G`). `Cocycle1G.glue`:
  gluing along a horn of dimension at least two.
* `GA G A`: the simplicial set whose `m`-simplices are pairs of a `G`-valued `1`-cocycle and a
  normalized `A`-valued `2`-cocycle on `Fin (m + 1)`, i.e. the product `N(G) × K(A, 2)`.
  `kanComplex_GA`: it is a Kan complex (each component glued separately).
* `NKan.withInnerFill`: replace the chosen filler of the inner `2`-horns `Λ[2, 1]` (the horns used
  by `compPath`) of a native Kan complex, keeping all other chosen fillers.
* `GAKan b` for **an arbitrary function `b : G → G → A`**: the native Kan complex on `GA G A`
  whose chosen inner `2`-horn filler over edges `g, h` is the triangle with edges
  `g, g * h, h` carrying the label `b g h`. Every other horn is filled by a classically chosen
  filler, about which nothing is used except the horn equations.

Results, for every `b` (with `gv` the group element of an edge and `lab` the label of a
`2`-simplex, both read off the actual simplices):

* `gv_compPath`, `lab_compTriangle`: the chosen composite of `g` and `h` is `g * h`, and the chosen
  comparison triangle carries `b g h`.
* `lab_trianglePath2`, `lab_symmPath2`, `lab_transPath2`: the comparison of two triangles carries
  the difference of their labels, inversion negates, vertical composition adds.
* `lab_whiskerRightPath2`, `lab_whiskerLeftPath2`: whiskering preserves labels.
* `lab_associatorPath2`: **the associator carries the oriented coboundary**
  `δb(g, h, k) = b h k - b (g * h) k + b g (h * k) - b g h`.
* `nonempty_path3_iff`: a native `Path3 α β` exists iff `lab α = lab β`.
* `pentagon`: the two composites of the pentagon (built from the native associators, whiskerings
  and vertical composition) are joined by a native `Path3`; the label identity is `δ(δb) = 0`
  (`coboundary_coboundary`).
* `Example`: `G = Multiplicative ℤ`, `A = ℤ`, `b g h = g * h ^ 2`. Face checks of the chosen
  triangle, the associator at `(1, 1, 1)` carries `2` (and `12` at `(1, 2, 3)`), it is not joined
  to the zero `2`-cell, and with `b = 0` it is.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence

open HigherLambdaModel.Lambda.ExtensionalKan

/-! ### `G`-valued `1`-cocycles -/

namespace Cocycle1G

open Cocycle

variable (G : Type) [Group G]

/-- `G`-valued `1`-cocycles on `Fin k`. -/
def C (k : ℕ) : Type := {g : Fin k → Fin k → G // ∀ p q r, g p q * g q r = g p r}

variable {G} {k : ℕ}

lemma C.diag (a : C G k) (p : Fin k) : a.1 p p = 1 :=
  mul_left_cancel (a := a.1 p p) (by rw [a.2 p p p, mul_one])

lemma C.eq_inv_mul (a : C G k) (p q r : Fin k) : a.1 q r = (a.1 p q)⁻¹ * a.1 p r :=
  eq_inv_mul_of_mul_eq (a.2 p q r)

/-- The coboundary of a `0`-cochain (a potential). -/
def ofPot (f : Fin k → G) : C G k :=
  ⟨fun p q => (f p)⁻¹ * f q, fun p q r => by simp [mul_assoc]⟩

@[simp]
lemma ofPot_apply (f : Fin k → G) (p q : Fin k) : (ofPot f).1 p q = (f p)⁻¹ * f q := rfl

/-- A cocycle on `Fin (n + 1)` is determined by its values out of `0`. -/
lemma C.ext_zero {n : ℕ} {a b : C G (n + 1)} (h : ∀ q, a.1 0 q = b.1 0 q) : a = b := by
  apply Subtype.ext
  funext p q
  rw [a.eq_inv_mul 0 p q, b.eq_inv_mul 0 p q, h, h]

instance : Subsingleton (C G 1) :=
  ⟨fun a b => C.ext_zero fun q => by rw [Fin.fin_one_eq_zero q, a.diag, b.diag]⟩

lemma C.ext_two {a b : C G 2} (h : a.1 0 1 = b.1 0 1) : a = b :=
  C.ext_zero fun q => by
    have hq : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hq with rfl | rfl
    · rw [a.diag, b.diag]
    · exact h

lemma C.ext_three {a b : C G 3} (h01 : a.1 0 1 = b.1 0 1) (h12 : a.1 1 2 = b.1 1 2) : a = b :=
  C.ext_zero fun q => by
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
    rcases hq with rfl | rfl | rfl
    · rw [a.diag, b.diag]
    · exact h01
    · rw [← a.2 0 1 2, ← b.2 0 1 2, h01, h12]

section Glue

variable {m : ℕ} {i : Fin (m + 3)} (a : ∀ j : Fin (m + 3), j ≠ i → C G (m + 2))
  (hcomp : ∀ (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) (p q : Fin (m + 1)),
    (a j hj).1 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove p)
        ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove q) =
      (a k hk).1 ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove p)
        ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove q))

include hcomp in
lemma indep_lt (l l' : Fin (m + 3)) (hl : l ≠ i) (hl' : l' ≠ i) (hll' : l < l')
    (x y : Fin (m + 3)) (hxl : x ≠ l) (hxl' : x ≠ l') (hyl : y ≠ l) (hyl' : y ≠ l') :
    (a l hl).1 (pos l x hxl) (pos l y hyl) = (a l' hl').1 (pos l' x hxl') (pos l' y hyl') := by
  have key : ∀ z (hzl : z ≠ l) (hzl' : z ≠ l'), ∃ p : Fin (m + 1),
      pos l z hzl = (l'.pred (Fin.ne_zero_of_lt hll')).succAbove p ∧
      pos l' z hzl' = (l.castPred (Fin.ne_last_of_lt hll')).succAbove p := by
    intro z hzl hzl'
    have hne : pos l z hzl ≠ l'.pred (Fin.ne_zero_of_lt hll') := by
      intro h
      apply hzl'
      rw [← succAbove_pos l z hzl, h]
      ext
      have hv : l.val < l'.val := hll'
      rw [val_succAbove]
      simp only [Fin.val_pred]
      split_ifs <;> omega
    refine ⟨pos _ _ hne, (succAbove_pos _ _ _).symm, ?_⟩
    rw [pos_eq_iff, ← succAbove_succAbove l l' hll', succAbove_pos, succAbove_pos]
  obtain ⟨p, hp, hp'⟩ := key x hxl hxl'
  obtain ⟨q, hq, hq'⟩ := key y hyl hyl'
  rw [hp, hq, hp', hq']
  exact hcomp l l' hl hl' hll' p q

include hcomp in
lemma indep (l l' : Fin (m + 3)) (hl : l ≠ i) (hl' : l' ≠ i)
    (x y : Fin (m + 3)) (hxl : x ≠ l) (hxl' : x ≠ l') (hyl : y ≠ l) (hyl' : y ≠ l') :
    (a l hl).1 (pos l x hxl) (pos l y hyl) = (a l' hl').1 (pos l' x hxl') (pos l' y hyl') := by
  rcases lt_trichotomy l l' with h | rfl | h
  · exact indep_lt a hcomp l l' hl hl' h x y hxl hxl' hyl hyl'
  · rfl
  · exact (indep_lt a hcomp l' l hl' hl h x y hxl' hxl hyl' hyl).symm

/-- The potential relative to the missing vertex `i`. -/
noncomputable def potential (q : Fin (m + 3)) : G :=
  if q = i then 1 else
    (a (other i q) (other_ne_left i q)).1 (pos _ i (other_ne_left i q).symm)
      (pos _ q (other_ne_right i q).symm)

include hcomp in
lemma potential_succAbove (j : Fin (m + 3)) (hj : j ≠ i) (r : Fin (m + 2)) :
    potential a (j.succAbove r) = (a j hj).1 (pos j i hj.symm) r := by
  unfold potential
  split_ifs with hq
  · have : pos j i hj.symm = r := (pos_eq_iff _ _ _ _).2 hq
    rw [this, C.diag]
  · have := indep a hcomp (other i (j.succAbove r)) j (other_ne_left _ _) hj i (j.succAbove r)
      (other_ne_left _ _).symm hj.symm (other_ne_right _ _).symm (Fin.succAbove_ne j r)
    rw [this, pos_succAbove]

include hcomp in
/-- **Gluing `G`-valued `1`-cocycles along a horn** of dimension at least two. -/
theorem glue : ∃ B : C G (m + 3), ∀ (j : Fin (m + 3)) (hj : j ≠ i) (p q : Fin (m + 2)),
    B.1 (j.succAbove p) (j.succAbove q) = (a j hj).1 p q := by
  refine ⟨ofPot (potential a), fun j hj p q => ?_⟩
  rw [ofPot_apply, potential_succAbove a hcomp j hj, potential_succAbove a hcomp j hj,
    ← C.eq_inv_mul]

end Glue

end Cocycle1G

/-! ### The simplicial set `N(G) × K(A, 2)` -/

variable (G : Type) [Group G] (A : Type) [AddCommGroup A]

/-- The product of the nerve of `G` (as `1`-cocycles) and `K(A, 2)` (as normalized
`2`-cocycles). -/
def GA : SSet.{0} where
  obj m := Cocycle1G.C G (m.unop.len + 1) × Cocycle2A.C A (m.unop.len + 1)
  map θ := ↾fun x =>
    (⟨fun p q => x.1.1 (θ.unop.toOrderHom p) (θ.unop.toOrderHom q), fun _ _ _ => x.1.2 _ _ _⟩,
      ⟨fun p q r => x.2.1 (θ.unop.toOrderHom p) (θ.unop.toOrderHom q) (θ.unop.toOrderHom r),
        ⟨fun _ _ _ _ => x.2.2.1 _ _ _ _, fun _ _ => x.2.2.2.1 _ _,
          fun _ _ => x.2.2.2.2.1 _ _, fun _ _ => x.2.2.2.2.2 _ _⟩⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G A}

instance Cocycle2A.subsingleton_one : Subsingleton (Cocycle2A.C A 1) :=
  ⟨fun a b => Subtype.ext (funext fun p => funext fun q => funext fun r => by
    rw [Subsingleton.elim q p, a.left, b.left])⟩

/-- A `k`-simplex of `GA G A` from its two components. -/
def GA.mk {k : ℕ} (x : Cocycle1G.C G (k + 1) × Cocycle2A.C A (k + 1)) : (GA G A) _⦋k⦌ := x

lemma GA_δ_fst {k : ℕ} (j : Fin (k + 2)) (x : (GA G A) _⦋k + 1⦌) (p q : Fin (k + 1)) :
    ((GA G A).δ j x).1.1 p q = x.1.1 (j.succAbove p) (j.succAbove q) := rfl

lemma GA_δ_snd {k : ℕ} (j : Fin (k + 2)) (x : (GA G A) _⦋k + 1⦌) (p q r : Fin (k + 1)) :
    ((GA G A).δ j x).2.1 p q r = x.2.1 (j.succAbove p) (j.succAbove q) (j.succAbove r) := rfl

instance GA.subsingleton_zero : Subsingleton ((GA G A) _⦋0⦌) :=
  inferInstanceAs (Subsingleton (Cocycle1G.C G 1 × Cocycle2A.C A 1))

/-- Edges are determined by their group element. -/
lemma GA.edge_ext {x y : (GA G A) _⦋1⦌} (h : x.1.1 0 1 = y.1.1 0 1) : x = y :=
  Prod.ext (Cocycle1G.C.ext_two h) (Cocycle2A.C.subsingleton_two.elim _ _)

/-- Triangles are determined by two edges and the label. -/
lemma GA.tri_ext {x y : (GA G A) _⦋2⦌} (h01 : x.1.1 0 1 = y.1.1 0 1)
    (h12 : x.1.1 1 2 = y.1.1 1 2) (h : x.2.1 0 1 2 = y.2.1 0 1 2) : x = y :=
  Prod.ext (Cocycle1G.C.ext_three h01 h12) (Cocycle2A.C.eq_of_val _ _ h)

variable (G A) in
/-- `N(G) × K(A, 2)` is a Kan complex. -/
instance kanComplex_GA : KanComplex (GA G A) := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    refine ⟨yonedaEquiv.symm (GA.mk (k := 1) (Cocycle1G.ofPot fun _ => 1, Cocycle2A.zero 2)),
      fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact Subsingleton.elim _ _
  | succ n =>
    -- the `G`-component of the faces glues along any horn of dimension `≥ 2`
    let a : ∀ j : Fin (n + 3), j ≠ i → Cocycle1G.C G (n + 2) := fun j hj =>
      (yonedaEquiv (f j hj) : (GA G A) _⦋n + 1⦌).1
    have hface : ∀ (j l : Fin (n + 3)) (hj : j ≠ i) (hl : l ≠ i) (hjl : j < l),
        (GA G A).δ (l.pred (Fin.ne_zero_of_lt hjl)) (yonedaEquiv (f j hj)) =
          (GA G A).δ (j.castPred (Fin.ne_last_of_lt hjl)) (yonedaEquiv (f l hl)) := by
      intro j l hj hl hjl
      have h := (horn.isCompatible_iff f).1 hf j l hj hl hjl
      rw [← yonedaEquiv.symm_apply_apply (f j hj), ← yonedaEquiv.symm_apply_apply (f l hl),
        stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at h
      exact yonedaEquiv.symm.injective h
    have hcompG : ∀ (j l : Fin (n + 3)) (hj : j ≠ i) (hl : l ≠ i) (hjl : j < l)
        (p q : Fin (n + 1)),
        (a j hj).1 ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove p)
            ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove q) =
          (a l hl).1 ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove p)
            ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove q) := fun j l hj hl hjl p q =>
      congrArg (fun x : (GA G A) _⦋n⦌ => x.1.1 p q) (hface j l hj hl hjl)
    obtain ⟨BG, hBG⟩ := Cocycle1G.glue a hcompG
    cases n with
    | zero =>
      refine ⟨yonedaEquiv.symm (GA.mk (k := 2) (BG, Cocycle2A.zero 3)), fun j hj => ?_⟩
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
      congr 1
      exact Prod.ext (Subtype.ext (funext fun p => funext fun q => hBG j hj p q))
        (Cocycle2A.C.subsingleton_two.elim _ _)
    | succ m =>
      let c : ∀ j : Fin (m + 4), j ≠ i → Cocycle2A.C A (m + 3) := fun j hj =>
        (yonedaEquiv (f j hj) : (GA G A) _⦋m + 2⦌).2
      have hcompA : ∀ (j l : Fin (m + 4)) (hj : j ≠ i) (hl : l ≠ i) (hjl : j < l)
          (p q r : Fin (m + 2)),
          (c j hj).1 ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove p)
              ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove q)
              ((l.pred (Fin.ne_zero_of_lt hjl)).succAbove r) =
            (c l hl).1 ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove p)
              ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove q)
              ((j.castPred (Fin.ne_last_of_lt hjl)).succAbove r) := fun j l hj hl hjl p q r =>
        congrArg (fun x : (GA G A) _⦋m + 1⦌ => x.2.1 p q r) (hface j l hj hl hjl)
      obtain ⟨BA, hBA⟩ := Cocycle2A.glue c hcompA
      refine ⟨yonedaEquiv.symm (GA.mk (k := m + 3) (BG, BA)), fun j hj => ?_⟩
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
      congr 1
      exact Prod.ext (Subtype.ext (funext fun p => funext fun q => hBG j hj p q))
        (Subtype.ext (funext fun p => funext fun q => funext fun r => hBA j hj p q r))

/-! ### Replacing the chosen inner `2`-horn filler -/

/-- Replace the chosen filler of the inner `2`-horns `Λ[2, 1]` of a native Kan complex by `f`;
every other chosen filler is kept. -/
def NKan.withInnerFill (K : NKan) (f : Horn K.toSimplicialSet 1 1 → K.Simplex 2)
    (hf : ∀ (Λ : Horn K.toSimplicialSet 1 1) {i : ℕ} (_hi : i ≤ 2) (hmi : i ≠ 1),
      K.face 1 i (f Λ) = Λ.facet i hmi) : NKan where
  toSimplicialSet := K.toSimplicialSet
  fill := fun {n missing} Λ =>
    match n, missing, Λ with
    | 1, 1, Λ => f Λ
    | _, _, Λ => K.fill Λ
  fill_spec := by
    intro n missing Λ i hi hmi
    match n, missing, Λ with
    | 1, 1, Λ => exact hf Λ hi hmi
    | 0, _, Λ => exact K.fill_spec Λ hi hmi
    | 1, 0, Λ => exact K.fill_spec Λ hi hmi
    | 1, _ + 2, Λ => exact K.fill_spec Λ hi hmi
    | _ + 2, _, Λ => exact K.fill_spec Λ hi hmi

/-! ### The native Kan complex with chosen composition labels `b` -/

/-- `GA G A` as a native Kan complex with a classically chosen filler function. -/
noncomputable def GAKan0 (G A : Type) [Group G] [AddCommGroup A] : NKan :=
  (ChosenKan.ofKanComplex (GA G A)).toNKan

namespace GAKan0

lemma face_eq {n : ℕ} (j : ℕ) (hj : j ≤ n + 1) (x : (GAKan0 G A).Simplex (n + 1)) :
    (GAKan0 G A).face n j x = (GA G A).δ ⟨j, by omega⟩ x :=
  ChosenKan.nface_eq (K := ChosenKan.ofKanComplex (GA G A)) hj x

lemma degen_eq {n : ℕ} (j : ℕ) (hj : j ≤ n) (x : (GAKan0 G A).Simplex n) :
    (GAKan0 G A).degen n j x = (GA G A).σ ⟨j, by omega⟩ x :=
  ChosenKan.ndegen_eq (K := ChosenKan.ofKanComplex (GA G A)) hj x

/-- The group element of an edge. -/
def gv (x : (GAKan0 G A).Simplex 1) : G := x.1.1 0 1

/-- The chosen comparison triangle over the edges `g` (face `2`) and `h` (face `0`): edges
`g, g * h, h` and label `b g h`. -/
def innerTriangle (g h : G) (n : A) : (GAKan0 G A).Simplex 2 :=
  (Cocycle1G.ofPot (fun q : Fin 3 => if q = 0 then 1 else if q = 1 then g else g * h),
    Cocycle2A.ofCochain (labelCochain n) (labelCochain_antisymm n) (labelCochain_diag n))

lemma innerTriangle_face0 (g h : G) (n : A) :
    gv ((GAKan0 G A).face 1 0 (innerTriangle g h n)) = h := by
  rw [face_eq 0 (by omega)]
  change ((GA G A).δ _ _).1.1 0 1 = h
  erw [GA_δ_fst]
  simp [innerTriangle, Fin.succAbove]

lemma innerTriangle_face1 (g h : G) (n : A) :
    gv ((GAKan0 G A).face 1 1 (innerTriangle g h n)) = g * h := by
  rw [face_eq 1 (by omega)]
  change ((GA G A).δ _ _).1.1 0 1 = g * h
  erw [GA_δ_fst]
  simp [innerTriangle, Fin.succAbove]

lemma innerTriangle_face2 (g h : G) (n : A) :
    gv ((GAKan0 G A).face 1 2 (innerTriangle g h n)) = g := by
  rw [face_eq 2 (by omega)]
  change ((GA G A).δ _ _).1.1 0 1 = g
  erw [GA_δ_fst]
  simp [innerTriangle, Fin.succAbove]

/-- The inner filler determined by `b`. -/
def innerFill (b : G → G → A) (Λ : Horn (GAKan0 G A).toSimplicialSet 1 1) :
    (GAKan0 G A).Simplex 2 :=
  let g := gv (Λ.facet 2 (by omega))
  let h := gv (Λ.facet 0 (by omega))
  innerTriangle g h (b g h)

lemma innerFill_spec (b : G → G → A) (Λ : Horn (GAKan0 G A).toSimplicialSet 1 1) {i : ℕ}
    (hi : i ≤ 2) (hmi : i ≠ 1) : (GAKan0 G A).face 1 i (innerFill b Λ) = Λ.facet i hmi := by
  have hi' : i = 0 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl
  · exact GA.edge_ext (innerTriangle_face0 _ _ _)
  · exact GA.edge_ext (innerTriangle_face2 _ _ _)

end GAKan0

/-- **The model**: `N(G) × K(A, 2)` whose chosen composition triangle over `g, h` carries
`b g h`, for an arbitrary `b : G → G → A`. -/
noncomputable def GAKan (b : G → G → A) : NKan :=
  NKan.withInnerFill (GAKan0 G A) (GAKan0.innerFill b) (GAKan0.innerFill_spec b)

namespace GAKan

variable (b : G → G → A)

/-- The group element of an edge. -/
def gv (x : (GAKan b).Simplex 1) : G := x.1.1 0 1

/-- The label in `A` of a `2`-simplex. -/
def lab (x : (GAKan b).Simplex 2) : A := x.2.1 0 1 2

variable {b}

instance subsingleton_obj : Subsingleton (GAKan b).Obj :=
  inferInstanceAs (Subsingleton ((GA G A) _⦋0⦌))

lemma face_eq {n : ℕ} (j : ℕ) (hj : j ≤ n + 1) (x : (GAKan b).Simplex (n + 1)) :
    (GAKan b).face n j x = (GA G A).δ ⟨j, by omega⟩ x :=
  GAKan0.face_eq j hj x

lemma degen_eq {n : ℕ} (j : ℕ) (hj : j ≤ n) (x : (GAKan b).Simplex n) :
    (GAKan b).degen n j x = (GA G A).σ ⟨j, by omega⟩ x :=
  GAKan0.degen_eq j hj x

lemma path_ext {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (h : gv b p.simplex = gv b q.simplex) : p = q := by
  cases p; cases q
  congr
  exact GA.edge_ext h

/-! #### Faces, degeneracies and the cocycle identity, read through the native operators -/

lemma gv_face10 (x : (GAKan b).Simplex 2) : gv b ((GAKan b).face 1 0 x) = x.1.1 1 2 := by
  rw [face_eq 0 (by omega)]; rfl

lemma gv_face11 (x : (GAKan b).Simplex 2) : gv b ((GAKan b).face 1 1 x) = x.1.1 0 2 := by
  rw [face_eq 1 (by omega)]; rfl

lemma gv_face12 (x : (GAKan b).Simplex 2) : gv b ((GAKan b).face 1 2 x) = x.1.1 0 1 := by
  rw [face_eq 2 (by omega)]; rfl

@[simp]
lemma gv_reflPath (v : (GAKan b).Obj) : gv b ((GAKan b).reflPath v).simplex = 1 := by
  change gv b ((GAKan b).degen 0 0 v) = 1
  rw [degen_eq 0 (by omega)]
  exact Cocycle1G.C.diag _ _

lemma lab_degen1 (j : ℕ) (hj : j ≤ 1) (y : (GAKan b).Simplex 1) :
    lab b ((GAKan b).degen 1 j y) = 0 := by
  rw [degen_eq j hj]
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · exact Cocycle2A.C.left y.2 0 1
  · exact Cocycle2A.C.right y.2 0 1

/-- The cocycle identity of the `A`-component of a `3`-simplex, through native faces. -/
lemma lab_cocycle (x : (GAKan b).Simplex 3) :
    lab b ((GAKan b).face 2 0 x) - lab b ((GAKan b).face 2 1 x) + lab b ((GAKan b).face 2 2 x) -
      lab b ((GAKan b).face 2 3 x) = 0 := by
  unfold lab
  rw [face_eq 0 (by omega) x, face_eq 1 (by omega) x, face_eq 2 (by omega) x,
    face_eq 3 (by omega) x]
  exact Cocycle2A.C.cocycle x.2 0 1 2 3

/-- The edge relation `g₀₂ = g₀₁ * g₁₂` of a triangle, through native faces. -/
theorem gv_triangle {u v w : (GAKan b).Obj} {p : (GAKan b).PathSpace u v}
    {m : (GAKan b).PathSpace u w} {q : (GAKan b).PathSpace v w}
    (τ : (GAKan b).Triangle p m q) : gv b m.simplex = gv b p.simplex * gv b q.simplex := by
  rw [← τ.face0, ← τ.face1, ← τ.face2, gv_face10, gv_face11, gv_face12]
  exact (τ.simplex.1.2 0 1 2).symm

/-- A `2`-cell only joins paths with the same group element. -/
theorem gv_path2 {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) : gv b p.simplex = gv b q.simplex := by
  have h := gv_triangle α.toTriangle
  rw [gv_reflPath, mul_one] at h
  exact h.symm

lemma path2_fst01 {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) : α.simplex.1.1 0 1 = gv b p.simplex := by
  rw [← α.face2, gv_face12]

lemma path2_fst12 {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) : α.simplex.1.1 1 2 = 1 := by
  rw [← gv_reflPath (b := b) v, ← α.face0, gv_face10]

@[simp]
lemma lab_reflPath2 {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    lab b ((GAKan b).reflPath2 p).simplex = 0 :=
  lab_degen1 1 (by omega) _

@[simp]
lemma lab_sourceDegenerateTriangle {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    lab b ((GAKan b).sourceDegenerateTriangle p).simplex = 0 :=
  lab_degen1 0 (by omega) _

/-! #### The chosen comparison triangle -/

lemma compSimplex_eq {u v w : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) :
    (GAKan b).compSimplex p q =
      GAKan0.innerTriangle (gv b p.simplex) (gv b q.simplex) (b (gv b p.simplex) (gv b q.simplex)) :=
  rfl

/-- **The chosen comparison triangle over `g, h` carries `b g h`.** -/
@[simp]
theorem lab_compTriangle {u v w : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) :
    lab b ((GAKan b).compTriangle p q).simplex = b (gv b p.simplex) (gv b q.simplex) := by
  change lab b ((GAKan b).compSimplex p q) = _
  rw [compSimplex_eq]
  simp [lab, GAKan0.innerTriangle, labelCochain]

/-- The chosen composite of `g` and `h` is `g * h`. -/
@[simp]
theorem gv_compPath {u v w : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) :
    gv b ((GAKan b).compPath p q).simplex = gv b p.simplex * gv b q.simplex :=
  gv_triangle ((GAKan b).compTriangle p q)

/-! #### Labels of the native recipes -/

/-- The label of the missing face `1` of any chosen filler of a `3`-horn `Λ[3, 1]`. -/
theorem lab_fill_face1 (Λ : Horn (GAKan b).toSimplicialSet 2 1) :
    lab b ((GAKan b).face 2 1 ((GAKan b).fill Λ)) =
      lab b (Λ.facet 0 (by omega)) + lab b (Λ.facet 2 (by omega)) -
        lab b (Λ.facet 3 (by omega)) := by
  have hc := lab_cocycle ((GAKan b).fill Λ)
  rw [(GAKan b).fill_spec Λ (i := 0) (by omega) (by omega),
    (GAKan b).fill_spec Λ (i := 2) (by omega) (by omega),
    (GAKan b).fill_spec Λ (i := 3) (by omega) (by omega)] at hc
  lin_from hc

/-- The label of the missing face `2` of any chosen filler of a `3`-horn `Λ[3, 2]`. -/
theorem lab_fill_face2 (Λ : Horn (GAKan b).toSimplicialSet 2 2) :
    lab b ((GAKan b).face 2 2 ((GAKan b).fill Λ)) =
      lab b (Λ.facet 1 (by omega)) + lab b (Λ.facet 3 (by omega)) -
        lab b (Λ.facet 0 (by omega)) := by
  have hc := lab_cocycle ((GAKan b).fill Λ)
  rw [(GAKan b).fill_spec Λ (i := 0) (by omega) (by omega),
    (GAKan b).fill_spec Λ (i := 1) (by omega) (by omega),
    (GAKan b).fill_spec Λ (i := 3) (by omega) (by omega)] at hc
  lin_from hc

/-- The comparison `2`-cell of two triangles carries the difference of their labels. -/
@[simp]
theorem lab_trianglePath2 {u v w : (GAKan b).Obj} {p : (GAKan b).PathSpace u v}
    {m n : (GAKan b).PathSpace u w} {q : (GAKan b).PathSpace v w}
    (τ₁ : (GAKan b).Triangle p m q) (τ₂ : (GAKan b).Triangle p n q) :
    lab b ((GAKan b).trianglePath2 τ₁ τ₂).simplex = lab b τ₂.simplex - lab b τ₁.simplex := by
  change lab b ((GAKan b).face 2 1 ((GAKan b).fill ((GAKan b).triangleComparisonHorn τ₁ τ₂))) = _
  rw [lab_fill_face1]
  simp only [KanComplex.triangleComparisonHorn, Nat.reduceEqDiff, ↓reduceDIte, lab_reflPath2,
    zero_add]

/-- Inversion of `2`-cells negates labels. -/
@[simp]
theorem lab_symmPath2 {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) : lab b ((GAKan b).symmPath2 α).simplex = -lab b α.simplex := by
  unfold KanComplex.symmPath2
  dsimp only
  rw [lab_fill_face1]
  simp only [Nat.reduceEqDiff, ↓reduceDIte, lab_reflPath2, zero_add, zero_sub]

/-- Vertical composition adds labels. -/
@[simp]
theorem lab_transPath2 {u v : (GAKan b).Obj} {p q r : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) (β : (GAKan b).Path2 q r) :
    lab b ((GAKan b).transPath2 α β).simplex = lab b α.simplex + lab b β.simplex := by
  unfold KanComplex.transPath2
  dsimp only
  rw [lab_fill_face2]
  simp only [Nat.reduceEqDiff, ↓reduceDIte, lab_reflPath2, sub_zero]
  abel

/-- The auxiliary whiskering triangle carries `b(p, r) - lab α`. -/
theorem lab_whiskerRightTriangle {u v w : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) (r : (GAKan b).PathSpace v w) :
    lab b ((GAKan b).whiskerRightTriangle α r).simplex =
      b (gv b p.simplex) (gv b r.simplex) - lab b α.simplex := by
  unfold KanComplex.whiskerRightTriangle
  dsimp only
  rw [lab_fill_face2]
  simp only [Nat.reduceEqDiff, ↓reduceDIte, lab_sourceDegenerateTriangle, lab_compTriangle,
    lab_symmPath2, sub_zero]
  abel

/-- **Right whiskering preserves labels.** -/
@[simp]
theorem lab_whiskerRightPath2 {u v w : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) (r : (GAKan b).PathSpace v w) :
    lab b ((GAKan b).whiskerRightPath2 α r).simplex = lab b α.simplex := by
  unfold KanComplex.whiskerRightPath2
  rw [lab_trianglePath2, lab_whiskerRightTriangle, lab_compTriangle, gv_path2 α]
  abel

/-- **Left whiskering preserves labels.** -/
@[simp]
theorem lab_whiskerLeftPath2 {t u v : (GAKan b).Obj} (r : (GAKan b).PathSpace t u)
    {p q : (GAKan b).PathSpace u v} (α : (GAKan b).Path2 p q) :
    lab b ((GAKan b).whiskerLeftPath2 r α).simplex = lab b α.simplex := by
  change lab b ((GAKan b).face 2 1 ((GAKan b).fill ((GAKan b).whiskerLeftHorn r α))) = _
  rw [lab_fill_face1]
  simp only [KanComplex.whiskerLeftHorn, Nat.reduceEqDiff, ↓reduceDIte, lab_compTriangle,
    gv_path2 α]
  abel

/-! #### The associator is the oriented coboundary of `b` -/

/-- The oriented coboundary of a `2`-cochain on `G`. -/
def coboundary (b : G → G → A) (g h k : G) : A := b h k - b (g * h) k + b g (h * k) - b g h

/-- The coboundary of a `3`-cochain on `G`. -/
def coboundary3 (c : G → G → G → A) (g h k l : G) : A :=
  c h k l - c (g * h) k l + c g (h * k) l - c g h (k * l) + c g h k

/-- `δ ∘ δ = 0`. -/
theorem coboundary_coboundary (b : G → G → A) (g h k l : G) :
    coboundary3 (coboundary b) g h k l = 0 := by
  simp only [coboundary3, coboundary, mul_assoc]
  abel

theorem lab_assocTriangle {u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) (r : (GAKan b).PathSpace w x) :
    lab b ((GAKan b).assocTriangle p q r).simplex =
      b (gv b p.simplex * gv b q.simplex) (gv b r.simplex) +
        b (gv b p.simplex) (gv b q.simplex) - b (gv b q.simplex) (gv b r.simplex) := by
  unfold KanComplex.assocTriangle
  dsimp only
  rw [lab_fill_face2]
  simp only [Nat.reduceEqDiff, ↓reduceDIte, lab_compTriangle, gv_compPath]

/-- **The native associator carries the oriented coboundary of `b`.** -/
@[simp]
theorem lab_associatorPath2 {u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) (r : (GAKan b).PathSpace w x) :
    lab b ((GAKan b).associatorPath2 p q r).simplex =
      coboundary b (gv b p.simplex) (gv b q.simplex) (gv b r.simplex) := by
  unfold KanComplex.associatorPath2
  rw [lab_trianglePath2, lab_assocTriangle, lab_compTriangle, gv_compPath, coboundary]
  abel

/-! #### Exact `Path3` labels -/

/-- A native `Path3` forces equal labels. -/
theorem lab_eq_of_path3 {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    {α β : (GAKan b).Path2 p q} (h : (GAKan b).Path3 α β) : lab b α.simplex = lab b β.simplex := by
  have hc := lab_cocycle h.simplex
  rw [h.face0, h.face1, h.face2, h.face3, lab_reflPath2, lab_reflPath2] at hc
  lin_from hc

/-- Conversely, equal labels give an explicit native `Path3`. -/
def path3OfLab {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α β : (GAKan b).Path2 p q) (h : lab b α.simplex = lab b β.simplex) :
    (GAKan b).Path3 α β := by
  let w := lab b α.simplex
  let g := gv b p.simplex
  let c : Fin 4 → Fin 4 → A := fun q r =>
    if q = 0 ∧ r = 3 then -w else if q = 3 ∧ r = 0 then w else 0
  have hc : ∀ q r, c r q = -c q r := by
    intro q r
    fin_cases q <;> fin_cases r <;> simp [c]
  have hd : ∀ q, c q q = 0 := by
    intro q
    fin_cases q <;> simp [c]
  let x : (GAKan b).Simplex 3 :=
    (Cocycle1G.ofPot (fun q : Fin 4 => if q = 0 then 1 else g), Cocycle2A.ofCochain c hc hd)
  have e1 : ∀ (γ : (GAKan b).Path2 p q), γ.simplex.1.1 0 1 = g := path2_fst01
  have e2 : ∀ (γ : (GAKan b).Path2 p q), γ.simplex.1.1 1 2 = 1 := path2_fst12
  have r1 : ((GAKan b).reflPath2 ((GAKan b).reflPath v)).simplex.1.1 0 1 = 1 := by
    rw [path2_fst01, gv_reflPath]
  have r2 : ((GAKan b).reflPath2 ((GAKan b).reflPath v)).simplex.1.1 1 2 = 1 := path2_fst12 _
  have p1 : ((GAKan b).reflPath2 p).simplex.1.1 0 1 = g := path2_fst01 _
  have p2 : ((GAKan b).reflPath2 p).simplex.1.1 1 2 = 1 := path2_fst12 _
  refine
    { simplex := x
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · rw [face_eq 0 (by omega)]
    refine GA.tri_ext ?_ ?_ ?_
    · rw [r1]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · rw [r2]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · change _ = lab b _
      rw [lab_reflPath2]; erw [GA_δ_snd]; simp [x, c, Fin.succAbove]
  · rw [face_eq 1 (by omega)]
    refine GA.tri_ext ?_ ?_ ?_
    · rw [e1]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · rw [e2]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · change _ = lab b _
      rw [← h]; erw [GA_δ_snd]; simp [x, c, w, Fin.succAbove]
  · rw [face_eq 2 (by omega)]
    refine GA.tri_ext ?_ ?_ ?_
    · rw [e1]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · rw [e2]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · change _ = lab b _
      erw [GA_δ_snd]; simp [x, c, w, Fin.succAbove]
  · rw [face_eq 3 (by omega)]
    refine GA.tri_ext ?_ ?_ ?_
    · rw [p1]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · rw [p2]; erw [GA_δ_fst]; simp [x, Fin.succAbove]
    · change _ = lab b _
      rw [lab_reflPath2]; erw [GA_δ_snd]; simp [x, c, Fin.succAbove]

/-- **Exact `Path3` labels** in `GAKan b`. -/
theorem nonempty_path3_iff {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α β : (GAKan b).Path2 p q) :
    Nonempty ((GAKan b).Path3 α β) ↔ lab b α.simplex = lab b β.simplex :=
  ⟨fun ⟨h⟩ => lab_eq_of_path3 h, fun h => ⟨path3OfLab α β h⟩⟩

/-- The `2`-cell between paths with the same group element carrying the label `n`. -/
def mkPath2 {u v : (GAKan b).Obj} (p q : (GAKan b).PathSpace u v)
    (hpq : gv b p.simplex = gv b q.simplex) (n : A) : (GAKan b).Path2 p q where
  simplex := GAKan0.innerTriangle (gv b p.simplex) 1 n
  face0 := by
    refine GA.edge_ext ?_
    rw [show ((GAKan b).reflPath v).simplex.1.1 0 1 = 1 from gv_reflPath v]
    exact GAKan0.innerTriangle_face0 _ _ _
  face1 := by
    refine GA.edge_ext ?_
    rw [show q.simplex.1.1 0 1 = gv b q.simplex from rfl, ← hpq]
    exact (GAKan0.innerTriangle_face1 _ _ _).trans (mul_one _)
  face2 := GA.edge_ext (GAKan0.innerTriangle_face2 _ _ _)

@[simp]
lemma lab_mkPath2 {u v : (GAKan b).Obj} (p q : (GAKan b).PathSpace u v)
    (hpq : gv b p.simplex = gv b q.simplex) (n : A) : lab b (mkPath2 p q hpq n).simplex = n := by
  simp [mkPath2, lab, GAKan0.innerTriangle, labelCochain]

/-- The reflexive `2`-cell transported along an equality of paths carries `0`. -/
@[simp]
lemma lab_eqPath2 {u v : (GAKan b).Obj} {m n : (GAKan b).PathSpace u v} (h : m = n) :
    lab b (h ▸ (GAKan b).reflPath2 m : (GAKan b).Path2 m n).simplex = 0 := by
  subst h
  exact lab_reflPath2 m

/-! #### The pentagon -/

/-- The pentagon composite through the whiskered associators. -/
noncomputable def pentagonLong {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :=
  (GAKan b).transPath2
    ((GAKan b).transPath2 ((GAKan b).whiskerRightPath2 ((GAKan b).associatorPath2 p q r) s)
      ((GAKan b).associatorPath2 p ((GAKan b).compPath q r) s))
    ((GAKan b).whiskerLeftPath2 p ((GAKan b).associatorPath2 q r s))

/-- The pentagon composite of two associators. -/
noncomputable def pentagonShort {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :=
  (GAKan b).transPath2 ((GAKan b).associatorPath2 ((GAKan b).compPath p q) r s)
    ((GAKan b).associatorPath2 p q ((GAKan b).compPath r s))

/-- The labels of the two pentagon composites differ by `δ(δb)`. -/
theorem lab_pentagon {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    lab b (pentagonLong p q r s).simplex - lab b (pentagonShort p q r s).simplex =
      coboundary3 (coboundary b) (gv b p.simplex) (gv b q.simplex) (gv b r.simplex)
        (gv b s.simplex) := by
  simp only [pentagonLong, pentagonShort, lab_transPath2, lab_whiskerRightPath2,
    lab_whiskerLeftPath2, lab_associatorPath2, gv_compPath, coboundary3]
  abel

/-- **The pentagon**, from `δ(δb) = 0`: the two native composites are joined by a native
`Path3`, for every `b`. -/
theorem pentagon {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    Nonempty ((GAKan b).Path3 (pentagonLong p q r s) (pentagonShort p q r s)) := by
  rw [nonempty_path3_iff]
  have h := lab_pentagon p q r s
  rw [coboundary_coboundary] at h
  exact sub_eq_zero.1 h

end GAKan

/-! ### The integer example `b(g, h) = g * h²` -/

namespace GAKan.Example

/-- `G = ℤ` (written multiplicatively), `A = ℤ`, `b(g, h) = g * h²`. -/
def b (g h : Multiplicative ℤ) : ℤ := g.toAdd * h.toAdd ^ 2

/-- The model. -/
noncomputable abbrev K : NKan := GAKan b

/-- The vertex, in the model with any composition labels `c`. -/
def v' (c : Multiplicative ℤ → Multiplicative ℤ → ℤ) : (GAKan c).Obj :=
  ((Cocycle1G.ofPot fun _ => 1), Cocycle2A.zero 1)

/-- The vertex of `K`. -/
abbrev v : K.Obj := v' b

/-- The edge carrying `n`, in the model with any composition labels `c`. -/
def edge' (c : Multiplicative ℤ → Multiplicative ℤ → ℤ) (n : ℤ) : (GAKan c).PathSpace (v' c) (v' c) where
  simplex := (Cocycle1G.ofPot (fun q : Fin 2 => if q = 0 then 1 else Multiplicative.ofAdd n),
    Cocycle2A.zero 2)
  source := Subsingleton.elim _ _
  target := Subsingleton.elim _ _

/-- The edge carrying `n` in the model `K`. -/
abbrev edge (n : ℤ) : K.PathSpace v v := edge' b n

@[simp]
lemma gv_edge' (c : Multiplicative ℤ → Multiplicative ℤ → ℤ) (n : ℤ) :
    gv c (edge' c n).simplex = Multiplicative.ofAdd n := by
  simp [gv, edge']

@[simp]
lemma gv_edge (n : ℤ) : gv b (edge n).simplex = Multiplicative.ofAdd n := gv_edge' b n

/-- Face checks of the chosen comparison triangle over `1` (face `2`) and `2` (face `0`):
its faces carry `2`, `3`, `1` in the order `d₀, d₁, d₂`, and its label is `b 1 2 = 4`. -/
example :
    gv b (K.face 1 0 (K.compTriangle (edge 1) (edge 2)).simplex) = Multiplicative.ofAdd 2 ∧
      gv b (K.face 1 1 (K.compTriangle (edge 1) (edge 2)).simplex) = Multiplicative.ofAdd 3 ∧
      gv b (K.face 1 2 (K.compTriangle (edge 1) (edge 2)).simplex) = Multiplicative.ofAdd 1 ∧
      lab b (K.compTriangle (edge 1) (edge 2)).simplex = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(K.compTriangle _ _).face0, gv_edge]
  · rw [(K.compTriangle _ _).face1, gv_compPath, gv_edge, gv_edge, ← ofAdd_add]; rfl
  · rw [(K.compTriangle _ _).face2, gv_edge]
  · rw [lab_compTriangle, gv_edge, gv_edge]; rfl

/-- `b` is not symmetric, so the order of the faces matters: `b 2 1 = 2 ≠ 4 = b 1 2`. -/
example : lab b (K.compTriangle (edge 2) (edge 1)).simplex = 2 := by
  rw [lab_compTriangle, gv_edge, gv_edge]; rfl

/-- **The associator at `(1, 1, 1)` carries `δb(1, 1, 1) = 1 - 2 + 4 - 1 = 2`.** -/
theorem lab_associator_one :
    lab b (K.associatorPath2 (edge 1) (edge 1) (edge 1)).simplex = 2 := by
  rw [lab_associatorPath2, gv_edge, coboundary]; rfl

/-- The inverse associator carries `-2`. -/
theorem lab_symm_associator_one :
    lab b (K.symmPath2 (K.associatorPath2 (edge 1) (edge 1) (edge 1))).simplex = -2 := by
  rw [lab_symmPath2, lab_associator_one]

/-- At `(1, 2, 3)`: `δb = b 2 3 - b 3 3 + b 1 5 - b 1 2 = 18 - 27 + 25 - 4 = 12`. -/
theorem lab_associator_123 :
    lab b (K.associatorPath2 (edge 1) (edge 2) (edge 3)).simplex = 12 := by
  rw [lab_associatorPath2, gv_edge, gv_edge, gv_edge, coboundary]; rfl

lemma assoc_paths_eq :
    K.compPath (K.compPath (edge 1) (edge 1)) (edge 1) =
      K.compPath (edge 1) (K.compPath (edge 1) (edge 1)) :=
  path_ext (by simp only [gv_compPath, mul_assoc])

/-- **The associator at `(1, 1, 1)` is nontrivial**: it is not joined by a native `Path3` to the
reflexive `2`-cell transported along the equality of the two composite paths. -/
theorem associator_not_trivial :
    IsEmpty (K.Path3 (assoc_paths_eq ▸ K.reflPath2 _ :
      K.Path2 (K.compPath (K.compPath (edge 1) (edge 1)) (edge 1))
        (K.compPath (edge 1) (K.compPath (edge 1) (edge 1))))
      (K.associatorPath2 (edge 1) (edge 1) (edge 1))) :=
  ⟨fun h => by
    have := lab_eq_of_path3 h
    rw [lab_eqPath2, lab_associator_one] at this
    exact absurd this (by decide)⟩

/-- With `b = 0` the same associator is trivial: variation of the native structure with `b`. -/
theorem associator_trivial_zero :
    Nonempty ((GAKan (fun _ _ : Multiplicative ℤ => (0 : ℤ))).Path3
      (mkPath2 _ _ (by simp only [gv_compPath, mul_assoc]) 0)
      ((GAKan (fun _ _ : Multiplicative ℤ => (0 : ℤ))).associatorPath2 (edge' _ 1) (edge' _ 1)
        (edge' _ 1))) := by
  rw [nonempty_path3_iff, lab_mkPath2, lab_associatorPath2, coboundary]
  simp

/-- The pentagon holds in the example, with a nonzero associator. -/
example : Nonempty (K.Path3 (pentagonLong (edge 1) (edge 1) (edge 1) (edge 1))
    (pentagonShort (edge 1) (edge 1) (edge 1) (edge 1))) :=
  pentagon _ _ _ _

end GAKan.Example

end NaturalCoherence
