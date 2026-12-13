import NaturalCoherence.FixedDim

/-!
# The circle test

* `Cocycle.glue`: integer `1`-cocycles on the faces of `Δ[m + 2]` other than the `i`-th that agree
  on common codimension-two faces glue to a cocycle on `Δ[m + 2]`.
* `BZ`: the simplicial set of integer `1`-cocycles (`m`-simplices are functions
  `a : Fin (m + 1) → Fin (m + 1) → ℤ` with `a i j + a j k = a i k`, functorial by precomposition).
  It is a model of the classifying space of `ℤ`. `kanComplex_BZ`: it is a Kan complex.
* `circle`: `Δ[1]` with its two endpoints identified (a pushout), with loop `circle.loop`.
* `circleBoundary`: the uniform `2`-boundary over the input `circle` with faces
  `(d₀, d₁, d₂) = (e, e, ℓ)`, where `e` is the constant edge at the base point and `ℓ` is the
  loop (degree one).
* `not_exists_naturalFiller_circleBoundary`: this uniform boundary has **no** strictly natural
  filler. The obstruction is detected in `BZ`, where the loop goes to the cocycle with
  `a 0 1 = 1`, while a filler would force `1 + 0 = 0`.
* `not_weaklyContractible_circle`: hence the circle is not weakly contractible.
* `forall_exists_naturalFiller_circle_three_iff`: all uniform `3`-boundaries over the circle have
  strictly natural fillers iff `HomotopyClasses (U F circle) 2 (unit a)` is trivial at every vertex
  `a` of the circle. This only instantiates the general criterion. The right-hand side
  (`π₂` of a Kan replacement of the circle vanishes) is **not proved here**; see `STATUS.md`.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra

universe u

namespace NaturalCoherence

namespace Cocycle

/-- Integer `1`-cocycles on `Fin k`. -/
def C (k : ℕ) : Type := {a : Fin k → Fin k → ℤ // ∀ i j l, a i j + a j l = a i l}

lemma C.diag {k : ℕ} (a : C k) (i : Fin k) : a.1 i i = 0 := by
  have := a.2 i i i
  omega

lemma C.eq_sub {k : ℕ} (a : C k) (i j l : Fin k) : a.1 j l = a.1 i l - a.1 i j := by
  have := a.2 i j l
  omega

instance : Subsingleton (C 1) := by
  constructor
  intro a b
  apply Subtype.ext
  funext i j
  fin_cases i; fin_cases j
  simp [C.diag]

lemma val_succAbove {k : ℕ} (p : Fin (k + 1)) (i : Fin k) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def]

/-- The position of `x ≠ l` in the face of `Fin (k + 1)` missing `l`. -/
def pos {k : ℕ} (l x : Fin (k + 1)) (hx : x ≠ l) : Fin k :=
  ⟨if x.val < l.val then x.val else x.val - 1, by
    have : x.val ≠ l.val := fun h => hx (Fin.ext h)
    split_ifs <;> omega⟩

@[simp]
lemma succAbove_pos {k : ℕ} (l x : Fin (k + 1)) (hx : x ≠ l) : l.succAbove (pos l x hx) = x := by
  have : x.val ≠ l.val := fun h => hx (Fin.ext h)
  ext
  rw [val_succAbove]
  simp only [pos]
  split_ifs <;> omega

lemma pos_succAbove {k : ℕ} (l : Fin (k + 1)) (p : Fin k) (h : l.succAbove p ≠ l) :
    pos l (l.succAbove p) h = p :=
  Fin.succAbove_right_injective (succAbove_pos _ _ _)

lemma pos_eq_iff {k : ℕ} (l x : Fin (k + 1)) (hx : x ≠ l) (p : Fin k) :
    pos l x hx = p ↔ l.succAbove p = x :=
  ⟨fun h => h ▸ succAbove_pos _ _ _, fun h => by subst h; exact pos_succAbove _ _ _⟩

/-- The simplicial identity `δ_l ∘ δ_{l' - 1} = δ_{l'} ∘ δ_l` on vertices, for `l < l'`. -/
lemma succAbove_succAbove {k : ℕ} (l l' : Fin (k + 2)) (h : l < l') (p : Fin k) :
    l.succAbove ((l'.pred (Fin.ne_zero_of_lt h)).succAbove p) =
      l'.succAbove ((l.castPred (Fin.ne_last_of_lt h)).succAbove p) := by
  have hv : l.val < l'.val := h
  ext
  simp only [val_succAbove, Fin.val_pred, Fin.coe_castPred]
  by_cases h1 : (p : ℕ) < l <;> by_cases h2 : (p : ℕ) < l' - 1 <;>
    simp only [h1, h2, ↓reduceIte] <;> split_ifs <;> omega

section Glue

variable {m : ℕ} {i : Fin (m + 3)} (a : ∀ j : Fin (m + 3), j ≠ i → C (m + 2))
  (hcomp : ∀ (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) (p q : Fin (m + 1)),
    (a j hj).1 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove p)
        ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove q) =
      (a k hk).1 ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove p)
        ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove q))

include hcomp in
/-- Two faces agree on any two vertices they share (the case `l < l'`). -/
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

lemma exists_other (i q : Fin (m + 3)) : ∃ l : Fin (m + 3), l ≠ i ∧ l ≠ q := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

/-- A face missing both `i` and `q`. -/
noncomputable def other (i q : Fin (m + 3)) : Fin (m + 3) := (exists_other i q).choose

lemma other_ne_left (i q : Fin (m + 3)) : other i q ≠ i := (exists_other i q).choose_spec.1

lemma other_ne_right (i q : Fin (m + 3)) : other i q ≠ q := (exists_other i q).choose_spec.2

/-- The potential relative to the vertex `i`. -/
noncomputable def potential (q : Fin (m + 3)) : ℤ :=
  if q = i then 0 else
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
/-- **Gluing cocycles along a horn.** -/
theorem glue : ∃ A : C (m + 3), ∀ (j : Fin (m + 3)) (hj : j ≠ i) (p q : Fin (m + 2)),
    A.1 (j.succAbove p) (j.succAbove q) = (a j hj).1 p q := by
  refine ⟨⟨fun p q => potential a q - potential a p, fun _ _ _ => by dsimp only; omega⟩, fun j hj p q => ?_⟩
  dsimp only
  rw [potential_succAbove a hcomp j hj, potential_succAbove a hcomp j hj,
    ← C.eq_sub]

end Glue

end Cocycle

open Cocycle

/-! ### The Kan complex `BZ` of integer cocycles -/

/-- The simplicial set of integer `1`-cocycles: a model of the classifying space of `ℤ`. -/
def BZ : SSet.{u} where
  obj m := ULift.{u} (C (m.unop.len + 1))
  map θ := ↾fun a => ⟨⟨fun i j => a.down.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
    fun _ _ _ => a.down.2 _ _ _⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An `k`-simplex of `BZ` from a cocycle on `Fin (k + 1)`. -/
def BZ.mk {k : ℕ} (a : C (k + 1)) : BZ.{u} _⦋k⦌ := ⟨a⟩

/-- The cocycle of a `k`-simplex of `BZ`. -/
def BZ.val {k : ℕ} (x : BZ.{u} _⦋k⦌) : C (k + 1) := x.down

lemma BZ.ext' {k : ℕ} {x y : BZ.{u} _⦋k⦌} (h : ∀ p q, (BZ.val x).1 p q = (BZ.val y).1 p q) :
    x = y := by
  apply ULift.ext
  apply Subtype.ext
  funext p q
  exact h p q

lemma BZ_δ_apply {k : ℕ} (j : Fin (k + 2)) (a : BZ.{u} _⦋k + 1⦌) (p q : Fin (k + 1)) :
    (BZ.δ j a).down.1 p q = a.down.1 (j.succAbove p) (j.succAbove q) := rfl

lemma BZ_map_zero_apply {m : SimplexCategoryᵒᵖ} (θ : Opposite.op ⦋0⦌ ⟶ m) (z : BZ.{u} _⦋0⦌)
    (p q : Fin (m.unop.len + 1)) : (BZ.map θ z).down.1 p q = 0 := by
  change z.down.1 _ _ = 0
  rw [Subsingleton.elim (α := Fin 1) (θ.unop.toOrderHom q) (θ.unop.toOrderHom p)]
  exact C.diag (k := 1) z.down _

instance : Subsingleton (BZ.{u} _⦋0⦌) :=
  ⟨fun a b => congrArg ULift.up (Subsingleton.elim (α := C 1) a.down b.down)⟩

/-- `BZ` is a Kan complex. -/
instance kanComplex_BZ : KanComplex BZ.{u} := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    refine ⟨yonedaEquiv.symm (BZ.mk (k := 1) ⟨fun _ _ => 0, fun _ _ _ => rfl⟩), fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact Subsingleton.elim _ _
  | succ m =>
    let a : ∀ j : Fin (m + 3), j ≠ i → C (m + 2) := fun j hj => BZ.val (yonedaEquiv (f j hj))
    have hcomp : ∀ (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
        (p q : Fin (m + 1)),
        (a j hj).1 ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove p)
            ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove q) =
          (a k hk).1 ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove p)
            ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove q) := by
      intro j k hj hk hjk p q
      have h := (horn.isCompatible_iff f).1 hf j k hj hk hjk
      rw [← yonedaEquiv.symm_apply_apply (f j hj), ← yonedaEquiv.symm_apply_apply (f k hk),
        stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at h
      exact congrArg (fun x : BZ.{u} _⦋m⦌ => (BZ.val x).1 p q) (yonedaEquiv.symm.injective h)
    obtain ⟨A, hA⟩ := glue a hcomp
    refine ⟨yonedaEquiv.symm (BZ.mk (k := m + 2) A), fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    exact BZ.ext' fun p q => hA j hj p q

/-- The generating `1`-simplex of `BZ`: the cocycle `a i j = j - i`. -/
def BZ.gen : BZ.{u} _⦋1⦌ := BZ.mk ⟨fun i j => (j : ℤ) - i, fun _ _ _ => by dsimp only; omega⟩

/-! ### The circle -/

/-- The circle: `Δ[1]` with its two endpoints identified. -/
noncomputable def circle : SSet.{u} := pushout (∂Δ[1].ι) (toPt (∂Δ[1] : SSet.{u}))

/-- The loop of the circle. -/
noncomputable def circle.loop : Δ[1] ⟶ circle.{u} := pushout.inl _ _

/-- The base point of the circle. -/
noncomputable def circle.base : Δ[0] ⟶ circle.{u} := pushout.inr _ _

lemma circle.δ_loop (i : Fin 2) : stdSimplex.δ i ≫ circle.loop.{u} = circle.base := by
  have h := SSet.boundary.ι i ≫= (pushout.condition (f := ∂Δ[1].ι)
    (g := toPt (∂Δ[1] : SSet.{u})))
  rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι,
    show SSet.boundary.ι i ≫ toPt _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp] at h
  exact h

/-- The map `circle ⟶ BZ` sending the loop to the generator. -/
noncomputable def circle.toBZ : circle.{u} ⟶ BZ.{u} :=
  pushout.desc (yonedaEquiv.symm BZ.gen)
    (yonedaEquiv.symm (BZ.mk (k := 0) ⟨fun _ _ => 0, fun _ _ _ => rfl⟩))
    (SSet.boundary.hom_ext fun i => by
      rw [← Category.assoc, SSet.boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        ← Category.assoc, show SSet.boundary.ι i ≫ toPt _ = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      congr 1
      exact Subsingleton.elim _ _)

lemma circle.loop_toBZ : circle.loop.{u} ≫ circle.toBZ = SSet.yonedaEquiv.symm BZ.gen :=
  pushout.inl_desc _ _ _

/-- The base point of `U F circle`. -/
noncomputable abbrev circlePt : Δ[0] ⟶ (free circle.{u}).X := circle.base ≫ unit _

/-- The faces `(e, e, ℓ)`: the constant edge at the base point twice, then the loop. -/
noncomputable def circleFaces : Fin 3 → (Δ[1] ⟶ (free circle.{u}).X) :=
  ![toPt _ ≫ circlePt, toPt _ ≫ circlePt, circle.loop ≫ unit _]

lemma δ_circleFaces (j : Fin 3) (i : Fin 2) :
    stdSimplex.δ i ≫ circleFaces.{u} j = circlePt := by
  fin_cases j
  · change stdSimplex.δ i ≫ toPt _ ≫ circlePt = _
    rw [← Category.assoc, show stdSimplex.δ i ≫ toPt _ = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  · change stdSimplex.δ i ≫ toPt _ ≫ circlePt = _
    rw [← Category.assoc, show stdSimplex.δ i ≫ toPt _ = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  · change stdSimplex.δ i ≫ circle.loop ≫ unit _ = _
    rw [← Category.assoc, circle.δ_loop]

lemma isCompatible_circleFaces : boundary.IsCompatible circleFaces.{u} := by
  intro j k _
  rw [δ_circleFaces, δ_circleFaces]

/-- **The circle boundary** `(e, e, ℓ)`: a uniform `2`-boundary over the input `circle`, with
`d₀ = d₁ = e` the constant edge at the base point and `d₂ = ℓ` the loop. -/
noncomputable def circleBoundary : UniformBoundary circle.{u} 2 :=
  isCompatible_circleFaces.desc

/-- **The loop does not bound.** The uniform boundary `(e, e, ℓ)` over the circle has no strictly
natural filler. -/
theorem not_exists_naturalFiller_circleBoundary :
    ¬ ∃ ω, IsNaturalFiller circleBoundary.{u} ω := by
  rw [exists_naturalFiller_iff]
  rintro ⟨σ, hσ⟩
  let φ : (free circle.{u}).X ⟶ BZ.{u} := (lift (ChosenKan.ofKanComplex BZ.{u}) circle.toBZ).hom
  have hφ : unit circle ≫ φ = circle.toBZ := unit_lift _ _
  let c : BZ.{u} _⦋2⦌ := SSet.yonedaEquiv (σ ≫ φ)
  have hface : ∀ j : Fin 3, SSet.yonedaEquiv.symm (BZ.δ j c) = circleFaces j ≫ φ := by
    intro j
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← SSet.boundary.ι_ι,
      Category.assoc, ← Category.assoc ∂Δ[2].ι, hσ, ← Category.assoc, circleBoundary,
      boundary.IsCompatible.ι_desc]
  have hconst : ∀ j : Fin 3, j ≠ 2 → ∀ p q, (BZ.δ j c).down.1 p q = 0 := by
    intro j hj p q
    have h1 : circleFaces j ≫ φ = toPt _ ≫ (circlePt ≫ φ) := by
      fin_cases j
      · rfl
      · rfl
      · exact absurd rfl hj
    have h := (hface j).trans h1
    rw [toPt_comp] at h
    have h' : BZ.δ j c = SSet.yonedaEquiv (const (SSet.yonedaEquiv (circlePt ≫ φ))) := by
      rw [← h, Equiv.apply_symm_apply]
    rw [h']
    exact BZ_map_zero_apply _ _ _ _
  have h₂ : BZ.δ 2 c = BZ.gen := by
    apply SSet.yonedaEquiv.symm.injective
    rw [hface]
    change (circle.loop ≫ unit _) ≫ φ = _
    rw [Category.assoc, hφ, circle.loop_toBZ]
  have e01 : c.down.1 0 1 = 1 := by
    have := congrArg (fun a : BZ.{u} _⦋1⦌ => a.down.1 0 1) h₂
    exact this
  have e12 : c.down.1 1 2 = 0 := hconst 0 (by decide) 0 1
  have e02 : c.down.1 0 2 = 0 := hconst 1 (by decide) 0 1
  have := c.down.2 0 1 2
  omega

/-- Hence the circle is not weakly contractible. -/
theorem not_weaklyContractible_circle : ¬ WeaklyContractible circle.{u} :=
  fun h => not_exists_naturalFiller_circleBoundary (exists_naturalFiller_of_weaklyContractible h _)

/-- **Uniform `3`-boundaries over the circle: the reduction.** All of them have strictly natural
fillers iff `HomotopyClasses (U F circle) 2 (unit a)` (the underlying set of `π₂`) is trivial at
every vertex `a` of the circle. This is an instance of
`forall_exists_naturalFiller_iff_homotopyClasses_unit`. The right-hand side is the vanishing of
`π₂` of a Kan replacement of the circle, which is **not proved** in this development. -/
theorem forall_exists_naturalFiller_circle_three_iff :
    (∀ b : UniformBoundary circle.{u} 3, ∃ ω, IsNaturalFiller b ω) ↔
      ∀ a : circle.{u} _⦋0⦌,
        Subsingleton (HomotopyClasses (free circle.{u}).X 2 ((unit _).app _ a)) :=
  forall_exists_naturalFiller_iff_homotopyClasses_unit

end NaturalCoherence
