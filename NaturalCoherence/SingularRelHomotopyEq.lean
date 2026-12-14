import NaturalCoherence.SingularRelHomotopy

/-!
# Equality of homotopy classes of pointed singular simplices is relative homotopy

For a topological space `T`, `t₀ ∈ T` and pointed singular simplices
`f g : (Sing T).PtSimplex (n + 1) (pt t₀)` (continuous maps `Δⁿ⁺¹ → T` sending the boundary to
`t₀`), this file proves

* **`homotopyClasses_mk_eq_mk_iff`**: `HomotopyClasses.mk f = HomotopyClasses.mk g` iff `f` and
  `g` are homotopic relative to the boundary `∂Δⁿ⁺¹` (Mathlib's `ContinuousMap.HomotopyRel`).

This generalizes `homotopyClasses_mk_eq_one_iff` of `SingularRelHomotopy.lean` (the case
`g = const`). The geometric input is the interpolation
`interp t z = (1 - t) δ₀ z + t δ₁ z = (t z₀, (1 - t) z₀, z₁, …, z_{n+1})`, a continuous surjection
`I × Δⁿ⁺¹ → Δⁿ⁺²` (hence a quotient map: compact source, Hausdorff target) which identifies exactly
the points `(t, z)`, `(t', z)` with `z₀ = 0`.

* (simplicial ⇒ topological) `homotopyRelOfRelStruct₀'`: a relating simplex `ρ` gives the
  homotopy `(t, z) ↦ ρ (interp t z)`;
* (topological ⇒ simplicial) `relStruct₀OfHomotopyRel'`: a relative homotopy descends along
  `interp` to the relating simplex.

Nothing about spheres is used here.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

set_option autoImplicit false

noncomputable section

namespace NaturalCoherence

namespace SingularRelHomotopy

open Geometric Based IntervalExample CoveringLift SingularLoops

variable {n : ℕ}

/-! ### The interpolation `(1 - t) δ₀ z + t δ₁ z` -/

/-- The weights `(t z₀, (1 - t) z₀, z₁, …, z_{n+1})`. -/
def interpW (t : I) (z : StdSimplex ℝ (Fin (n + 2))) : Fin (n + 3) → ℝ :=
  Fin.cons ((t : ℝ) * z.weights 0)
    (Fin.cons ((1 - (t : ℝ)) * z.weights 0) fun k : Fin (n + 1) => z.weights k.succ)

lemma interpW_zero (t : I) (z : StdSimplex ℝ (Fin (n + 2))) : interpW t z 0 = t * z.weights 0 :=
  rfl

lemma interpW_one (t : I) (z : StdSimplex ℝ (Fin (n + 2))) :
    interpW t z 1 = (1 - t) * z.weights 0 := rfl

lemma interpW_succ_succ (t : I) (z : StdSimplex ℝ (Fin (n + 2))) (k : Fin (n + 1)) :
    interpW t z k.succ.succ = z.weights k.succ := rfl

lemma interpW_nonneg (t : I) (z : StdSimplex ℝ (Fin (n + 2))) (i : Fin (n + 3)) :
    0 ≤ interpW t z i := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
  · exact mul_nonneg t.2.1 (z.nonneg 0)
  · exact mul_nonneg (sub_nonneg.2 t.2.2) (z.nonneg 0)
  · exact z.nonneg _

lemma interpW_sum (t : I) (z : StdSimplex ℝ (Fin (n + 2))) : ∑ i, interpW t z i = 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← sum_weights z, Fin.sum_univ_succ (f := z.weights)]
  simp only [interpW, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The interpolation point `(1 - t) δ₀ z + t δ₁ z ∈ Δⁿ⁺²`. -/
def interp (t : I) (z : StdSimplex ℝ (Fin (n + 2))) : StdSimplex ℝ (Fin (n + 3)) :=
  ofFun (interpW t z) (interpW_nonneg t z) (interpW_sum t z)

@[simp] lemma interp_weights (t : I) (z : StdSimplex ℝ (Fin (n + 2))) (i : Fin (n + 3)) :
    (interp t z).weights i = interpW t z i := rfl

lemma continuous_interp : Continuous fun p : I × StdSimplex ℝ (Fin (n + 2)) => interp p.1 p.2 := by
  refine continuous_into fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
  · change Continuous fun p : I × StdSimplex ℝ (Fin (n + 2)) => (p.1 : ℝ) * p.2.weights 0
    exact (continuous_subtype_val.comp continuous_fst).mul ((continuous_w 0).comp continuous_snd)
  · change Continuous fun p : I × StdSimplex ℝ (Fin (n + 2)) => (1 - (p.1 : ℝ)) * p.2.weights 0
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_w 0).comp continuous_snd)
  · change Continuous fun p : I × StdSimplex ℝ (Fin (n + 2)) => p.2.weights k.succ
    exact (continuous_w _).comp continuous_snd

lemma succAbove_one_succ (k : Fin (n + 1)) : (1 : Fin (n + 3)).succAbove k.succ = k.succ.succ := by
  rw [Fin.succAbove_of_le_castSucc]
  rw [Fin.le_def]
  simp

lemma succAbove_one_zero : (1 : Fin (n + 3)).succAbove 0 = 0 := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · rw [Fin.lt_def]; simp

lemma interp_zero (z : StdSimplex ℝ (Fin (n + 2))) :
    interp 0 z = StdSimplex.map (Fin.succAbove 0) z := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [interp_weights, interpW_zero, map_weights_self]
    simp
  · rw [interp_weights, show i.succ = (0 : Fin (n + 3)).succAbove i from
      (Fin.succAbove_zero_apply i).symm, map_weights_succAbove, Fin.succAbove_zero_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · change (1 - ((0 : I) : ℝ)) * z.weights 0 = z.weights 0
      simp
    · rfl

lemma interp_one (z : StdSimplex ℝ (Fin (n + 2))) :
    interp 1 z = StdSimplex.map (Fin.succAbove 1) z := by
  ext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
  · rw [interp_weights, interpW_zero, ← succAbove_one_zero, map_weights_succAbove]
    simp
  · rw [interp_weights, show (Fin.succ (0 : Fin (n + 2))) = 1 from rfl, interpW_one,
      map_weights_self]
    simp
  · rw [interp_weights, interpW_succ_succ, ← succAbove_one_succ, map_weights_succAbove]

lemma interp_eq_of_weights_zero {t t' : I} {z : StdSimplex ℝ (Fin (n + 2))}
    (hz : z.weights 0 = 0) : interp t z = interp t' z := by
  ext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i <;>
    simp [interpW, hz]

/-- `interp` identifies only `(t, z) ~ (t', z)` with `z₀ = 0`. -/
lemma interp_inj {t t' : I} {z z' : StdSimplex ℝ (Fin (n + 2))}
    (h : interp t z = interp t' z') : z = z' ∧ (t = t' ∨ z.weights 0 = 0) := by
  have hw : ∀ i, interpW t z i = interpW t' z' i := fun i => by
    rw [← interp_weights, ← interp_weights, h]
  have h0 := hw 0
  have h1 := hw 1
  rw [interpW_zero, interpW_zero] at h0
  rw [interpW_one, interpW_one] at h1
  have hz0 : z.weights 0 = z'.weights 0 := by linarith
  have hzz : z = z' := by
    ext i
    refine Fin.cases hz0 (fun k => ?_) i
    have := hw k.succ.succ
    rwa [interpW_succ_succ, interpW_succ_succ] at this
  refine ⟨hzz, ?_⟩
  by_cases hz : z.weights 0 = 0
  · exact Or.inr hz
  · left
    apply Subtype.ext
    rw [← hz0] at h0
    exact mul_right_cancel₀ hz h0

lemma interp_surjective (w : StdSimplex ℝ (Fin (n + 3))) :
    ∃ p : I × StdSimplex ℝ (Fin (n + 2)), interp p.1 p.2 = w := by
  set a := w.weights 0 + w.weights 1 with ha
  have hw0 := weights_nonneg' w 0
  have hw1 := weights_nonneg' w 1
  let zf : Fin (n + 2) → ℝ := Fin.cons a fun k : Fin (n + 1) => w.weights k.succ.succ
  have hz0 : ∀ i, 0 ≤ zf i := fun i =>
    Fin.cases (by simp only [zf, Fin.cons_zero]; positivity) (fun k => w.nonneg _) i
  have hz1 : ∑ i, zf i = 1 := by
    rw [← sum_weights w, Fin.sum_univ_succ, Fin.sum_univ_succ (f := w.weights),
      Fin.sum_univ_succ (f := fun i => w.weights i.succ)]
    simp only [zf, Fin.cons_zero, Fin.cons_succ, ha]
    rw [show (Fin.succ (0 : Fin (n + 2))) = 1 from rfl]
    ring
  let z := ofFun zf hz0 hz1
  by_cases ha0 : a = 0
  · have e0 : w.weights 0 = 0 := by linarith
    have e1 : w.weights 1 = 0 := by linarith
    refine ⟨(0, z), ?_⟩
    ext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
    · simp [interpW, e0]
    · simp only [interp_weights, interpW, Fin.cons_succ, Fin.cons_zero, ofFun_weights, z, zf,
        ha0, mul_zero]
      exact e1.symm
    · rfl
  · have hapos : 0 < a := lt_of_le_of_ne (by positivity) (Ne.symm ha0)
    let t : I := ⟨w.weights 0 / a, div_nonneg hw0 hapos.le,
      (div_le_one hapos).2 (by linarith)⟩
    refine ⟨(t, z), ?_⟩
    ext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
    · simp only [interp_weights, interpW, Fin.cons_zero, ofFun_weights, z, zf, t]
      field_simp
    · simp only [interp_weights, interpW, Fin.cons_succ, Fin.cons_zero, ofFun_weights, z, zf, t]
      rw [show (Fin.succ (0 : Fin (n + 2))) = 1 from rfl]
      field_simp
      ring
    · rfl

/-- `interp` as a continuous map. -/
def interpC : C(I × StdSimplex ℝ (Fin (n + 2)), StdSimplex ℝ (Fin (n + 3))) :=
  ⟨fun p => interp p.1 p.2, continuous_interp⟩

lemma isQuotientMap_interp : Topology.IsQuotientMap (interpC (n := n)) :=
  .of_surjective_continuous interp_surjective continuous_interp

/-! ### Simplicial ⇒ topological -/

variable {T : TopCat.{0}} {t₀ : T}

/-- A relating simplex sends every point with a vanishing coordinate `j ≥ 2` to `t₀`. -/
lemma cont_relStruct₀_eq_of_weights {f g : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)}
    (ρ : PtSimplex.RelStruct₀ f g) (w : StdSimplex ℝ (Fin (n + 3))) (j : Fin (n + 3))
    (hj : Fin.succ 0 < j) (hw : w.weights j = 0) : cont ρ.map w = t₀ := by
  obtain ⟨y, rfl⟩ := exists_map_succAbove_of_weights_eq_zero w j hw
  rw [cont_face j (ρ.δ_map_of_gt j hj), cont_const]

/-- **From a simplicial relation to a relative homotopy.** -/
def homotopyRelOfRelStruct₀' {f g : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)}
    (ρ : PtSimplex.RelStruct₀ f g) :
    (cont f.map).HomotopyRel (cont g.map) (boundarySet (n + 1)) where
  toFun p := cont ρ.map (interp p.1 p.2)
  continuous_toFun := (cont ρ.map).continuous.comp continuous_interp
  map_zero_left z := by
    change cont ρ.map (interp 0 z) = cont f.map z
    rw [interp_zero]
    exact cont_face 0 ρ.δ_castSucc_map z
  map_one_left z := by
    change cont ρ.map (interp 1 z) = cont g.map z
    rw [interp_one]
    exact cont_face 1 ρ.δ_succ_map z
  prop' t z hz := by
    change cont ρ.map (interp t z) = cont f.map z
    obtain ⟨i, hi⟩ := hz
    refine Fin.cases (motive := fun i => z.weights i = 0 → _) (fun h0 => ?_) (fun k hk => ?_) i hi
    · rw [interp_eq_of_weights_zero (t' := 0) h0, interp_zero]
      exact cont_face 0 ρ.δ_castSucc_map z
    · rw [cont_ptSimplex_of_mem_boundary f ⟨k.succ, hk⟩]
      refine cont_relStruct₀_eq_of_weights ρ _ k.succ.succ ?_ ?_
      · rw [Fin.lt_def]; simp
      · rw [interp_weights, interpW_succ_succ, hk]

/-! ### Topological ⇒ simplicial -/

variable {f g : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)}

lemma factorsThrough_interp (F : (cont f.map).HomotopyRel (cont g.map) (boundarySet (n + 1))) :
    Function.FactorsThrough F.toContinuousMap (interpC (n := n)) := by
  rintro ⟨t, z⟩ ⟨t', z'⟩ h
  obtain ⟨rfl, ht | hz⟩ := interp_inj h
  · subst ht; rfl
  · have hb : z ∈ boundarySet (n + 1) := ⟨0, hz⟩
    change F (t, z) = F (t', z)
    rw [F.eq_fst t hb, F.eq_fst t' hb]

/-- The `(n + 2)`-simplex obtained by descending a relative homotopy along `interp`. -/
def relContOfHomotopyRel' (F : (cont f.map).HomotopyRel (cont g.map) (boundarySet (n + 1))) :
    C(StdSimplex ℝ (Fin (n + 3)), T) :=
  isQuotientMap_interp.lift F.toContinuousMap (factorsThrough_interp F)

lemma relContOfHomotopyRel'_interp
    (F : (cont f.map).HomotopyRel (cont g.map) (boundarySet (n + 1))) (t : I)
    (z : StdSimplex ℝ (Fin (n + 2))) : relContOfHomotopyRel' F (interp t z) = F (t, z) :=
  congrFun (congrArg DFunLike.coe
    (isQuotientMap_interp.lift_comp F.toContinuousMap (factorsThrough_interp F))) (t, z)

lemma relContOfHomotopyRel'_of_weights
    (F : (cont f.map).HomotopyRel (cont g.map) (boundarySet (n + 1)))
    (w : StdSimplex ℝ (Fin (n + 3))) (j : Fin (n + 3)) (hj : Fin.succ 0 < j)
    (hw : w.weights j = 0) : relContOfHomotopyRel' F w = t₀ := by
  obtain ⟨⟨t, z⟩, rfl⟩ := interp_surjective w
  rw [relContOfHomotopyRel'_interp]
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (fun h : j' = 0 => by subst h; exact lt_irrefl _ hj)
  rw [interp_weights, interpW_succ_succ] at hw
  have hb : z ∈ boundarySet (n + 1) := ⟨k.succ, hw⟩
  rw [F.eq_fst t hb, cont_ptSimplex_of_mem_boundary f hb]

/-- **From a relative homotopy to a simplicial relation.** -/
def relStruct₀OfHomotopyRel' (F : (cont f.map).HomotopyRel (cont g.map) (boundarySet (n + 1))) :
    PtSimplex.RelStruct₀ f g where
  map := simplexOfCont (relContOfHomotopyRel' F)
  δ_castSucc_map := face_simplexOfCont _ _ _ fun z => by
    rw [Fin.castSucc_zero, ← interp_zero, relContOfHomotopyRel'_interp, F.apply_zero]
  δ_succ_map := face_simplexOfCont _ _ _ fun z => by
    rw [show Fin.succ (0 : Fin (n + 2)) = 1 from rfl, ← interp_one,
      relContOfHomotopyRel'_interp, F.apply_one]
  δ_map_of_lt j hj := absurd hj (by simp)
  δ_map_of_gt j hj := face_simplexOfCont _ _ _ fun z =>
    (relContOfHomotopyRel'_of_weights F _ j hj (map_weights_self _ _)).trans
      (cont_const t₀ z).symm

/-! ### The comparison -/

/-- **Equality of homotopy classes is relative homotopy.** Two pointed singular simplices of `T`
have the same class in `HomotopyClasses (Sing T) (n + 1) (pt t₀)` iff they are homotopic
relative to the boundary `∂Δⁿ⁺¹`. -/
theorem homotopyClasses_mk_eq_mk_iff :
    HomotopyClasses.mk f = HomotopyClasses.mk g ↔
      Nonempty ((cont f.map).HomotopyRel (cont g.map) (boundarySet (n + 1))) := by
  have key : ∀ a b : (toSSet.obj T).PtSimplex (n + 1) (pt t₀),
      Relation.EqvGen (fun f g => Nonempty (PtSimplex.RelStruct₀ f g)) a b →
      Nonempty ((cont a.map).HomotopyRel (cont b.map) (boundarySet (n + 1))) := by
    intro a b h
    induction h with
    | rel f g hfg =>
      obtain ⟨ρ⟩ := hfg
      exact ⟨homotopyRelOfRelStruct₀' ρ⟩
    | refl f => exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩
    | symm f g _ ih =>
      obtain ⟨F⟩ := ih
      exact ⟨F.symm⟩
    | trans f g h _ _ ih₁ ih₂ =>
      obtain ⟨F⟩ := ih₁
      obtain ⟨G⟩ := ih₂
      exact ⟨F.trans G⟩
  constructor
  · intro h
    exact key f g (Quot.eqvGen_exact h)
  · rintro ⟨F⟩
    exact Quot.sound ⟨relStruct₀OfHomotopyRel' F⟩

end SingularRelHomotopy

end NaturalCoherence
