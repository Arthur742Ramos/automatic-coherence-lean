import NaturalCoherence.SingularLoops

/-!
# Pointed singular simplices: simplicial versus topological relative null-homotopy

For a topological space `T`, a point `t₀ ∈ T` and a pointed singular simplex
`f : (Sing T).PtSimplex (n + 1) (pt t₀)` (a continuous map `Δⁿ⁺¹ → T` sending the boundary to
`t₀`), this file proves that the simplicial relation of `f` to the constant simplex is exactly a
topological null-homotopy of `f` relative to the boundary:

* `relStruct₀_const_iff_homotopyRel`:
  `Nonempty (PtSimplex.RelStruct₀ f const) ↔
    Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1)))`.
  Here `boundarySet k` is the set of points of the topological simplex with some barycentric
  coordinate equal to zero, and `HomotopyRel` is Mathlib's homotopy fixed on a set.
* `homotopyClasses_mk_eq_one_iff`: the class of `f` in `HomotopyClasses (Sing T) (n + 1) (pt t₀)`
  is the base point iff `f` is null-homotopic relative to the boundary.

The two directions:

* (simplicial ⇒ topological) the straight-line homotopy `(t, z) ↦ (1 - t) δ₀ z + t v₀` in
  `Δⁿ⁺²` (`prismPt`), composed with the relating `(n + 2)`-simplex;
* (topological ⇒ simplicial) the same map `(t, z) ↦ prismPt t z` is a continuous surjection from
  the compact space `I × Δⁿ⁺¹` onto the Hausdorff space `Δⁿ⁺²`, hence a quotient map; a homotopy
  that is constant at `t = 1` descends along it (Mathlib's `IsQuotientMap.lift`).

Nothing about spheres is used here; this is the comparison applied to spheres in
`ActualSpheres.lean`.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace SingularRelHomotopy

open Geometric Based IntervalExample CoveringLift SingularLoops

/-! ### Points of the topological simplex -/

/-- The point of the topological simplex with the given barycentric coordinates. -/
def ofFun {k : ℕ} (f : Fin k → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1) :
    StdSimplex ℝ (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := h0 i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa using h1

@[simp] lemma ofFun_weights {k : ℕ} (f : Fin k → ℝ) (h0 h1) (i : Fin k) :
    (ofFun f h0 h1).weights i = f i := rfl

lemma weights_nonneg' {k : ℕ} (w : StdSimplex ℝ (Fin k)) (i : Fin k) : 0 ≤ w.weights i :=
  w.nonneg i

lemma weights_le_one {k : ℕ} (w : StdSimplex ℝ (Fin k)) (i : Fin k) : w.weights i ≤ 1 := by
  rw [← sum_weights w]
  exact Finset.single_le_sum (fun j _ => w.nonneg j) (Finset.mem_univ i)

instance t2Space_stdSimplex {k : ℕ} : T2Space (StdSimplex ℝ (Fin k)) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).t2Space

lemma continuous_into {k : ℕ} {X : Type*} [TopologicalSpace X] {g : X → StdSimplex ℝ (Fin k)}
    (hg : ∀ i, Continuous fun x => (g x).weights i) : Continuous g := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous_iff]
  exact continuous_pi hg

/-- A point with a zero coordinate `j` lies on the face opposite to the vertex `j`. -/
lemma exists_map_succAbove_of_weights_eq_zero {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2)))
    (j : Fin (n + 2)) (hj : w.weights j = 0) :
    ∃ z : StdSimplex ℝ (Fin (n + 1)), StdSimplex.map j.succAbove z = w := by
  refine ⟨ofFun (fun k => w.weights (j.succAbove k)) (fun k => w.nonneg _) ?_, ?_⟩
  · have := sum_weights w
    rw [Fin.sum_univ_succAbove _ j, hj, zero_add] at this
    exact this
  · ext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rw [map_weights_self, hj]
    · rw [map_weights_succAbove]; rfl

/-! ### The boundary of the topological simplex -/

/-- The topological boundary `∂Δᵏ`: points with some barycentric coordinate equal to `0`. -/
def boundarySet (k : ℕ) : Set (StdSimplex ℝ (Fin (k + 1))) := {z | ∃ i, z.weights i = 0}

lemma map_mem_boundarySet {n : ℕ} (j : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex.map j.succAbove z ∈ boundarySet (n + 1) :=
  ⟨j, map_weights_self _ _⟩

variable {T : TopCat.{0}} {t₀ : T}

/-- A pointed singular simplex sends the topological boundary to the base point. -/
lemma cont_ptSimplex_of_mem_boundary {n : ℕ} (f : (toSSet.obj T).PtSimplex (n + 1) (pt t₀))
    {z : StdSimplex ℝ (Fin (n + 2))} (hz : z ∈ boundarySet (n + 1)) : cont f.map z = t₀ := by
  obtain ⟨j, hj⟩ := hz
  obtain ⟨y, rfl⟩ := exists_map_succAbove_of_weights_eq_zero z j hj
  change T.toSSetObjEquiv _ (yonedaEquiv f.map) _ = t₀
  rw [ptSimplex_face_apply, pt, Equiv.apply_symm_apply]

/-! ### The prism map `I × Δᵏ → Δᵏ⁺¹` -/

/-- The coordinates of `(1 - t) δ₀ z + t v₀`: `t` at the vertex `0` and `(1 - t) z_k` at `k + 1`. -/
def prismFun {k : ℕ} (t : I) (z : StdSimplex ℝ (Fin (k + 1))) : Fin (k + 2) → ℝ :=
  Fin.cons (t : ℝ) fun i => (1 - (t : ℝ)) * z.weights i

/-- The point `(1 - t) δ₀ z + t v₀` of `Δᵏ⁺¹`. -/
def prismPt {k : ℕ} (t : I) (z : StdSimplex ℝ (Fin (k + 1))) : StdSimplex ℝ (Fin (k + 2)) :=
  ofFun (prismFun t z)
    (fun i => Fin.cases t.2.1 (fun i => mul_nonneg (sub_nonneg.2 t.2.2) (z.nonneg i)) i)
    (by rw [Fin.sum_univ_succ]; simp [prismFun, ← Finset.mul_sum])

@[simp] lemma prismPt_weights_zero {k : ℕ} (t : I) (z : StdSimplex ℝ (Fin (k + 1))) :
    (prismPt t z).weights 0 = t := rfl

@[simp] lemma prismPt_weights_succ {k : ℕ} (t : I) (z : StdSimplex ℝ (Fin (k + 1)))
    (i : Fin (k + 1)) : (prismPt t z).weights i.succ = (1 - (t : ℝ)) * z.weights i := rfl

lemma continuous_prismPt {k : ℕ} :
    Continuous fun tz : I × StdSimplex ℝ (Fin (k + 1)) => prismPt tz.1 tz.2 := by
  refine continuous_into fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_subtype_val.comp continuous_fst
  · change Continuous fun tz : I × StdSimplex ℝ (Fin (k + 1)) => (1 - (tz.1 : ℝ)) * tz.2.weights i
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_w i).comp continuous_snd)

lemma prismPt_zero {k : ℕ} (z : StdSimplex ℝ (Fin (k + 1))) :
    prismPt 0 z = StdSimplex.map (Fin.succAbove 0) z := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [prismPt_weights_zero, map_weights_self]; rfl
  · rw [prismPt_weights_succ, ← Fin.succAbove_zero, map_weights_succAbove]; simp

lemma prismPt_one {k : ℕ} (z : StdSimplex ℝ (Fin (k + 1))) :
    prismPt 1 z = .single 0 := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [prismPt_weights_succ]; simp [Fin.succ_ne_zero]

lemma prismPt_injective {k : ℕ} {t t' : I} {z z' : StdSimplex ℝ (Fin (k + 1))}
    (h : prismPt t z = prismPt t' z') : t = t' ∧ (t = 1 ∨ z = z') := by
  have ht : t = t' := Subtype.ext (by
    have := congrArg (fun w => w.weights 0) h
    simpa using this)
  subst ht
  refine ⟨rfl, ?_⟩
  by_cases h1 : t = 1
  · exact Or.inl h1
  · right
    have hne : (1 - (t : ℝ)) ≠ 0 := by
      intro h'
      exact h1 (Subtype.ext (show (t : ℝ) = ((1 : I) : ℝ) by rw [Set.Icc.coe_one]; linarith))
    ext i
    have := congrArg (fun w => w.weights i.succ) h
    simp only [prismPt_weights_succ] at this
    exact mul_left_cancel₀ hne this

lemma prismPt_surjective {k : ℕ} (w : StdSimplex ℝ (Fin (k + 2))) :
    ∃ tz : I × StdSimplex ℝ (Fin (k + 1)), prismPt tz.1 tz.2 = w := by
  let t : I := ⟨w.weights 0, w.nonneg 0, weights_le_one w 0⟩
  have hsum := sum_weights w
  rw [Fin.sum_univ_succ] at hsum
  by_cases h1 : w.weights 0 = 1
  · refine ⟨(t, .single 0), ?_⟩
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rw [prismPt_weights_succ]
      change (1 - w.weights 0) * _ = _
      rw [h1, sub_self, zero_mul]
      have hz : ∑ i : Fin (k + 1), w.weights i.succ = 0 := by linarith
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => w.nonneg _)).1 hz i
        (Finset.mem_univ _)).symm
  · have hpos : 0 < 1 - w.weights 0 := sub_pos.2 (lt_of_le_of_ne (weights_le_one w 0) h1)
    let z : StdSimplex ℝ (Fin (k + 1)) :=
      ofFun (fun i => w.weights i.succ / (1 - w.weights 0))
        (fun i => div_nonneg (w.nonneg _) hpos.le)
        (by rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']; linarith)
    refine ⟨(t, z), ?_⟩
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rw [prismPt_weights_succ]
      change (1 - w.weights 0) * (w.weights i.succ / (1 - w.weights 0)) = _
      field_simp

/-- The prism map as a bundled continuous map. -/
def prismMap (k : ℕ) : C(I × StdSimplex ℝ (Fin (k + 1)), StdSimplex ℝ (Fin (k + 2))) :=
  ⟨fun tz => prismPt tz.1 tz.2, continuous_prismPt⟩

@[simp] lemma prismMap_apply {k : ℕ} (tz : I × StdSimplex ℝ (Fin (k + 1))) :
    prismMap k tz = prismPt tz.1 tz.2 := rfl

/-- The prism map is a quotient map (compact source, Hausdorff target). -/
lemma isQuotientMap_prismMap {k : ℕ} : Topology.IsQuotientMap (prismMap k) :=
  .of_surjective_continuous prismPt_surjective continuous_prismPt

/-! ### Simplicial ⇒ topological -/

/-- All faces but the `0`-th of a simplex relating `f` to the constant simplex are constant. -/
lemma RelStruct₀.face_const {Z : SSet.{0}} {n : ℕ} {x : Z _⦋0⦌} {f : Z.PtSimplex n x}
    (ρ : PtSimplex.RelStruct₀ f RelativeMorphism.const) (j : Fin (n + 2)) (hj : j ≠ 0) :
    stdSimplex.δ j ≫ ρ.map = const x := by
  by_cases h1 : j = 1
  · subst h1; exact ρ.δ_succ_map
  · refine ρ.δ_map_of_gt j ?_
    rw [Fin.lt_def]
    have h0' : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have h1' : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
    simp
    omega

/-- A relating simplex sends every point with a zero coordinate other than the `0`-th to `t₀`. -/
lemma cont_relStruct₀_of_weights {n : ℕ} {f : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)}
    (ρ : PtSimplex.RelStruct₀ f RelativeMorphism.const) (w : StdSimplex ℝ (Fin (n + 3)))
    (j : Fin (n + 3)) (hj : j ≠ 0) (hw : w.weights j = 0) : cont ρ.map w = t₀ := by
  obtain ⟨y, rfl⟩ := exists_map_succAbove_of_weights_eq_zero w j hw
  rw [cont_face j (RelStruct₀.face_const ρ j hj), cont_const]

/-- **From a simplicial relation to a relative null-homotopy.** -/
def homotopyRelOfRelStruct₀ {n : ℕ} {f : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)}
    (ρ : PtSimplex.RelStruct₀ f RelativeMorphism.const) :
    (cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1)) where
  toFun tz := cont ρ.map (prismPt tz.1 tz.2)
  continuous_toFun := (cont ρ.map).continuous.comp continuous_prismPt
  map_zero_left z := by
    change cont ρ.map (prismPt 0 z) = cont f.map z
    rw [prismPt_zero]
    exact cont_face 0 ρ.δ_castSucc_map z
  map_one_left z := by
    change cont ρ.map (prismPt 1 z) = t₀
    rw [prismPt_one]
    exact cont_relStruct₀_of_weights ρ _ 1 (by simp) (by simp)
  prop' t z hz := by
    change cont ρ.map (prismPt t z) = cont f.map z
    rw [cont_ptSimplex_of_mem_boundary f hz]
    obtain ⟨i, hi⟩ := hz
    exact cont_relStruct₀_of_weights ρ _ i.succ (Fin.succ_ne_zero _) (by simp [hi])

/-! ### Topological ⇒ simplicial -/

variable {n : ℕ} {f : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)}

lemma factorsThrough_prismMap
    (F : (cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) :
    Function.FactorsThrough F.toContinuousMap (prismMap (n + 1)) := by
  rintro ⟨t, z⟩ ⟨t', z'⟩ h
  obtain ⟨ht, h1 | hz⟩ := prismPt_injective h
  · simp only at ht h1
    subst ht h1
    change F (1, z) = F (1, z')
    rw [F.apply_one, F.apply_one]
    rfl
  · simp only at ht hz
    subst ht hz
    rfl

/-- The `(n + 2)`-simplex obtained by descending a relative null-homotopy along the prism map. -/
def relContOfHomotopyRel
    (F : (cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) :
    C(StdSimplex ℝ (Fin (n + 3)), T) :=
  isQuotientMap_prismMap.lift F.toContinuousMap (factorsThrough_prismMap F)

lemma relContOfHomotopyRel_prismPt
    (F : (cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) (t : I)
    (z : StdSimplex ℝ (Fin (n + 2))) : relContOfHomotopyRel F (prismPt t z) = F (t, z) :=
  congrFun (congrArg DFunLike.coe
    (isQuotientMap_prismMap.lift_comp F.toContinuousMap (factorsThrough_prismMap F))) (t, z)

lemma relContOfHomotopyRel_of_weights
    (F : (cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1)))
    (w : StdSimplex ℝ (Fin (n + 3))) (j : Fin (n + 3)) (hj : j ≠ 0) (hw : w.weights j = 0) :
    relContOfHomotopyRel F w = t₀ := by
  obtain ⟨⟨t, z⟩, rfl⟩ := prismPt_surjective w
  rw [relContOfHomotopyRel_prismPt]
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
  rw [prismPt_weights_succ, mul_eq_zero] at hw
  rcases hw with h1 | hz
  · have : t = 1 := Subtype.ext (show (t : ℝ) = ((1 : I) : ℝ) by
      rw [Set.Icc.coe_one]; simp at h1; linarith)
    subst this
    exact F.apply_one z
  · have hb : z ∈ boundarySet (n + 1) := ⟨i, hz⟩
    rw [F.eq_fst t hb, cont_ptSimplex_of_mem_boundary f hb]

/-- The simplex `Δ[n + 2] ⟶ Sing T` of a continuous map. -/
def simplexOfCont {k : ℕ} (g : C(StdSimplex ℝ (Fin (k + 1)), T)) : Δ[k] ⟶ toSSet.obj T :=
  SSet.yonedaEquiv.symm ((T.toSSetObjEquiv _).symm g)

lemma cont_simplexOfCont {k : ℕ} (g : C(StdSimplex ℝ (Fin (k + 1)), T)) :
    cont (simplexOfCont g) = g := by
  change T.toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((T.toSSetObjEquiv _).symm g))) = g
  simp

lemma face_simplexOfCont {k : ℕ} (g : C(StdSimplex ℝ (Fin (k + 2)), T)) (j : Fin (k + 2))
    (m : Δ[k] ⟶ toSSet.obj T) (h : ∀ z, g (StdSimplex.map j.succAbove z) = cont m z) :
    stdSimplex.δ j ≫ simplexOfCont g = m := by
  apply cont_injective
  intro z
  rw [← cont_face j rfl z, cont_simplexOfCont, h]

/-- **From a relative null-homotopy to a simplicial relation.** -/
def relStruct₀OfHomotopyRel
    (F : (cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) :
    PtSimplex.RelStruct₀ f RelativeMorphism.const where
  map := simplexOfCont (relContOfHomotopyRel F)
  δ_castSucc_map := face_simplexOfCont _ _ _ fun z => by
    rw [Fin.castSucc_zero, ← prismPt_zero, relContOfHomotopyRel_prismPt, F.apply_zero]
  δ_succ_map := face_simplexOfCont _ _ _ fun z =>
    (relContOfHomotopyRel_of_weights F _ _ (by simp) (map_weights_self _ _)).trans
      (cont_const t₀ z).symm
  δ_map_of_lt j hj := absurd hj (by simp)
  δ_map_of_gt j hj := face_simplexOfCont _ _ _ fun z =>
    (relContOfHomotopyRel_of_weights F _ _ (Fin.ne_zero_of_lt hj) (map_weights_self _ _)).trans
      (cont_const t₀ z).symm

/-! ### The comparison -/

/-- **Based relative homotopy comparison.** A pointed singular `(n + 1)`-simplex is simplicially
related to the constant simplex iff it is null-homotopic relative to `∂Δⁿ⁺¹`. -/
theorem relStruct₀_const_iff_homotopyRel :
    Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const) ↔
      Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) :=
  ⟨fun ⟨ρ⟩ => ⟨homotopyRelOfRelStruct₀ ρ⟩, fun ⟨F⟩ => ⟨relStruct₀OfHomotopyRel F⟩⟩

/-- **The class of a pointed singular simplex is trivial iff the simplex is null-homotopic
relative to the boundary.** -/
theorem homotopyClasses_mk_eq_one_iff :
    HomotopyClasses.mk f = (HomotopyClasses.one : HomotopyClasses (toSSet.obj T) (n + 1) (pt t₀)) ↔
      Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) := by
  rw [← relStruct₀_const_iff_homotopyRel]
  constructor
  · intro h
    exact (relStruct₀_const_iff_of_eqvGen (Quot.eqvGen_exact h)).2 ⟨PtSimplex.RelStruct.refl _ _⟩
  · intro h
    exact Quot.sound h

end SingularRelHomotopy

end NaturalCoherence
