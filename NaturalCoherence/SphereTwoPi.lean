import NaturalCoherence.SingularRelHomotopyEq
import NaturalCoherence.HopfBundle
import NaturalCoherence.CircleWinding
import NaturalCoherence.SphereLowHomotopy

/-!
# `π₂ (Sing S²) ≃ ℤ` as pointed sets, through the Hopf fibration

(`HomotopyClasses` carries no group law here: the equivalences below are bijections of pointed
sets, not group isomorphisms.)

`S² = Sph 1 ⊆ ℝ³`, `S³ = Sph 2 ⊆ ℝ⁴` and `Sing S² = TopCat.toSSet.obj (SphT 1)` as in
`ActualSpheres.lean`. Fix a frame `b` (an orthonormal basis of `ℝ³`) with base point `b 0`, and the
Hopf fibration `hopfS b : S³ → S²` of `HopfBundle.lean`, whose fibre over `b 0` is the circle
`C = {v₂ = v₃ = 0}`.

## The invariant

A pointed `2`-simplex `f` of `Sing S²` at `b 0` is a map `Δ² → S²` sending `∂Δ²` to `b 0`. It lifts
to `L : Δ² → S³` (`HopfBundle.exists_lift`, along the straight-line contraction of `Δ²` to its
vertex `0`), and `L` sends `∂Δ²` into `C`. The **degree** `deg b f` is the winding number of the
circle loop `s ↦ L (β s) ∈ C ≅ Circle`, where `β : I → ∂Δ²` runs around the boundary
`0 → 1 → 2 → 0` (`bdLoop`).

* `angle_loopC_eq_of_lift`: the angle does not depend on the lift (two lifts differ by a circle
  valued function on `Δ²`, whose boundary loop is null).
* `deg_eq_of_homotopyRel`: homotopic maps relative to `∂Δ²` have the same degree (lift the
  homotopy on `I × Δ²`; the boundary loops are freely homotopic in `C`).
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

set_option autoImplicit false

noncomputable section

namespace NaturalCoherence

namespace SphereTwoPi

open SphereQuotient SingularRelHomotopy SingularLoops IntervalExample HopfBundle CircleWinding
  ActualSpheres Geometric

/-- The topological `2`-simplex. -/
abbrev D2 := StdSimplex ℝ (Fin 3)

/-- The vertex `0`. -/
def v0 : D2 := .single 0

lemma v0_mem_boundary : v0 ∈ boundarySet 2 := ⟨1, by simp [v0, StdSimplex.single]⟩

/-! ### The contraction of `Δ²` to the vertex `0` -/

/-- The point `(1 - s) v₀ + s x`. -/
def ctr (s : I) (x : D2) : D2 :=
  ofFun (fun i => (1 - (s : ℝ)) * v0.weights i + s * x.weights i)
    (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (weights_nonneg' _ _))
      (mul_nonneg s.2.1 (weights_nonneg' _ _)))
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weights, sum_weights]
        ring)

lemma ctr_zero (x : D2) : ctr 0 x = v0 := by ext i; simp [ctr]

lemma ctr_one (x : D2) : ctr 1 x = x := by ext i; simp [ctr]

lemma ctr_v0 (s : I) : ctr s v0 = v0 := by ext i; simp [ctr]; ring

lemma continuous_ctr : Continuous fun p : I × D2 => ctr p.1 p.2 := by
  refine continuous_into fun i => ?_
  change Continuous fun p : I × D2 => (1 - (p.1 : ℝ)) * v0.weights i + p.1 * p.2.weights i
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
    ((continuous_subtype_val.comp continuous_fst).mul ((continuous_w i).comp continuous_snd))

/-- The contraction `I × Δ² → Δ²`. -/
def ctrC : C(I × D2, D2) := ⟨fun p => ctr p.1 p.2, continuous_ctr⟩

/-- The contraction of `I × Δ²` to `(0, v₀)`. -/
def ctrP : C(I × (I × D2), I × D2) :=
  ⟨fun p => (⟨(p.1 : ℝ) * p.2.1, unitInterval.mul_mem p.1.2 p.2.1.2⟩, ctr p.1 p.2.2),
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
      (continuous_ctr.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-! ### The boundary loop -/

/-- The edge `0 → 1`. -/
def e01 : Path v0 (.single 1) where
  toFun s := StdSimplex.map (Fin.succAbove 2) (seg s)
  continuous_toFun := (StdSimplex.continuous_map ℝ (Fin.succAbove (2 : Fin 3))).comp continuous_seg
  source' := by rw [seg_zero, StdSimplex.map_single]; rfl
  target' := by rw [seg_one, StdSimplex.map_single]; rfl

/-- The edge `1 → 2`. -/
def e12 : Path (.single 1 : D2) (.single 2) where
  toFun s := StdSimplex.map (Fin.succAbove 0) (seg s)
  continuous_toFun := (StdSimplex.continuous_map ℝ (Fin.succAbove (0 : Fin 3))).comp continuous_seg
  source' := by rw [seg_zero, StdSimplex.map_single]; rfl
  target' := by rw [seg_one, StdSimplex.map_single]; rfl

/-- The edge `2 → 0`. -/
def e20 : Path (.single 2 : D2) v0 where
  toFun s := StdSimplex.map (Fin.succAbove 1) (seg (σ s))
  continuous_toFun := (StdSimplex.continuous_map ℝ (Fin.succAbove (1 : Fin 3))).comp (continuous_seg.comp unitInterval.continuous_symm)
  source' := by rw [unitInterval.symm_zero, seg_one, StdSimplex.map_single]; rfl
  target' := by rw [unitInterval.symm_one, seg_zero, StdSimplex.map_single]; rfl

/-- **The boundary loop** `β` of `Δ²`, `0 → 1 → 2 → 0`. -/
def bdLoop : Path v0 v0 := e01.trans (e12.trans e20)

lemma e01_mem (s : I) : e01 s ∈ boundarySet 2 := map_mem_boundarySet _ _
lemma e12_mem (s : I) : e12 s ∈ boundarySet 2 := map_mem_boundarySet _ _
lemma e20_mem (s : I) : e20 s ∈ boundarySet 2 := map_mem_boundarySet _ _

lemma e1220_mem (s : I) : (e12.trans e20) s ∈ boundarySet 2 := by
  rw [Path.trans_apply]; split_ifs
  · exact e12_mem _
  · exact e20_mem _

lemma bdLoop_mem (s : I) : bdLoop s ∈ boundarySet 2 := by
  rw [bdLoop, Path.trans_apply]; split_ifs
  · exact e01_mem _
  · exact e1220_mem _

/-! ### Circle loops of lifts -/

lemma continuous_toCirc {X : Type*} [TopologicalSpace X] {F : X → E 2} (hF : Continuous F)
    (h : ∀ x, F x 0 ^ 2 + F x 1 ^ 2 = 1) : Continuous fun x => toCirc (F x) (h x) := by
  refine Continuous.subtype_mk ?_ _
  refine (Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_coord4 0).comp hF).prodMk ((continuous_coord4 1).comp hF))).congr fun x => ?_
  apply Complex.ext <;> simp

lemma toCirc_congr {v w : E 2} (h : v = w) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hw : w 0 ^ 2 + w 1 ^ 2 = 1) : toCirc v hv = toCirc w hw := by
  subst h; rfl

variable (b : OrthonormalBasis (Fin 3) ℝ (E 1))

/-- `L` sends the boundary of `Δ²` into the base fibre. -/
def IsFib (L : C(D2, Sph 2)) : Prop := ∀ x ∈ boundarySet 2, hopfS b (L x) = base b

/-- The circle coordinate of a lift at a boundary point. -/
def circAt {L : C(D2, Sph 2)} (hL : IsFib b L) (x : D2) (hx : x ∈ boundarySet 2) : Circle :=
  toCirc (L x) (fiber_norm b (hL x hx))

@[simp] lemma coe_circAt {L : C(D2, Sph 2)} (hL : IsFib b L) (x : D2) (hx : x ∈ boundarySet 2) :
    (circAt b hL x hx : ℂ) = ⟨(L x : E 2) 0, (L x : E 2) 1⟩ := rfl

/-- The circle path of a lift along a path in the boundary. -/
def edgeC {L : C(D2, Sph 2)} (hL : IsFib b L) (e : C(I, D2)) (he : ∀ s, e s ∈ boundarySet 2) :
    C(I, Circle) :=
  ⟨fun s => circAt b hL (e s) (he s),
    continuous_toCirc (continuous_subtype_val.comp (L.continuous.comp e.continuous)) _⟩

@[simp] lemma edgeC_apply {L : C(D2, Sph 2)} (hL : IsFib b L) (e : C(I, D2))
    (he : ∀ s, e s ∈ boundarySet 2) (s : I) : edgeC b hL e he s = circAt b hL (e s) (he s) := rfl

/-- **The boundary circle loop** of a lift. -/
def loopC {L : C(D2, Sph 2)} (hL : IsFib b L) : C(I, Circle) :=
  edgeC b hL bdLoop.toContinuousMap bdLoop_mem

lemma loopC_closed {L : C(D2, Sph 2)} (hL : IsFib b L) : loopC b hL 0 = loopC b hL 1 := by
  apply Circle.ext
  simp [loopC]

/-- The angle of the boundary loop is the sum of the angles along the three edges. -/
lemma angle_loopC {L : C(D2, Sph 2)} (hL : IsFib b L) :
    angle (loopC b hL) = angle (edgeC b hL e01.toContinuousMap e01_mem) +
      angle (edgeC b hL e12.toContinuousMap e12_mem) +
        angle (edgeC b hL e20.toContinuousMap e20_mem) := by
  have h1 : angle (loopC b hL) = angle (edgeC b hL e01.toContinuousMap e01_mem) +
      angle (edgeC b hL (e12.trans e20).toContinuousMap e1220_mem) := by
    refine angle_eq_add_of_trans _ _ _ (Circle.ext (by simp)) fun s => ?_
    rw [Path.trans_apply]
    split_ifs with hs
    · have hpt : bdLoop s = e01 ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ := by
        rw [bdLoop, Path.trans_apply, dite_eq_left hs]
      exact toCirc_congr (congrArg (fun x => ((L x : Sph 2) : E 2)) hpt)
        (fiber_norm b (hL _ (bdLoop_mem s))) (fiber_norm b (hL _ (e01_mem _)))
    · have hpt : bdLoop s = (e12.trans e20) ⟨2 * s - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩ := by
        rw [bdLoop, Path.trans_apply, dite_eq_right hs]
      exact toCirc_congr (congrArg (fun x => ((L x : Sph 2) : E 2)) hpt)
        (fiber_norm b (hL _ (bdLoop_mem s))) (fiber_norm b (hL _ (e1220_mem _)))
  have h2 : angle (edgeC b hL (e12.trans e20).toContinuousMap e1220_mem) =
      angle (edgeC b hL e12.toContinuousMap e12_mem) +
        angle (edgeC b hL e20.toContinuousMap e20_mem) := by
    refine angle_eq_add_of_trans _ _ _ (Circle.ext (by simp)) fun s => ?_
    rw [Path.trans_apply]
    split_ifs with hs
    · have hpt : (e12.trans e20) s =
          e12 ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ := by
        rw [Path.trans_apply, dite_eq_left hs]
      exact toCirc_congr (congrArg (fun x => ((L x : Sph 2) : E 2)) hpt)
        (fiber_norm b (hL _ (e1220_mem s))) (fiber_norm b (hL _ (e12_mem _)))
    · have hpt : (e12.trans e20) s = e20 ⟨2 * s - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩ := by
        rw [Path.trans_apply, dite_eq_right hs]
      exact toCirc_congr (congrArg (fun x => ((L x : Sph 2) : E 2)) hpt)
        (fiber_norm b (hL _ (e1220_mem s))) (fiber_norm b (hL _ (e20_mem _)))
  rw [h1, h2, add_assoc]

/-- A circle valued map on `Δ²` has a null boundary loop. -/
lemma angle_bd_eq_zero (u : C(D2, Circle)) :
    angle (u.comp bdLoop.toContinuousMap) = 0 := by
  let Γ : C(I × I, Circle) := ⟨fun p => u (ctr (σ p.1) (bdLoop p.2)),
    u.continuous.comp (continuous_ctr.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (bdLoop.continuous.comp continuous_snd)))⟩
  have h := angle_eq_zero_of_homotopy_const Γ (fun t => by simp [Γ]) (u v0)
    (fun s => by simp [Γ, ctr_zero])
  rw [← h]
  exact angle_congr fun s => by simp [Γ, ctr_one]

/-- **The angle of the boundary loop does not depend on the lift.** -/
theorem angle_loopC_eq_of_lift {L L' : C(D2, Sph 2)} (hL : IsFib b L) (hL' : IsFib b L')
    (h : ∀ x, hopfS b (L x) = hopfS b (L' x)) : angle (loopC b hL) = angle (loopC b hL') := by
  have hR : ∀ x, hopfR (L' x : E 2) = hopfR (L x) := fun x => by
    have := congrArg Subtype.val (h x)
    simp only [coe_hopfS, hopf] at this
    exact (b.repr.symm.injective this).symm
  have key := fun x => eq_phase_of_hopfR_eq (mem_sphere_zero_iff_norm.1 (L x).2)
    (mem_sphere_zero_iff_norm.1 (L' x).2) (hR x)
  have hmem : ∀ x, herm (L x : E 2) (L' x) ∈ Submonoid.unitSphere ℂ := fun x => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_def, (key x).2, Real.sqrt_one]
  let u : C(D2, Circle) := ⟨fun x => ⟨herm (L x) (L' x), hmem x⟩,
    (continuous_herm.comp ((continuous_subtype_val.comp L.continuous).prodMk
      (continuous_subtype_val.comp L'.continuous))).subtype_mk hmem⟩
  have hu : ∀ x, (u x : ℂ) = herm (L x) (L' x) := fun _ => rfl
  have hprod : loopC b hL' = pmul (u.comp bdLoop.toContinuousMap) (loopC b hL) := by
    ext1 s
    apply Circle.ext
    have k := (key (bdLoop.toContinuousMap s)).1
    have k0 := congrArg (fun v : E 2 => v 0) k
    have k1 := congrArg (fun v : E 2 => v 1) k
    simp only [phase, mk4_0, mk4_1] at k0 k1
    apply Complex.ext
    · simp only [loopC, edgeC_apply, coe_circAt, pmul_apply, Circle.coe_mul,
        ContinuousMap.comp_apply, hu, Complex.mul_re]
      exact k0
    · simp only [loopC, edgeC_apply, coe_circAt, pmul_apply, Circle.coe_mul,
        ContinuousMap.comp_apply, hu, Complex.mul_im]
      rw [k1]
  rw [hprod, angle_pmul, angle_bd_eq_zero, zero_add]

/-! ### The degree of a pointed `2`-simplex of `Sing S²` -/

variable {b}

/-- Pointed `2`-simplices of `Sing S²` at the base point of the frame. -/
abbrev Pt2 (b : OrthonormalBasis (Fin 3) ℝ (E 1)) :=
  (toSSet.obj (SphT 1)).PtSimplex 2 (pt (base b))

lemma cont_bd (f : Pt2 b) {x : D2} (hx : x ∈ boundarySet 2) : cont f.map x = base b :=
  cont_ptSimplex_of_mem_boundary f hx

lemma isFib_of_lift (f : Pt2 b) {L : C(D2, Sph 2)} (hL : ∀ x, hopfS b (L x) = cont f.map x) :
    IsFib b L := fun x hx => (hL x).trans (cont_bd f hx)

lemma exists_lift_simplex (f : Pt2 b) :
    ∃ L : C(D2, Sph 2), (∀ x, hopfS b (L x) = cont f.map x) ∧ L v0 = e4S :=
  exists_lift b ctrC v0 ctr_zero ctr_one ctr_v0 (cont f.map) e4S
    (by rw [hopfS_e4S]; exact (cont_bd f v0_mem_boundary).symm)

/-- A chosen lift of a pointed `2`-simplex through the Hopf fibration. -/
def liftOf (f : Pt2 b) : C(D2, Sph 2) := (exists_lift_simplex f).choose

lemma liftOf_spec (f : Pt2 b) (x : D2) : hopfS b (liftOf f x) = cont f.map x :=
  (exists_lift_simplex f).choose_spec.1 x

/-- **The degree** of a pointed `2`-simplex of `Sing S²`: the winding number of the boundary
loop of a lift through the Hopf fibration. -/
def deg (f : Pt2 b) : ℤ := wind (loopC b (isFib_of_lift f (liftOf_spec f)))

lemma angle_eq_of_lift (f : Pt2 b) {L : C(D2, Sph 2)} (hL : ∀ x, hopfS b (L x) = cont f.map x) :
    angle (loopC b (isFib_of_lift f hL)) = angle (loopC b (isFib_of_lift f (liftOf_spec f))) :=
  angle_loopC_eq_of_lift b _ _ fun x => (hL x).trans (liftOf_spec f x).symm

/-- The degree can be computed from **any** lift. -/
lemma deg_eq_of_lift (f : Pt2 b) {L : C(D2, Sph 2)} (hL : ∀ x, hopfS b (L x) = cont f.map x) :
    deg f = wind (loopC b (isFib_of_lift f hL)) := by
  rw [deg, wind, wind, angle_eq_of_lift f hL]

lemma angle_eq_deg (f : Pt2 b) {L : C(D2, Sph 2)} (hL : ∀ x, hopfS b (L x) = cont f.map x) :
    angle (loopC b (isFib_of_lift f hL)) = deg f * (2 * Real.pi) := by
  rw [deg_eq_of_lift f hL]
  exact angle_eq_wind (loopC_closed b _)

/-- **Homotopy invariance**: maps homotopic relative to `∂Δ²` have the same degree. -/
theorem deg_eq_of_homotopyRel {f g : Pt2 b}
    (F : (cont f.map).HomotopyRel (cont g.map) (boundarySet 2)) : deg f = deg g := by
  have hF : ∀ t x, x ∈ boundarySet 2 → F (t, x) = base b := fun t x hx =>
    (F.eq_fst t hx).trans (cont_bd f hx)
  obtain ⟨H, hH, -⟩ := exists_lift b ctrP ((0 : I), v0)
    (fun p => Prod.ext (Subtype.ext (by simp [ctrP])) (ctr_zero _))
    (fun p => Prod.ext (Subtype.ext (by simp [ctrP])) (ctr_one _))
    (fun s => Prod.ext (Subtype.ext (by simp [ctrP])) (ctr_v0 _))
    F.toContinuousMap e4S
    (by rw [hopfS_e4S]; exact (hF 0 v0 v0_mem_boundary).symm)
  let L0 : C(D2, Sph 2) := H.comp ⟨fun x => ((0 : I), x), by fun_prop⟩
  let L1 : C(D2, Sph 2) := H.comp ⟨fun x => ((1 : I), x), by fun_prop⟩
  have hL0 : ∀ x, hopfS b (L0 x) = cont f.map x := fun x => (hH (0, x)).trans (F.apply_zero x)
  have hL1 : ∀ x, hopfS b (L1 x) = cont g.map x := fun x => (hH (1, x)).trans (F.apply_one x)
  have hfib : ∀ p : I × I, hopfS b (H (p.1, bdLoop p.2)) = base b := fun p =>
    (hH _).trans (hF _ _ (bdLoop_mem _))
  let Γ : C(I × I, Circle) := ⟨fun p => toCirc (H (p.1, bdLoop p.2)) (fiber_norm b (hfib p)),
    continuous_toCirc (continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (bdLoop.continuous.comp continuous_snd)))) _⟩
  have hΓ := angle_eq_of_homotopy Γ (fun t => Circle.ext (by simp [Γ]))
  have e0 : angle (slice Γ 0) = angle (loopC b (isFib_of_lift f hL0)) :=
    angle_congr fun s => Circle.ext (by simp [Γ, loopC, L0])
  have e1 : angle (slice Γ 1) = angle (loopC b (isFib_of_lift g hL1)) :=
    angle_congr fun s => Circle.ext (by simp [Γ, loopC, L1])
  rw [deg_eq_of_lift f hL0, deg_eq_of_lift g hL1, wind, wind, ← e0, ← e1, hΓ]

/-- The degree is constant on homotopy classes. -/
theorem deg_eq_of_mk_eq {f g : Pt2 b} (h : HomotopyClasses.mk f = HomotopyClasses.mk g) :
    deg f = deg g := by
  obtain ⟨F⟩ := homotopyClasses_mk_eq_mk_iff.1 h
  exact deg_eq_of_homotopyRel F

variable (b) in
/-- **The degree map** `π₂ (Sing S², b 0) → ℤ`. -/
def degClass : HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt (base b)) → ℤ :=
  Quot.lift deg fun _ _ h => deg_eq_of_mk_eq (Quot.sound h)

@[simp] lemma degClass_mk (f : Pt2 b) : degClass b (HomotopyClasses.mk f) = deg f := rfl

/-! ### Surjectivity of the degree -/

lemma cont_ptOfCont {T : TopCat.{0}} {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 2)), T)) (e : T)
    (hs : ∀ (j : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))), s (StdSimplex.map j.succAbove z) = e) :
    cont (CoveringLift.ptOfCont s e hs).map = s := by
  change T.toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((T.toSSetObjEquiv _).symm s))) = s
  simp

/-- The point `(cos θ, sin θ, 0, 0)` of the base fibre. -/
def fibPt (θ : ℝ) : Sph 2 := ⟨mk4 (Real.cos θ) (Real.sin θ) 0 0, by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_N4]; simp [N4]⟩

lemma continuous_fibPt : Continuous fibPt :=
  (continuous_mk4 Real.continuous_cos Real.continuous_sin continuous_const continuous_const).subtype_mk _

lemma fibPt_zero : fibPt 0 = e4S := Subtype.ext (by simp [fibPt, e4S, e4])

lemma hopfS_fibPt (θ : ℝ) : hopfS b (fibPt θ) = base b :=
  (mem_fiber_iff b _).2 ⟨rfl, rfl⟩

/-- The loop winding `n` times around the base fibre. -/
def fibLoop (n : ℤ) : Path e4S e4S where
  toFun s := fibPt (n * (2 * Real.pi) * s)
  continuous_toFun := continuous_fibPt.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp [fibPt_zero]
  target' := by
    rw [← fibPt_zero]
    apply Subtype.ext
    simp only [fibPt, Set.Icc.coe_one, mul_one, Real.cos_zero, Real.sin_zero]
    rw [Real.cos_int_mul_two_pi, show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_int_mul_pi]

/-- **Every integer is a degree.** The loop of winding `n` in the fibre over `b 0` bounds a
singular triangle `S` of `S³` (because `π₁ (Sing S³)` is trivial, `nonempty_relStruct₀_of_lt`),
and `hopf ∘ S` is a pointed `2`-simplex of `Sing S²` of degree `n`, with lift `S`. -/
theorem exists_deg_eq (n : ℤ) : ∃ f : Pt2 b, deg f = n := by
  obtain ⟨ρ⟩ := nonempty_relStruct₀_of_lt (k := 0) (n := 2) (by norm_num) e4S (ofLoop (fibLoop n))
  let S : C(D2, Sph 2) := cont ρ.map
  have h0 : ∀ z, S (StdSimplex.map (Fin.succAbove 0) z) = fibLoop n (StdSimplex.homeomorphI z) :=
    fun z => by rw [cont_face (0 : Fin 3) ρ.δ_castSucc_map, cont_ofLoop]
  have h1 : ∀ z, S (StdSimplex.map (Fin.succAbove 1) z) = e4S := fun z => by
    rw [cont_face (1 : Fin 3) ρ.δ_succ_map]; exact cont_const (T := SphT 2) e4S z
  have h2 : ∀ z, S (StdSimplex.map (Fin.succAbove 2) z) = e4S := fun z => by
    rw [cont_face (2 : Fin 3) (ρ.δ_map_of_gt 2 (by decide))]; exact cont_const (T := SphT 2) e4S z
  let fS : C(D2, SphT 1) := (hopfS b).comp S
  have hfS : ∀ (j : Fin 3) (z : StdSimplex ℝ (Fin 2)), fS (StdSimplex.map j.succAbove z) = base b := by
    intro j z
    change hopfS b (S _) = base b
    fin_cases j
    · exact (congrArg (hopfS b) (h0 z)).trans (hopfS_fibPt (b := b) _)
    · exact (congrArg (hopfS b) (h1 z)).trans (hopfS_e4S b)
    · exact (congrArg (hopfS b) (h2 z)).trans (hopfS_e4S b)
  let f : Pt2 b := CoveringLift.ptOfCont (E := SphT 1) (n := 1) fS (base b) hfS
  have hL : ∀ x, hopfS b (S x) = cont f.map x := fun x => by
    rw [cont_ptOfCont]; rfl
  refine ⟨f, ?_⟩
  rw [deg_eq_of_lift f hL]
  apply wind_eq_of_angle_eq
  rw [angle_loopC]
  have a01 : angle (edgeC b (isFib_of_lift f hL) e01.toContinuousMap e01_mem) = 0 := by
    rw [angle_congr (γ' := ContinuousMap.const I 1) fun s => ?_, angle_const]
    apply Circle.ext
    have : S (e01 s) = e4S := h2 _
    simp [this, e4S, e4]
    rfl
  have a20 : angle (edgeC b (isFib_of_lift f hL) e20.toContinuousMap e20_mem) = 0 := by
    rw [angle_congr (γ' := ContinuousMap.const I 1) fun s => ?_, angle_const]
    apply Circle.ext
    have : S (e20 s) = e4S := h1 _
    simp [this, e4S, e4]
    rfl
  have a12 : angle (edgeC b (isFib_of_lift f hL) e12.toContinuousMap e12_mem) = n * (2 * Real.pi) := by
    rw [angle_congr (γ' := expAffine 0 (n * (2 * Real.pi))) fun s => ?_, angle_expAffine]
    apply Circle.ext
    have : S (e12 s) = fibPt (n * (2 * Real.pi) * s) := by
      rw [show e12 s = StdSimplex.map (Fin.succAbove 0) (seg s) from rfl, h0, seg,
        Homeomorph.apply_symm_apply]
      rfl
    simp only [edgeC_apply, coe_circAt, Path.coe_toContinuousMap, this, expAffine,
      ContinuousMap.coe_mk, zero_add, Circle.coe_exp]
    apply Complex.ext
    · simp only [fibPt, mk4_0, Complex.exp_ofReal_mul_I_re]
    · simp only [fibPt, mk4_1, Complex.exp_ofReal_mul_I_im]
  rw [a01, a20, a12]; ring

theorem degClass_surjective : Function.Surjective (degClass b) := fun n => by
  obtain ⟨f, hf⟩ := exists_deg_eq (b := b) n
  exact ⟨HomotopyClasses.mk f, hf⟩

/-! ### Injectivity of the degree -/

lemma isClosed_boundarySet : IsClosed (boundarySet 2) := by
  have : boundarySet 2 = ⋃ (i : Fin 3), ({x | x.weights i = 0} : Set D2) := by
    ext x; simp [boundarySet]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_w i) continuous_const

lemma e01_weights (s : I) :
    (e01 s).weights 0 = 1 - s ∧ (e01 s).weights 1 = s ∧ (e01 s).weights 2 = 0 := by
  refine ⟨?_, ?_, map_weights_self (2 : Fin 3) (seg s)⟩
  · have := map_weights_succAbove (2 : Fin 3) (seg s) 0
    rw [seg_weights_zero] at this; exact this
  · have := map_weights_succAbove (2 : Fin 3) (seg s) 1
    rw [seg_weights_one] at this; exact this

lemma e12_weights (s : I) :
    (e12 s).weights 0 = 0 ∧ (e12 s).weights 1 = 1 - s ∧ (e12 s).weights 2 = s := by
  refine ⟨map_weights_self (0 : Fin 3) (seg s), ?_, ?_⟩
  · have := map_weights_succAbove (0 : Fin 3) (seg s) 0
    rw [seg_weights_zero] at this; exact this
  · have := map_weights_succAbove (0 : Fin 3) (seg s) 1
    rw [seg_weights_one] at this; exact this

lemma e20_weights (s : I) :
    (e20 s).weights 0 = s ∧ (e20 s).weights 1 = 0 ∧ (e20 s).weights 2 = 1 - s := by
  refine ⟨?_, map_weights_self (1 : Fin 3) (seg (σ s)), ?_⟩
  · have := map_weights_succAbove (1 : Fin 3) (seg (σ s)) 0
    rw [seg_weights_zero, unitInterval.coe_symm_eq] at this
    exact this.trans (by ring)
  · have := map_weights_succAbove (1 : Fin 3) (seg (σ s)) 1
    rw [seg_weights_one, unitInterval.coe_symm_eq] at this; exact this

lemma weights_sum3 (x : D2) : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  have := sum_weights x
  rwa [Fin.sum_univ_three] at this

/-- The clamp `ℝ → I`. -/
abbrev P (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

lemma coe_P_of_weights (x : D2) (i : Fin 3) : (P (x.weights i) : ℝ) = x.weights i := by
  have h0 := weights_nonneg' x 0
  have h1 := weights_nonneg' x 1
  have h2 := weights_nonneg' x 2
  have := weights_sum3 x
  have hle : x.weights i ≤ 1 := by fin_cases i <;> simp
  rw [Set.coe_projIcc, min_eq_right hle, max_eq_right (weights_nonneg' x i)]

lemma eq_e01 {x : D2} (h : x.weights 2 = 0) : x = e01 (P (x.weights 1)) := by
  obtain ⟨a, c, d⟩ := e01_weights (P (x.weights 1))
  have := weights_sum3 x
  have hP := coe_P_of_weights x 1
  ext i; fin_cases i
  · show x.weights 0 = (e01 (P (x.weights 1))).weights 0; rw [a, hP]; linarith
  · show x.weights 1 = (e01 (P (x.weights 1))).weights 1; rw [c, hP]
  · show x.weights 2 = (e01 (P (x.weights 1))).weights 2; rw [d, h]

lemma eq_e12 {x : D2} (h : x.weights 0 = 0) : x = e12 (P (x.weights 2)) := by
  obtain ⟨a, c, d⟩ := e12_weights (P (x.weights 2))
  have := weights_sum3 x
  have hP := coe_P_of_weights x 2
  ext i; fin_cases i
  · show x.weights 0 = (e12 (P (x.weights 2))).weights 0; rw [a, h]
  · show x.weights 1 = (e12 (P (x.weights 2))).weights 1; rw [c, hP]; linarith
  · show x.weights 2 = (e12 (P (x.weights 2))).weights 2; rw [d, hP]

lemma eq_e20 {x : D2} (h : x.weights 1 = 0) : x = e20 (P (x.weights 0)) := by
  obtain ⟨a, c, d⟩ := e20_weights (P (x.weights 0))
  have := weights_sum3 x
  have hP := coe_P_of_weights x 0
  ext i; fin_cases i
  · show x.weights 0 = (e20 (P (x.weights 0))).weights 0; rw [a, hP]
  · show x.weights 1 = (e20 (P (x.weights 0))).weights 1; rw [c, h]
  · show x.weights 2 = (e20 (P (x.weights 0))).weights 2; rw [d, hP]; linarith

lemma exists_lift_from (γ : C(I, Circle)) (a : ℝ) (ha : Circle.exp a = γ 0) :
    ∃ θ : C(I, ℝ), IsLift γ θ ∧ θ 0 = a := by
  obtain ⟨Γ, hΓ, h0⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ a ha.symm
  exact ⟨Γ, fun s => congrFun hΓ s, h0⟩

lemma circAt_congr {L : C(D2, Sph 2)} (hL : IsFib b L) {x y : D2} (h : x = y)
    (hx : x ∈ boundarySet 2) (hy : y ∈ boundarySet 2) : circAt b hL x hx = circAt b hL y hy := by
  subst h; rfl

variable (b) in
/-- **Relative phase extension.** Two lifts whose boundary loops have the same angle differ on
`∂Δ²` by a circle valued function which extends over `Δ²` (as `exp ∘ Ψ`). The extension is built
from real lifts along the three edges (glued at the vertices because the total angle is `0`) and
the Tietze extension theorem. -/
theorem exists_phase {L L' : C(D2, Sph 2)} (hL : IsFib b L) (hL' : IsFib b L')
    (h : angle (loopC b hL) = angle (loopC b hL')) :
    ∃ Ψ : C(D2, ℝ), ∀ x (hx : x ∈ boundarySet 2),
      Circle.exp (Ψ x) * circAt b hL' x hx = circAt b hL x hx := by
  let γ := fun (e : C(I, D2)) (he : ∀ s, e s ∈ boundarySet 2) =>
    pmul (edgeC b hL e he) (pinv (edgeC b hL' e he))
  have hγ : ∀ e he s, γ e he s = circAt b hL (e s) (he s) * (circAt b hL' (e s) (he s))⁻¹ :=
    fun _ _ _ => rfl
  let γ1 := γ e01.toContinuousMap e01_mem
  let γ2 := γ e12.toContinuousMap e12_mem
  let γ3 := γ e20.toContinuousMap e20_mem
  obtain ⟨θ1, h1, h10⟩ := exists_lift_from γ1 (Complex.arg (γ1 0)) (Circle.exp_arg _)
  obtain ⟨θ2, h2, h20⟩ := exists_lift_from γ2 (θ1 1) (by
    rw [h1 1, hγ, hγ]
    congr 1
    · exact circAt_congr _ (by simp) _ _
    · congr 1; exact circAt_congr _ (by simp) _ _)
  obtain ⟨θ3, h3, h30⟩ := exists_lift_from γ3 (θ2 1) (by
    rw [h2 1, hγ, hγ]
    congr 1
    · exact circAt_congr _ (by simp) _ _
    · congr 1; exact circAt_congr _ (by simp) _ _)
  have hsum : angle γ1 + angle γ2 + angle γ3 = 0 := by
    simp only [γ1, γ2, γ3, γ, angle_pmul, angle_pinv]
    have := angle_loopC b hL
    have := angle_loopC b hL'
    linarith
  have h31 : θ3 1 = θ1 0 := by
    rw [angle_eq h1, angle_eq h2, angle_eq h3, h20, h30] at hsum
    linarith
  -- the boundary function
  let F1 : D2 → ℝ := fun x => θ1 (P (x.weights 1))
  let F2 : D2 → ℝ := fun x => θ2 (P (x.weights 2))
  let F3 : D2 → ℝ := fun x => θ3 (P (x.weights 0))
  have cP : ∀ i : Fin 3, Continuous fun x : D2 => P (x.weights i) := fun i =>
    continuous_projIcc.comp (continuous_w i)
  have cF1 : Continuous F1 := θ1.continuous.comp (cP 1)
  have cF2 : Continuous F2 := θ2.continuous.comp (cP 2)
  have cF3 : Continuous F3 := θ3.continuous.comp (cP 0)
  let φ : D2 → ℝ := fun x =>
    if x.weights 2 = 0 then F1 x else if x.weights 0 = 0 then F2 x else F3 x
  have P0 : P 0 = 0 := by simp [P]
  have P1 : P 1 = 1 := by simp [P]
  have hA2 : ContinuousOn φ {x | x.weights 2 = 0} :=
    cF1.continuousOn.congr fun x hx => ite_eq_left hx
  have hA0 : ContinuousOn φ {x | x.weights 0 = 0} := by
    refine cF2.continuousOn.congr fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    by_cases h2 : x.weights 2 = 0
    · have : x.weights 1 = 1 := by linarith [weights_sum3 x]
      simp only [φ, F1, F2, ite_eq_left h2, this, h2, P0, P1, ← h20]
    · simp only [φ, ite_eq_right h2, ite_eq_left hx]
  have hA1 : ContinuousOn φ {x | x.weights 1 = 0} := by
    refine cF3.continuousOn.congr fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    by_cases h2 : x.weights 2 = 0
    · have : x.weights 0 = 1 := by linarith [weights_sum3 x]
      simp only [φ, F1, F3, ite_eq_left h2, this, hx, P0, P1, h31, h10]
    · by_cases h0 : x.weights 0 = 0
      · have : x.weights 2 = 1 := by linarith [weights_sum3 x]
        show φ x = F3 x
        simp only [φ]
        rw [ite_eq_right h2, ite_eq_left h0]
        simp only [F2, F3, this, h0, P0, P1, h30]
      · simp only [φ, ite_eq_right h2, ite_eq_right h0]
  have hB : boundarySet 2 = ({x | x.weights 2 = 0} ∪ {x | x.weights 0 = 0}) ∪ {x | x.weights 1 = 0} := by
    ext x
    simp only [boundarySet, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
      · exact Or.inl (Or.inl hi)
    · rintro ((hi | hi) | hi) <;> exact ⟨_, hi⟩
  have hcl : ∀ i : Fin 3, IsClosed ({x | x.weights i = 0} : Set D2) := fun i =>
    isClosed_eq (continuous_w i) continuous_const
  have hφ : ContinuousOn φ (boundarySet 2) := by
    rw [hB]
    exact ((hA2.union_of_isClosed hA0 (hcl 2) (hcl 0)).union_of_isClosed hA1
      ((hcl 2).union (hcl 0)) (hcl 1))
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq isClosed_boundarySet
    ⟨fun x : boundarySet 2 => φ x, hφ.domRestrict⟩
  refine ⟨Ψ, fun x hx => ?_⟩
  have hΨx : Ψ x = φ x := DFunLike.congr_fun hΨ ⟨x, hx⟩
  rw [hΨx]
  by_cases hw2 : x.weights 2 = 0
  · have hx' := eq_e01 hw2
    simp only [φ, F1, ite_eq_left hw2]
    rw [h1, hγ, circAt_congr hL hx' hx (e01_mem _), circAt_congr hL' hx' hx (e01_mem _)]
    exact inv_mul_cancel_right _ _
  · by_cases hw0 : x.weights 0 = 0
    · have hx' := eq_e12 hw0
      simp only [φ, F2, ite_eq_right hw2, ite_eq_left hw0]
      rw [h2, hγ, circAt_congr hL hx' hx (e12_mem _), circAt_congr hL' hx' hx (e12_mem _)]
      exact inv_mul_cancel_right _ _
    · have h1' : x.weights 1 = 0 := by
        obtain ⟨i, hi⟩ := hx
        fin_cases i
        · exact absurd hi hw0
        · exact hi
        · exact absurd hi hw2
      have hx' := eq_e20 h1'
      simp only [φ, F3, ite_eq_right hw2, ite_eq_right hw0]
      rw [h3, hγ, circAt_congr hL hx' hx (e20_mem _), circAt_congr hL' hx' hx (e20_mem _)]
      exact inv_mul_cancel_right _ _

lemma mem_sph_phase (l : Circle) (v : Sph 2) : phase l (v : E 2) ∈ Sph 2 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_N4, N4_phase, Circle.normSq_coe, one_mul,
    ← norm_eq_one_iff_N4]
  exact mem_sphere_zero_iff_norm.1 v.2

lemma mem_sph_suMul (v w : Sph 2) : suMul (v : E 2) w ∈ Sph 2 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_N4, N4_suMul,
    N4_eq_one (mem_sphere_zero_iff_norm.1 v.2), N4_eq_one (mem_sphere_zero_iff_norm.1 w.2), one_mul]

lemma mem_sph_suMulStar (v w : Sph 2) : suMulStar (v : E 2) w ∈ Sph 2 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_N4, N4_suMulStar,
    N4_eq_one (mem_sphere_zero_iff_norm.1 v.2), N4_eq_one (mem_sphere_zero_iff_norm.1 w.2), one_mul]

lemma hopfS_phase (l : Circle) (v : Sph 2) :
    hopfS b ⟨phase l (v : E 2), mem_sph_phase l v⟩ = hopfS b v := by
  apply Subtype.ext
  simp only [coe_hopfS, hopf, hopfR_phase, Circle.normSq_coe, one_smul]

lemma suMul_e4 (v : E 2) : suMul v e4 = v := by
  rw [e4, suMul_fiber, show (⟨1, 0⟩ : ℂ) = 1 from rfl, phase_one]

/-- **Injectivity, topological form.** Two pointed `2`-simplices of `Sing S²` of the same degree
are homotopic relative to `∂Δ²`. Proof: correct the lift of `g` by the extended relative phase
(`exists_phase`) so that it agrees with the lift `L_f` of `f` on `∂Δ²`; then
`k = L_f⁻¹ · L_g' : Δ² → S³ = SU(2)` is `1` on `∂Δ²`, hence null-homotopic rel `∂Δ²`
(`SphereApprox.nullHomotopyRel_of_finrank_lt`, as `dim Δ² = 2 < 3`); finally
`H t = hopf (L_f · K t)` runs from `g` to `f` and is constant on `∂Δ²`. -/
theorem homotopyRel_of_deg_eq {f g : Pt2 b} (h : deg f = deg g) :
    Nonempty ((cont g.map).HomotopyRel (cont f.map) (boundarySet 2)) := by
  have hLf := isFib_of_lift f (liftOf_spec f)
  have hLg := isFib_of_lift g (liftOf_spec g)
  have hang : angle (loopC b hLf) = angle (loopC b hLg) := by
    rw [angle_eq_deg f (liftOf_spec f), angle_eq_deg g (liftOf_spec g), h]
  obtain ⟨Ψ, hΨ⟩ := exists_phase b hLf hLg hang
  set Lf := liftOf f
  set Lg := liftOf g
  have cu : Continuous fun x => ((Circle.exp (Ψ x) : Circle) : ℂ) := by fun_prop
  let Lg' : C(D2, Sph 2) := ⟨fun x => ⟨phase (Circle.exp (Ψ x)) (Lg x : E 2), mem_sph_phase _ _⟩,
    (continuous_phase.comp (cu.prodMk (continuous_subtype_val.comp Lg.continuous))).subtype_mk _⟩
  have hbd : ∀ x ∈ boundarySet 2, Lg' x = Lf x := fun x hx => by
    have e := congrArg (fun c : Circle => (c : ℂ)) (hΨ x hx)
    simp only [Circle.coe_mul, coe_circAt] at e
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp only [Complex.mul_re, Complex.mul_im] at e0 e1
    obtain ⟨g2, g3⟩ := (mem_fiber_iff b _).1 (hLg x hx)
    obtain ⟨f2, f3⟩ := (mem_fiber_iff b _).1 (hLf x hx)
    apply Subtype.ext
    apply ext4 <;> simp only [Lg', ContinuousMap.coe_mk, phase, mk4_0, mk4_1, mk4_2, mk4_3, g2, g3,
      f2, f3, mul_zero, sub_zero, add_zero]
    · exact e0
    · rw [← e1]
  let k : C(D2, Sph 2) := ⟨fun x => ⟨suMulStar (Lf x : E 2) (Lg' x), mem_sph_suMulStar _ _⟩,
    (continuous_suMulStar.comp ((continuous_subtype_val.comp Lf.continuous).prodMk
      (continuous_subtype_val.comp Lg'.continuous))).subtype_mk _⟩
  have hk : ∀ x ∈ boundarySet 2, k x = e4S := fun x hx => by
    apply Subtype.ext
    change suMulStar (Lf x : E 2) (Lg' x : E 2) = e4
    rw [hbd x hx, suMulStar_self, N4_eq_one (mem_sphere_zero_iff_norm.1 (Lf x).2)]
    rfl
  obtain ⟨K⟩ := SphereApprox.nullHomotopyRel_of_finrank_lt (coords 1) (continuous_coords 1)
    (coords_injective 1) (finrank_coords_lt (k := 1) (n := 2) (by norm_num)) k e4S _ hk
  let M : C(I × D2, Sph 2) := ⟨fun p => ⟨suMul (Lf p.2 : E 2) (K p : E 2), mem_sph_suMul _ _⟩,
    (continuous_suMul.comp ((continuous_subtype_val.comp (Lf.continuous.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp K.continuous))).subtype_mk _⟩
  have hM0 : ∀ x, M (0, x) = Lg' x := fun x => by
    apply Subtype.ext
    change suMul (Lf x : E 2) (K (0, x) : E 2) = _
    rw [K.apply_zero]
    change suMul (Lf x : E 2) (suMulStar (Lf x : E 2) (Lg' x : E 2)) = _
    rw [suMul_suMulStar, N4_eq_one (mem_sphere_zero_iff_norm.1 (Lf x).2), one_smul]
  have hMbd : ∀ t, ∀ x ∈ boundarySet 2, M (t, x) = Lf x := fun t x hx => by
    apply Subtype.ext
    change suMul (Lf x : E 2) (K (t, x) : E 2) = _
    rw [K.eq_fst t hx, hk x hx]
    exact suMul_e4 _
  have hM1 : ∀ x, M (1, x) = Lf x := fun x => by
    apply Subtype.ext
    change suMul (Lf x : E 2) (K (1, x) : E 2) = _
    rw [K.apply_one]
    exact suMul_e4 _
  refine ⟨{ toFun := fun p => hopfS b (M p)
            continuous_toFun := (hopfS b).continuous.comp M.continuous
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun t x hx => ?_ }⟩
  · change hopfS b (M (0, x)) = cont g.map x
    rw [hM0]
    exact (hopfS_phase _ _).trans (liftOf_spec g x)
  · change hopfS b (M (1, x)) = cont f.map x
    rw [hM1]
    exact liftOf_spec f x
  · change hopfS b (M (t, x)) = cont g.map x
    rw [hMbd t x hx, liftOf_spec f x, cont_bd f hx, cont_bd g hx]

theorem mk_eq_of_deg_eq {f g : Pt2 b} (h : deg f = deg g) :
    HomotopyClasses.mk f = HomotopyClasses.mk g := by
  obtain ⟨F⟩ := homotopyRel_of_deg_eq h
  exact homotopyClasses_mk_eq_mk_iff.2 ⟨F.symm⟩

theorem degClass_injective : Function.Injective (degClass b) := by
  intro x y h
  induction x using Quot.ind
  induction y using Quot.ind
  exact mk_eq_of_deg_eq h

/-! ### `π₂ (Sing S²) ≃ ℤ` -/

lemma deg_const : deg (RelativeMorphism.const : Pt2 b) = 0 := by
  have hL : ∀ x, hopfS b ((ContinuousMap.const D2 e4S) x) =
      cont (RelativeMorphism.const : Pt2 b).map x :=
    fun x => (hopfS_e4S b).trans (by exact (cont_const (T := SphT 1) (base b) x).symm)
  rw [deg_eq_of_lift _ hL]
  apply wind_eq_of_angle_eq
  have := angle_congr (γ := loopC b (isFib_of_lift _ hL))
    (γ' := ContinuousMap.const I (loopC b (isFib_of_lift _ hL) 0)) fun s => rfl
  rw [this, angle_const]
  simp

variable (b) in
theorem degClass_one : degClass b HomotopyClasses.one = 0 := deg_const

variable (b) in
/-- **`π₂ (Sing S², b 0) ≃ ℤ`**, the Hopf degree, as a bijection of pointed sets (the class of the
constant simplex goes to `0`, `degClass_one`). `HomotopyClasses` carries no group structure in this
development, so this is not a group isomorphism. -/
def pi2Equiv : HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt (base b)) ≃ ℤ :=
  Equiv.ofBijective (degClass b) ⟨degClass_injective (b := b), degClass_surjective (b := b)⟩

@[simp] lemma pi2Equiv_apply (x : HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt (base b))) :
    pi2Equiv b x = degClass b x := rfl

/-- Every point of `S²` is the base point of a frame. -/
lemma exists_frame (y : Sph 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ (E 1), base b = y := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => (y : E 1)) :=
    ⟨fun _ => mem_sphere_zero_iff_norm.1 y.2,
      fun i j hij => absurd (Subtype.ext (i.2.trans j.2.symm)) hij⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (ι := Fin 3)
    (by simp) hv
  exact ⟨b, Subtype.ext (hb 0 rfl)⟩

/-- **`π₂ (Sing S², y) ≃ ℤ` at every vertex `y`**, as pointed sets. -/
theorem exists_pi2Equiv (y : Sph 1) :
    ∃ e : HomotopyClasses (toSSet.obj (SphT 1)) 2 (pt y) ≃ ℤ, e HomotopyClasses.one = 0 := by
  obtain ⟨b, rfl⟩ := exists_frame y
  exact ⟨pi2Equiv b, degClass_one b⟩

end SphereTwoPi

end NaturalCoherence
