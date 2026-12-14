import NaturalCoherence.SphereTwoPiOrientation
import NaturalCoherence.Recipes

/-!
# The actual chosen unitors of `Sing S²` at the degenerate loop

Everything here is about the actual singular complex `Sing S² = TopCat.toSSet.obj (SphT 1)` of the
unit sphere `S² ⊆ ℝ³` (sections 34-40). No algebraic model stands in for `S²`.

## 1. A boundary equation for the Hopf degree (`deg_alternating`)

For a singular `3`-simplex `T : Δ³ → S²` whose four faces are pointed at `b 0`, the Hopf degrees
of the faces (section 40) satisfy
`deg d₀T - deg d₁T + deg d₂T - deg d₃T = 0`.
Proof: lift `T` through the Hopf map on all of `Δ³` (`HopfBundle.exists_lift`, straight-line
contraction of `Δ³` to its vertex `0`); the restriction of that lift to the `i`-th face lifts
`dᵢT`, so `deg dᵢT · 2π` is the sum of the three edge angles of the face `i` (with the third edge
run backwards). Each of the six edges of `Δ³` appears in exactly two faces, and the angles cancel
in the alternating sum. No group law on `π₂` is used.

## 2. The chosen Kan structure and its unitors

`chosenS2` is the singular Kan complex `Sing S²` with the classical chosen fillers of
`ChosenKan.ofKanComplex`, except that the degenerate `(2, 1)`-horn `(e, e)` at the south pole
(`e` the degenerate edge) is filled by the quotient triangle `σ = sigma 1` (`overrideKan`).
Then `e ⋆ e := d₁ σ = e`. The left and right unitors of the native recipes at `e` are filled
`3`-horns whose other faces are degenerate or `σ`, so by the boundary equation their classes are
`-[σ]`: in the normalised coordinate `pi2EquivS` (`[σ] ↦ 1`) both are `-1`.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

set_option autoImplicit false

noncomputable section

namespace NaturalCoherence

namespace SphereUnitors

open HigherLambdaModel.Lambda
open SphereQuotient SingularRelHomotopy SingularLoops IntervalExample HopfBundle CircleWinding
  ActualSpheres Geometric SphereTwoPi

/-! ### Reversed circle paths -/

/-- Running a circle path backwards negates its angle. -/
lemma angle_reverse {γ γ' : C(I, Circle)} (h : ∀ s, γ' s = γ (σ s)) : angle γ' = -angle γ := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  have h' : IsLift γ' (θ.comp ⟨σ, unitInterval.continuous_symm⟩) := fun s => by
    rw [h]; exact hθ (σ s)
  rw [angle_eq h', angle_eq hθ]
  simp

/-! ### The topological `3`-simplex and its contraction -/

/-- The topological `3`-simplex. -/
abbrev D3 := StdSimplex ℝ (Fin 4)

/-- The vertex `0` of `Δ³`. -/
def w0 : D3 := .single 0

/-- The point `(1 - s) w₀ + s x`. -/
def ctr3 (s : I) (x : D3) : D3 :=
  ofFun (fun i => (1 - (s : ℝ)) * w0.weights i + s * x.weights i)
    (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (weights_nonneg' _ _))
      (mul_nonneg s.2.1 (weights_nonneg' _ _)))
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weights, sum_weights]
        ring)

lemma ctr3_zero (x : D3) : ctr3 0 x = w0 := by ext i; simp [ctr3]

lemma ctr3_one (x : D3) : ctr3 1 x = x := by ext i; simp [ctr3]

lemma ctr3_w0 (s : I) : ctr3 s w0 = w0 := by ext i; simp [ctr3]; ring

lemma continuous_ctr3 : Continuous fun p : I × D3 => ctr3 p.1 p.2 := by
  refine continuous_into fun i => ?_
  change Continuous fun p : I × D3 => (1 - (p.1 : ℝ)) * w0.weights i + p.1 * p.2.weights i
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
    ((continuous_subtype_val.comp continuous_fst).mul ((continuous_w i).comp continuous_snd))

/-- The contraction `I × Δ³ → Δ³` to the vertex `0`. -/
def ctr3C : C(I × D3, D3) := ⟨fun p => ctr3 p.1 p.2, continuous_ctr3⟩

/-- The `i`-th face inclusion `Δ² → Δ³`. -/
def fc (i : Fin 4) : C(D2, D3) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

lemma map_map {k l m : ℕ} (f : Fin k → Fin l) (g : Fin l → Fin m) (x : StdSimplex ℝ (Fin k)) :
    StdSimplex.map g (StdSimplex.map f x) = StdSimplex.map (g ∘ f) x :=
  (StdSimplex.map_comp x f g).symm

/-! ### The boundary equation -/

section Boundary

variable {b : OrthonormalBasis (Fin 3) ℝ (E 1)}

/-- Angles of corresponding edges of two faces of a lifted `3`-simplex agree. -/
lemma angle_edge_eq (L : C(D3, Sph 2)) {i j : Fin 4} {hi : IsFib b (L.comp (fc i))}
    {hj : IsFib b (L.comp (fc j))} (e e' : C(I, D2)) (he : ∀ s, e s ∈ boundarySet 2)
    (he' : ∀ s, e' s ∈ boundarySet 2) (h : ∀ s, fc i (e s) = fc j (e' s)) :
    angle (edgeC b hi e he) = angle (edgeC b hj e' he') :=
  angle_congr fun s => toCirc_congr (congrArg (fun x => ((L x : Sph 2) : E 2)) (h s))
    (fiber_norm b (hi _ (he s))) (fiber_norm b (hj _ (he' s)))

/-- Angles of opposite edges of two faces of a lifted `3`-simplex are opposite. -/
lemma angle_edge_eq_neg (L : C(D3, Sph 2)) {i j : Fin 4} {hi : IsFib b (L.comp (fc i))}
    {hj : IsFib b (L.comp (fc j))} (e e' : C(I, D2)) (he : ∀ s, e s ∈ boundarySet 2)
    (he' : ∀ s, e' s ∈ boundarySet 2) (h : ∀ s, fc i (e s) = fc j (e' (σ s))) :
    angle (edgeC b hi e he) = -angle (edgeC b hj e' he') :=
  angle_reverse fun s => toCirc_congr (congrArg (fun x => ((L x : Sph 2) : E 2)) (h s))
    (fiber_norm b (hi _ (he s))) (fiber_norm b (hj _ (he' (σ s))))

lemma fc_e01 (i : Fin 4) (s : I) :
    fc i (e01 s) = StdSimplex.map (i.succAbove ∘ Fin.succAbove 2) (seg s) := map_map _ _ _

lemma fc_e12 (i : Fin 4) (s : I) :
    fc i (e12 s) = StdSimplex.map (i.succAbove ∘ Fin.succAbove 0) (seg s) := map_map _ _ _

lemma fc_e20 (i : Fin 4) (s : I) :
    fc i (e20 s) = StdSimplex.map (i.succAbove ∘ Fin.succAbove 1) (seg (σ s)) := map_map _ _ _

/-- **The boundary equation for the Hopf degree.** If the four faces of a singular `3`-simplex
`T : Δ[3] ⟶ Sing S²` are pointed `2`-simplices `f 0, …, f 3` at `b 0`, then
`deg (f 0) - deg (f 1) + deg (f 2) - deg (f 3) = 0`. -/
theorem deg_alternating (T : Δ[3] ⟶ toSSet.obj (SphT 1)) (f : Fin 4 → Pt2 b)
    (hf : ∀ i, stdSimplex.δ i ≫ T = (f i).map) :
    deg (f 0) - deg (f 1) + deg (f 2) - deg (f 3) = 0 := by
  have hT : ∀ i z, cont T (StdSimplex.map (Fin.succAbove i) z) = cont (f i).map z :=
    fun i z => cont_face i (hf i) z
  have hw0 : hopfS b e4S = cont T w0 := by
    rw [hopfS_e4S, show w0 = StdSimplex.map (Fin.succAbove (1 : Fin 4)) v0 by
      simp [w0, v0, StdSimplex.map_single], hT, cont_bd (f 1) v0_mem_boundary]
  obtain ⟨L, hL, -⟩ := exists_lift b ctr3C w0 ctr3_zero ctr3_one ctr3_w0 (cont T) e4S hw0
  have hLi : ∀ i x, hopfS b ((L.comp (fc i)) x) = cont (f i).map x := fun i x =>
    (hL _).trans (hT i x)
  have hfib : ∀ i, IsFib b (L.comp (fc i)) := fun i => isFib_of_lift (f i) (hLi i)
  have hdeg : ∀ i, (deg (f i) : ℝ) * (2 * Real.pi) =
      angle (edgeC b (hfib i) e01.toContinuousMap e01_mem) +
        angle (edgeC b (hfib i) e12.toContinuousMap e12_mem) +
          angle (edgeC b (hfib i) e20.toContinuousMap e20_mem) := fun i => by
    rw [← angle_eq_deg (f i) (hLi i)]
    exact angle_loopC b (hfib i)
  -- the six edges of `Δ³`
  have r01 : angle (edgeC b (hfib 2) e01.toContinuousMap e01_mem) =
      angle (edgeC b (hfib 3) e01.toContinuousMap e01_mem) :=
    angle_edge_eq L _ _ _ _ fun s => by
      simp only [Path.coe_toContinuousMap, fc_e01]
      congr 1
      funext k; fin_cases k <;> rfl
  have r12 : angle (edgeC b (hfib 0) e01.toContinuousMap e01_mem) =
      angle (edgeC b (hfib 3) e12.toContinuousMap e12_mem) :=
    angle_edge_eq L _ _ _ _ fun s => by
      simp only [Path.coe_toContinuousMap, fc_e01, fc_e12]
      congr 1
      funext k; fin_cases k <;> rfl
  have r23 : angle (edgeC b (hfib 0) e12.toContinuousMap e12_mem) =
      angle (edgeC b (hfib 1) e12.toContinuousMap e12_mem) :=
    angle_edge_eq L _ _ _ _ fun s => by
      simp only [Path.coe_toContinuousMap, fc_e12]
      congr 1
  have r03 : angle (edgeC b (hfib 1) e20.toContinuousMap e20_mem) =
      angle (edgeC b (hfib 2) e20.toContinuousMap e20_mem) :=
    angle_edge_eq L _ _ _ _ fun s => by
      simp only [Path.coe_toContinuousMap, fc_e20]
      congr 1
      funext k; fin_cases k <;> rfl
  have r02 : angle (edgeC b (hfib 3) e20.toContinuousMap e20_mem) =
      -angle (edgeC b (hfib 1) e01.toContinuousMap e01_mem) :=
    angle_edge_eq_neg L _ _ _ _ fun s => by
      simp only [Path.coe_toContinuousMap, fc_e20, fc_e01]
      congr 1
      funext k; fin_cases k <;> rfl
  have r13 : angle (edgeC b (hfib 0) e20.toContinuousMap e20_mem) =
      -angle (edgeC b (hfib 2) e12.toContinuousMap e12_mem) :=
    angle_edge_eq_neg L _ _ _ _ fun s => by
      simp only [Path.coe_toContinuousMap, fc_e20, fc_e12]
      congr 1
      funext k; fin_cases k <;> rfl
  have hsum : ((deg (f 0) - deg (f 1) + deg (f 2) - deg (f 3) : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
    push_cast
    have h0 := hdeg 0; have h1 := hdeg 1; have h2 := hdeg 2; have h3 := hdeg 3
    linear_combination h0 - h1 + h2 - h3 + r01 + r12 + r23 - r03 - r02 + r13
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact_mod_cast (mul_eq_zero.1 hsum).resolve_right hpi

end Boundary

/-! ### The boundary equation at the south pole, in the normalised coordinate -/

/-- `Sing S²`. -/
abbrev XS : SSet.{0} := toSSet.obj (SphT 1)

/-- The south pole, as a vertex of `Sing S²`. -/
abbrev a : XS _⦋0⦌ := pt (south 1)

lemma pi2EquivS_mk (g : XS.PtSimplex 2 a) :
    pi2EquivS (HomotopyClasses.mk g) = -deg (castPt base_bS.symm g) := by
  change -(degClass bS (castClass base_bS.symm (HomotopyClasses.mk g))) = _
  rw [castClass_mk]
  rfl

lemma castPt_map {y y' : Sph 1} (h : y = y') (f : (toSSet.obj (SphT 1)).PtSimplex 2 (pt y)) :
    (castPt h f).map = f.map := by
  subst h; rfl

lemma castPt_const {y y' : Sph 1} (h : y = y') :
    castPt h (RelativeMorphism.const : (toSSet.obj (SphT 1)).PtSimplex 2 (pt y)) =
      RelativeMorphism.const := by
  subst h; rfl

/-- **The boundary equation at the south pole, for every frame based there.** For a singular
`3`-simplex `T` of `S²` whose faces are the pointed `2`-simplices `f 0, …, f 3` at the south pole,
and every frame `b` with `b 0 = south`, the Hopf degrees satisfy
`deg (f 0) - deg (f 1) + deg (f 2) - deg (f 3) = 0`. -/
theorem deg_alternating_at (b : OrthonormalBasis (Fin 3) ℝ (E 1)) (hb : base b = south 1)
    (T : XS _⦋3⦌) (f : Fin 4 → XS.PtSimplex 2 a)
    (hf : ∀ i, SSet.yonedaEquiv.symm (XS.δ i T) = (f i).map) :
    deg (castPt hb.symm (f 0)) - deg (castPt hb.symm (f 1)) + deg (castPt hb.symm (f 2)) -
      deg (castPt hb.symm (f 3)) = 0 :=
  deg_alternating (SSet.yonedaEquiv.symm T) (fun i => castPt hb.symm (f i)) fun i => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hf i, castPt_map]

/-- **The boundary equation in the normalised coordinate.** With `ν = pi2EquivS ∘ mk`
(`ν [σ] = 1`): `ν (f 0) - ν (f 1) + ν (f 2) - ν (f 3) = 0`. -/
theorem class_alternating (T : XS _⦋3⦌) (f : Fin 4 → XS.PtSimplex 2 a)
    (hf : ∀ i, SSet.yonedaEquiv.symm (XS.δ i T) = (f i).map) :
    pi2EquivS (HomotopyClasses.mk (f 0)) - pi2EquivS (HomotopyClasses.mk (f 1)) +
      pi2EquivS (HomotopyClasses.mk (f 2)) - pi2EquivS (HomotopyClasses.mk (f 3)) = 0 := by
  have h := deg_alternating_at bS base_bS T f hf
  simp only [pi2EquivS_mk]
  linarith

/-! ### The chosen Kan structure on `Sing S²` with `fill (e, e) = σ` -/

/-- The quotient triangle `σ = sigma 1 : Δ[2] ⟶ Sing S²`. -/
def sigMap : Δ[2] ⟶ XS := (sigma 1).map

/-- The degenerate `(2, 1)`-horn `(e, e)` at the south pole, read off from `σ` (all faces of `σ`
are the constant edge). -/
def hornEE : (Λ[2, 1] : SSet.{0}) ⟶ XS := Λ[2, 1].ι ≫ sigMap

/-- **The chosen Kan structure.** The classical chosen fillers of the singular Kan complex
`Sing S²`, except that the horn `(e, e)` is filled by the quotient triangle `σ`. -/
def chosenS2 : ChosenKan.{0} :=
  overrideKan (ChosenKan.ofKanComplex XS) hornEE sigMap rfl

theorem chosenS2_fill_hornEE : chosenS2.fill hornEE = sigMap :=
  overrideKan_fill_self _ _ _ _

/-- Every other horn keeps its classical filler. -/
theorem chosenS2_fill_of_ne {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{0}) ⟶ XS)
    (hne : ¬ (n = 1 ∧ i.val = 1)) : chosenS2.fill h = (ChosenKan.ofKanComplex XS).fill h := by
  match n, i, h with
  | 0, _, h => rfl
  | 1, ⟨0, _⟩, h => rfl
  | 1, ⟨1, _⟩, h => exact absurd ⟨rfl, rfl⟩ hne
  | 1, ⟨2, _⟩, h => rfl
  | n + 2, _, h => rfl

/-- The native Kan complex of `chosenS2`: the repository's recipes (`compPath`, unitors, …) run on
it. -/
abbrev NS : NKan := chosenS2.toNKan

/-- The degenerate loop `e` at the south pole. -/
def e : NS.PathSpace a a := NS.reflPath a

lemma face_val {n : ℕ} (i : Fin (n + 2)) (T : XS _⦋n + 1⦌) : NS.face n i.val T = XS.δ i T := by
  show chosenS2.nface n i.val T = _
  exact chosenS2.nface_eq (by omega) T

lemma degen_val {n : ℕ} (i : Fin (n + 1)) (T : XS _⦋n⦌) : NS.degen n i.val T = XS.σ i T := by
  show chosenS2.ndegen n i.val T = _
  exact chosenS2.ndegen_eq (by omega) T

lemma e_simplex : e.simplex = XS.σ 0 a := degen_val (0 : Fin 1) a

/-- The degenerate edge is the constant map. -/
lemma degenEdge : SSet.yonedaEquiv.symm (XS.σ 0 a) = const a := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, comp_const]

lemma yonedaEquiv_const_one : SSet.yonedaEquiv (const a : Δ[1] ⟶ XS) = XS.σ 0 a := by
  rw [← degenEdge, Equiv.apply_symm_apply]

/-- The faces of `σ` are the degenerate edge. -/
lemma δ_sigma (j : Fin 3) : XS.δ j (SSet.yonedaEquiv sigMap) = XS.σ 0 a := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, sigMap, (sigma 1).δ_map j]
  exact yonedaEquiv_const_one

/-- **Horn selection.** The native composition horn of `(e, e)`, glued into a Mathlib horn
(`hornFamily_isCompatible … |>.desc`), is exactly the horn `(e, e)` overridden in `chosenS2`. -/
theorem compHorn_desc :
    (chosenS2.hornFamily_isCompatible (NS.compHorn e e)).desc = hornEE := by
  apply horn.hom_ext'
  intro j hj
  rw [horn.IsCompatible.ι_desc]
  refine Eq.trans ?_ (horn.ι_ι_assoc (1 : Fin 3) j hj sigMap).symm
  refine Eq.trans ?_ ((sigma 1).δ_map j).symm
  show SSet.yonedaEquiv.symm ((NS.compHorn e e).facet j.val _) = SSet.const a
  simp only [ExtensionalKan.KanComplex.compHorn]
  split_ifs <;> exact (congrArg _ e_simplex).trans degenEdge

/-- **The chosen composition triangle of `(e, e)` is the quotient triangle `σ`.** -/
theorem compSimplex_e : NS.compSimplex e e = SSet.yonedaEquiv sigMap := by
  change SSet.yonedaEquiv (chosenS2.fill _) = _
  rw [compHorn_desc]
  exact congrArg _ chosenS2_fill_hornEE

/-- **`e ⋆ e = e`**: the chosen composite of the degenerate loop with itself is the degenerate
loop (as a path, i.e. as the same `1`-simplex). -/
theorem compPath_e : NS.compPath e e = e := by
  apply NKan.pathSpace_ext
  change NS.face 1 1 (NS.compSimplex e e) = e.simplex
  rw [compSimplex_e]
  exact (face_val (1 : Fin 3) _).trans ((δ_sigma 1).trans e_simplex.symm)

/-! ### Pointed simplices from native `2`-cells -/

/-- A `2`-simplex of `Sing S²` with all faces degenerate at the south pole, as a pointed
simplex. -/
def ptOf (s : XS _⦋2⦌) (h : ∀ j : Fin 3, XS.δ j s = XS.σ 0 a) : XS.PtSimplex 2 a :=
  Based.ptSimplexOfδ (SSet.yonedaEquiv.symm s) fun j => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, h j, degenEdge]

@[simp] lemma ptOf_map (s : XS _⦋2⦌) (h : ∀ j : Fin 3, XS.δ j s = XS.σ 0 a) :
    (ptOf s h).map = SSet.yonedaEquiv.symm s := rfl

/-- The faces of a native `2`-cell between loops with degenerate simplex. -/
lemma path2_faces {p q : NS.PathSpace a a} (α : NS.Path2 p q) (hp : p.simplex = e.simplex)
    (hq : q.simplex = e.simplex) (j : Fin 3) : XS.δ j α.simplex = XS.σ 0 a := by
  fin_cases j
  · exact (face_val (0 : Fin 3) _).symm.trans (α.face0.trans e_simplex)
  · exact (face_val (1 : Fin 3) _).symm.trans (α.face1.trans (hq.trans e_simplex))
  · exact (face_val (2 : Fin 3) _).symm.trans (α.face2.trans (hp.trans e_simplex))

lemma compPath_e_simplex : (NS.compPath e e).simplex = e.simplex := by rw [compPath_e]

/-- The pointed simplex of a native `2`-cell from `e ⋆ e` to `e`. -/
def cellPt (α : NS.Path2 (NS.compPath e e) e) : XS.PtSimplex 2 a :=
  ptOf α.simplex (path2_faces α compPath_e_simplex rfl)

/-- A doubly degenerate triangle is the constant pointed simplex. -/
lemma ptOf_degen (i : Fin 2) {s : XS _⦋2⦌} (hs : s = XS.σ i (XS.σ 0 a))
    (h : ∀ j : Fin 3, XS.δ j s = XS.σ 0 a) : ptOf s h = RelativeMorphism.const := by
  apply RelativeMorphism.ext
  rw [ptOf_map, hs, ← stdSimplex.σ_comp_yonedaEquiv_symm, degenEdge, comp_const]
  rfl

/-- A doubly degenerate triangle is in the constant class. -/
lemma class_degen (i : Fin 2) {s : XS _⦋2⦌} (hs : s = XS.σ i (XS.σ 0 a))
    (h : ∀ j : Fin 3, XS.δ j s = XS.σ 0 a) : pi2EquivS (HomotopyClasses.mk (ptOf s h)) = 0 := by
  rw [ptOf_degen i hs h]
  exact pi2EquivS_one

/-- The quotient triangle, read through `ptOf`, is `sigma 1`. -/
lemma ptOf_sigma (h : ∀ j : Fin 3, XS.δ j (SSet.yonedaEquiv sigMap) = XS.σ 0 a) :
    ptOf (SSet.yonedaEquiv sigMap) h = sigma 1 := by
  apply RelativeMorphism.ext
  rw [ptOf_map, Equiv.symm_apply_apply]
  rfl

lemma class_sigma (h : ∀ j : Fin 3, XS.δ j (SSet.yonedaEquiv sigMap) = XS.σ 0 a) :
    pi2EquivS (HomotopyClasses.mk (ptOf (SSet.yonedaEquiv sigMap) h)) = 1 := by
  rw [ptOf_sigma h]
  exact pi2EquivS_sigma

/-- The four faces of a `3`-simplex given by its native faces, as pointed simplices. -/
lemma hf4 (T : XS _⦋3⦌) {s0 s1 s2 s3 : XS _⦋2⦌} (e0 : NS.face 2 0 T = s0)
    (e1 : NS.face 2 1 T = s1) (e2 : NS.face 2 2 T = s2) (e3 : NS.face 2 3 T = s3)
    (h0 : ∀ j : Fin 3, XS.δ j s0 = XS.σ 0 a) (h1 : ∀ j : Fin 3, XS.δ j s1 = XS.σ 0 a)
    (h2 : ∀ j : Fin 3, XS.δ j s2 = XS.σ 0 a) (h3 : ∀ j : Fin 3, XS.δ j s3 = XS.σ 0 a) :
    ∀ i, SSet.yonedaEquiv.symm (XS.δ i T) =
      (![ptOf s0 h0, ptOf s1 h1, ptOf s2 h2, ptOf s3 h3] i).map := fun i => by
  fin_cases i
  · exact congrArg SSet.yonedaEquiv.symm ((face_val (0 : Fin 4) T).symm.trans e0)
  · exact congrArg SSet.yonedaEquiv.symm ((face_val (1 : Fin 4) T).symm.trans e1)
  · exact congrArg SSet.yonedaEquiv.symm ((face_val (2 : Fin 4) T).symm.trans e2)
  · exact congrArg SSet.yonedaEquiv.symm ((face_val (3 : Fin 4) T).symm.trans e3)

/-- The boundary equation for a `3`-simplex of `Sing S²` given by its native faces, with the
classes of the faces named `v0, …, v3`. -/
lemma alt4 (T : XS _⦋3⦌) {s0 s1 s2 s3 : XS _⦋2⦌} (e0 : NS.face 2 0 T = s0)
    (e1 : NS.face 2 1 T = s1) (e2 : NS.face 2 2 T = s2) (e3 : NS.face 2 3 T = s3)
    (h0 : ∀ j : Fin 3, XS.δ j s0 = XS.σ 0 a) (h1 : ∀ j : Fin 3, XS.δ j s1 = XS.σ 0 a)
    (h2 : ∀ j : Fin 3, XS.δ j s2 = XS.σ 0 a) (h3 : ∀ j : Fin 3, XS.δ j s3 = XS.σ 0 a)
    {v0 v1 v2 v3 : ℤ} (c0 : pi2EquivS (HomotopyClasses.mk (ptOf s0 h0)) = v0)
    (c1 : pi2EquivS (HomotopyClasses.mk (ptOf s1 h1)) = v1)
    (c2 : pi2EquivS (HomotopyClasses.mk (ptOf s2 h2)) = v2)
    (c3 : pi2EquivS (HomotopyClasses.mk (ptOf s3 h3)) = v3) :
    v0 - v1 + v2 - v3 = 0 := by
  have := class_alternating T _ (hf4 T e0 e1 e2 e3 h0 h1 h2 h3)
  simpa [c0, c1, c2, c3] using this

/-- The faces of a native triangle whose three edges are the degenerate loop. -/
lemma triangle_faces {p m q : NS.PathSpace a a} (τ : NS.Triangle p m q)
    (hp : p.simplex = e.simplex) (hm : m.simplex = e.simplex) (hq : q.simplex = e.simplex)
    (j : Fin 3) : XS.δ j τ.simplex = XS.σ 0 a := by
  fin_cases j
  · exact (face_val (0 : Fin 3) _).symm.trans (τ.face0.trans (hq.trans e_simplex))
  · exact (face_val (1 : Fin 3) _).symm.trans (τ.face1.trans (hm.trans e_simplex))
  · exact (face_val (2 : Fin 3) _).symm.trans (τ.face2.trans (hp.trans e_simplex))

lemma reflPath2_e_simplex : (NS.reflPath2 e).simplex = XS.σ 1 (XS.σ 0 a) :=
  (degen_val (1 : Fin 2) e.simplex).trans (congrArg (fun t => XS.σ 1 t) e_simplex)

lemma sourceDeg_e_simplex : (NS.sourceDegenerateTriangle e).simplex = XS.σ 0 (XS.σ 0 a) :=
  (degen_val (0 : Fin 2) e.simplex).trans (congrArg (fun t => XS.σ 0 t) e_simplex)

lemma reflPath2_compPath_simplex :
    (NS.reflPath2 (NS.compPath e e)).simplex = XS.σ 1 (XS.σ 0 a) := by
  change NS.degen 1 1 (NS.compPath e e).simplex = _
  rw [compPath_e_simplex]
  exact reflPath2_e_simplex

/-! ### The two actual chosen unitors at `e` -/

/-- **The chosen left unitor** `λ_e : e ⋆ e ⇒ e` of `chosenS2` (the native recipe
`leftUnitorPath2`: the `d₁` face of the chosen filler of the `3`-horn
`(reflPath2 e, —, sourceDegenerateTriangle e, compTriangle e e)`). -/
def lam : NS.Path2 (NS.compPath e e) e := NS.leftUnitorPath2 e

/-- **The chosen right unitor** `ρ_e : e ⋆ e ⇒ e` (native recipe `rightUnitorPath2`; here
`e = reflPath a`, so `e ⋆ reflPath a` is `e ⋆ e`). -/
def rho : NS.Path2 (NS.compPath e e) e := NS.rightUnitorPath2 e

/-- The identity `2`-cell of `e ⋆ e = e`: the degenerate triangle `s₁ e`. -/
def idCell : NS.Path2 (NS.compPath e e) e where
  simplex := (NS.reflPath2 e).simplex
  face0 := (NS.reflPath2 e).face0
  face1 := (NS.reflPath2 e).face1
  face2 := (NS.reflPath2 e).face2.trans compPath_e_simplex.symm

/-- Classes of native `2`-cells `e ⋆ e ⇒ e` in the normalised coordinate (`[σ] ↦ 1`). -/
def label (α : NS.Path2 (NS.compPath e e) e) : ℤ := pi2EquivS (HomotopyClasses.mk (cellPt α))

lemma label_idCell : label idCell = 0 :=
  class_degen 1 reflPath2_e_simplex _

/-- **The left unitor has normalised label `-1`**, i.e. `[λ_e] = -[σ]`. -/
theorem label_lam : label lam = -1 := by
  let tet := NS.leftUnitorTetrahedron e
  have h := alt4 tet.simplex tet.face0 tet.face1 tet.face2
    (tet.face3.trans compSimplex_e)
    (path2_faces (NS.reflPath2 e) rfl rfl) (path2_faces lam compPath_e_simplex rfl)
    (triangle_faces (NS.sourceDegenerateTriangle e) rfl rfl rfl) δ_sigma
    (class_degen 1 reflPath2_e_simplex _) (rfl : _ = label lam)
    (class_degen 0 sourceDeg_e_simplex _) (class_sigma _)
  omega

/-- **The right unitor has normalised label `-1`**, i.e. `[ρ_e] = -[σ]`. -/
theorem label_rho : label rho = -1 := by
  let tet := NS.rightUnitorTetrahedron e
  have h := alt4 tet.simplex tet.face0 tet.face1 tet.face2
    (tet.face3.trans compSimplex_e)
    (path2_faces (NS.reflPath2 e) rfl rfl) (path2_faces rho compPath_e_simplex rfl)
    (path2_faces (NS.reflPath2 e) rfl rfl) δ_sigma
    (class_degen 1 reflPath2_e_simplex _) (rfl : _ = label rho)
    (class_degen 1 reflPath2_e_simplex _) (class_sigma _)
  omega

/-- **The two actual chosen unitors are in the same class**, the class `-1` (`= -[σ]`), and this
class is not the base point. -/
theorem unitors_class :
    HomotopyClasses.mk (cellPt lam) = HomotopyClasses.mk (cellPt rho) ∧
      HomotopyClasses.mk (cellPt lam) = pi2EquivS.symm (-1) ∧
      HomotopyClasses.mk (cellPt lam) ≠ HomotopyClasses.one := by
  have hl : pi2EquivS (HomotopyClasses.mk (cellPt lam)) = -1 := label_lam
  have hr : pi2EquivS (HomotopyClasses.mk (cellPt rho)) = -1 := label_rho
  refine ⟨pi2EquivS.injective (hl.trans hr.symm), (Equiv.eq_symm_apply _).2 hl, fun h => ?_⟩
  rw [h, pi2EquivS_one] at hl
  exact absurd hl (by decide)

/-- A native `Path3 α β` between `2`-cells `e ⋆ e ⇒ e` forces `label α = label β`. -/
theorem label_eq_of_path3 {α β : NS.Path2 (NS.compPath e e) e} (η : NS.Path3 α β) :
    label α = label β := by
  have h := alt4 η.simplex η.face0 η.face1 η.face2 (η.face3.trans reflPath2_compPath_simplex)
    (path2_faces (NS.reflPath2 e) rfl rfl) (path2_faces β compPath_e_simplex rfl)
    (path2_faces α compPath_e_simplex rfl)
    (fun j => by
      rw [← reflPath2_compPath_simplex]
      exact path2_faces (NS.reflPath2 (NS.compPath e e)) compPath_e_simplex compPath_e_simplex j)
    (class_degen 1 reflPath2_e_simplex _) (rfl : _ = label β) (rfl : _ = label α)
    (class_degen 1 rfl _)
  omega

/-- **No exact `Path3` from the left unitor to the identity `2`-cell**, nor back. -/
theorem not_path3_lam : IsEmpty (NS.Path3 lam idCell) ∧ IsEmpty (NS.Path3 idCell lam) :=
  ⟨⟨fun η => by have := label_eq_of_path3 η; rw [label_lam, label_idCell] at this; omega⟩,
   ⟨fun η => by have := label_eq_of_path3 η; rw [label_lam, label_idCell] at this; omega⟩⟩

/-- **No exact `Path3` from the right unitor to the identity `2`-cell**, nor back. -/
theorem not_path3_rho : IsEmpty (NS.Path3 rho idCell) ∧ IsEmpty (NS.Path3 idCell rho) :=
  ⟨⟨fun η => by have := label_eq_of_path3 η; rw [label_rho, label_idCell] at this; omega⟩,
   ⟨fun η => by have := label_eq_of_path3 η; rw [label_rho, label_idCell] at this; omega⟩⟩

/-! ### Frame independence and an independent cross-check -/

lemma deg_degen (b : OrthonormalBasis (Fin 3) ℝ (E 1)) (hb : base b = south 1) (i : Fin 2)
    {s : XS _⦋2⦌} (hs : s = XS.σ i (XS.σ 0 a)) (h : ∀ j : Fin 3, XS.δ j s = XS.σ 0 a) :
    deg (castPt hb.symm (ptOf s h)) = 0 := by
  rw [ptOf_degen i hs h, castPt_const, deg_const]

/-- The boundary equation for native faces, in raw Hopf degrees for a frame based at south. -/
lemma altDeg4 (b : OrthonormalBasis (Fin 3) ℝ (E 1)) (hb : base b = south 1)
    (T : XS _⦋3⦌) {s0 s1 s2 s3 : XS _⦋2⦌} (e0 : NS.face 2 0 T = s0)
    (e1 : NS.face 2 1 T = s1) (e2 : NS.face 2 2 T = s2) (e3 : NS.face 2 3 T = s3)
    (h0 : ∀ j : Fin 3, XS.δ j s0 = XS.σ 0 a) (h1 : ∀ j : Fin 3, XS.δ j s1 = XS.σ 0 a)
    (h2 : ∀ j : Fin 3, XS.δ j s2 = XS.σ 0 a) (h3 : ∀ j : Fin 3, XS.δ j s3 = XS.σ 0 a)
    {v0 v1 v2 v3 : ℤ} (c0 : deg (castPt hb.symm (ptOf s0 h0)) = v0)
    (c1 : deg (castPt hb.symm (ptOf s1 h1)) = v1) (c2 : deg (castPt hb.symm (ptOf s2 h2)) = v2)
    (c3 : deg (castPt hb.symm (ptOf s3 h3)) = v3) :
    v0 - v1 + v2 - v3 = 0 := by
  have := deg_alternating_at b hb T _ (hf4 T e0 e1 e2 e3 h0 h1 h2 h3)
  simpa [c0, c1, c2, c3] using this

/-- **Frame-free form.** For every frame `b` based at the south pole, the raw Hopf degrees of the
two chosen unitors are the negative of the raw Hopf degree of `σ`. (For `bS`, where
`deg σ = -1`, both unitors have raw degree `+1`.) -/
theorem deg_unitors_eq_neg (b : OrthonormalBasis (Fin 3) ℝ (E 1)) (hb : base b = south 1) :
    deg (castPt hb.symm (cellPt lam)) = -deg (castPt hb.symm (sigma 1)) ∧
      deg (castPt hb.symm (cellPt rho)) = -deg (castPt hb.symm (sigma 1)) := by
  have hl := altDeg4 b hb _ (NS.leftUnitorTetrahedron e).face0 (NS.leftUnitorTetrahedron e).face1
    (NS.leftUnitorTetrahedron e).face2 ((NS.leftUnitorTetrahedron e).face3.trans compSimplex_e)
    (path2_faces (NS.reflPath2 e) rfl rfl) (path2_faces lam compPath_e_simplex rfl)
    (triangle_faces (NS.sourceDegenerateTriangle e) rfl rfl rfl) δ_sigma
    (deg_degen b hb 1 reflPath2_e_simplex _) (rfl : _ = deg (castPt hb.symm (cellPt lam)))
    (deg_degen b hb 0 sourceDeg_e_simplex _)
    (congrArg (fun f => deg (castPt hb.symm f)) (ptOf_sigma _))
  have hr := altDeg4 b hb _ (NS.rightUnitorTetrahedron e).face0 (NS.rightUnitorTetrahedron e).face1
    (NS.rightUnitorTetrahedron e).face2 ((NS.rightUnitorTetrahedron e).face3.trans compSimplex_e)
    (path2_faces (NS.reflPath2 e) rfl rfl) (path2_faces rho compPath_e_simplex rfl)
    (path2_faces (NS.reflPath2 e) rfl rfl) δ_sigma
    (deg_degen b hb 1 reflPath2_e_simplex _) (rfl : _ = deg (castPt hb.symm (cellPt rho)))
    (deg_degen b hb 1 reflPath2_e_simplex _)
    (congrArg (fun f => deg (castPt hb.symm f)) (ptOf_sigma _))
  exact ⟨by linarith, by linarith⟩

/-- **Independent cross-check of the equality.** The repository's core recipe
`reflUnitorsPath3` gives a native `Path3 λ_e ⇛ ρ_e`, so `label lam = label rho` follows from the
boundary equation alone, without computing either label. -/
theorem label_lam_eq_label_rho : label lam = label rho :=
  label_eq_of_path3 (NS.reflUnitorsPath3 a)

/-- **Independent re-derivation of the `S²` obstruction.** No singular `3`-simplex of `S²` has
faces `(σ, c, c, c)` (`c` the constant triangle): the boundary equation would give `1 = 0`. This
reproves `ActualSpheres.S2.no_filler`-type statements from the Hopf winding sum alone. -/
theorem no_simplex_sigma_const (T : XS _⦋3⦌)
    (h0 : SSet.yonedaEquiv.symm (XS.δ 0 T) = (sigma 1).map)
    (h : ∀ i : Fin 3, SSet.yonedaEquiv.symm (XS.δ i.succ T) =
      (RelativeMorphism.const : XS.PtSimplex 2 a).map) : False := by
  have := class_alternating T ![sigma 1, .const, .const, .const] fun i => by
    fin_cases i
    · exact h0
    · exact h 0
    · exact h 1
    · exact h 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at this
  change pi2EquivS (HomotopyClasses.mk (sigma 1)) - pi2EquivS HomotopyClasses.one +
    pi2EquivS HomotopyClasses.one - pi2EquivS HomotopyClasses.one = 0 at this
  rw [pi2EquivS_sigma, pi2EquivS_one] at this
  omega

end SphereUnitors

end NaturalCoherence

