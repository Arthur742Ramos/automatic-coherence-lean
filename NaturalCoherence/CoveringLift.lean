import NaturalCoherence.IntervalExample
import NaturalCoherence.FixedDim
import NaturalCoherence.CircleCover
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Lifting pointed singular simplices along a covering map; `πₙ (Sing S¹) = 0` for `n ≥ 2`

Let `p : E → B` be a covering map (Mathlib's `IsCoveringMap`). A pointed singular simplex
`f : Δ[n + 2] ⟶ Sing B` at a point `b` (all faces constant at `b`) lifts to a pointed singular
simplex of `Sing E` at any chosen `e ∈ p⁻¹ b`:

* `contract`: the straight-line contraction of the topological simplex
  `StdSimplex ℝ (Fin k)` onto its vertex `0`;
* `exists_lift_of_faces_const`: the lift, obtained from Mathlib's homotopy lifting
  (`IsCoveringMap.liftHomotopy`) applied to the contraction, with every face constant at `e`
  (faces are connected, fibres are discrete, and in dimension `≥ 2` all vertices are linked
  through faces containing vertex `0`);
* `subsingleton_homotopyClasses_of_covering`: if `p` is a surjective covering map and every
  `HomotopyClasses (Sing E) (n + 2) y` is trivial, then so is every
  `HomotopyClasses (Sing B) (n + 2) x`. The relating `(n + 3)`-simplex is pushed down along
  `Sing p`.

Instance (the universal cover of the circle):
* `subsingleton_homotopyClasses_circle`: for Mathlib's `Circle` (the unit circle in `ℂ`) and
  its covering `Circle.exp : ℝ → Circle`, the homotopy classes of pointed `(n + 2)`-simplices of
  `Sing S¹` are trivial at every vertex (`Sing ℝ` is simplicially contractible).
* `subsingleton_homotopyClasses_basedCircle`: the same for the based singular subcomplex
  `S(S¹, x)`.

These are statements about the simplicial homotopy classes of an actual singular complex. No
comparison with topological homotopy groups is used or claimed.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace CoveringLift

open Geometric Based IntervalExample

/-! ### The contraction of the topological simplex -/

/-- The point `(1 - t) • v₀ + t • w` of the topological simplex. -/
def contractPt {k : ℕ} (t : I) (w : StdSimplex ℝ (Fin (k + 1))) : StdSimplex ℝ (Fin (k + 1)) where
  weights := (1 - (t : ℝ)) • Finsupp.single 0 1 + (t : ℝ) • w.weights
  nonneg i := by
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have h2 : 0 ≤ (t : ℝ) := t.2.1
    have h3 : (0 : ℝ) ≤ Finsupp.single (0 : Fin (k + 1)) (1 : ℝ) i := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg h1 h3) (mul_nonneg h2 (w.weights_nonneg i))
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weights]
    simp

lemma contractPt_weights {k : ℕ} (t : I) (w : StdSimplex ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    (contractPt t w).weights i =
      (1 - (t : ℝ)) * Finsupp.single (0 : Fin (k + 1)) (1 : ℝ) i + t * w.weights i := rfl

lemma contractPt_zero {k : ℕ} (w : StdSimplex ℝ (Fin (k + 1))) :
    contractPt 0 w = .single 0 := by
  ext i
  rw [contractPt_weights]
  simp [StdSimplex.single]

lemma contractPt_one {k : ℕ} (w : StdSimplex ℝ (Fin (k + 1))) : contractPt 1 w = w := by
  ext i
  rw [contractPt_weights]
  simp

lemma contractPt_single_zero {k : ℕ} (t : I) :
    contractPt t (.single (0 : Fin (k + 1))) = .single 0 := by
  ext i
  rw [contractPt_weights]
  simp only [StdSimplex.single]
  ring

/-- The straight-line contraction of the topological simplex onto the vertex `0`. -/
def contract (k : ℕ) : C(I × StdSimplex ℝ (Fin (k + 1)), StdSimplex ℝ (Fin (k + 1))) where
  toFun tw := contractPt tw.1 tw.2
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous_iff]
    refine continuous_pi fun i => ?_
    change Continuous fun tw : I × StdSimplex ℝ (Fin (k + 1)) =>
      (1 - (tw.1 : ℝ)) * Finsupp.single (0 : Fin (k + 1)) (1 : ℝ) i + tw.1 * tw.2.weights i
    fun_prop

/-! ### Lifting a simplex with constant faces -/

section Lift

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

lemma map_single {m n : ℕ} (g : Fin m → Fin n) (k : Fin m) :
    StdSimplex.map g (.single k : StdSimplex ℝ (Fin m)) = .single (g k) :=
  StdSimplex.map_single _ _

/-- A continuous map from a path-connected space into a fibre of a covering map is constant. -/
lemma const_of_fiber (cov : IsCoveringMap p) {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {g : A → E} (hg : Continuous g) {b : B} (hb : ∀ a, p (g a) = b)
    (a a' : A) : g a = g a' := by
  have hd : IsDiscrete (p ⁻¹' {b}) := by
    rw [isDiscrete_iff_discreteTopology]; exact (cov b).1
  exact isPreconnected_univ.constant_of_mapsTo hd hg.continuousOn
    (fun a _ => by simp [hb a]) (Set.mem_univ a) (Set.mem_univ a')

/-- **Lifting a singular simplex with constant faces along a covering map.** In dimension
`m + 2 ≥ 2`, a continuous `σ : Δ^{m+2} → B` all of whose codimension-one faces are constant at
`b` lifts, for any `e` over `b`, to `σ̃ : Δ^{m+2} → E` all of whose faces are constant at `e`. -/
theorem exists_lift_of_faces_const (cov : IsCoveringMap p) {m : ℕ}
    (s : C(StdSimplex ℝ (Fin (m + 3)), B)) {b : B}
    (hs : ∀ (j : Fin (m + 3)) (z : StdSimplex ℝ (Fin (m + 2))),
      s (StdSimplex.map j.succAbove z) = b) (e : E) (he : p e = b) :
    ∃ τ : C(StdSimplex ℝ (Fin (m + 3)), E), (∀ w, p (τ w) = s w) ∧
      ∀ (j : Fin (m + 3)) (z : StdSimplex ℝ (Fin (m + 2))), τ (StdSimplex.map j.succAbove z) = e := by
  -- The vertex `0` of the big simplex lies on the face `1`.
  have hs0 : s (.single 0) = b := by
    have := hs 1 (.single 0)
    rwa [map_single] at this
  let H : C(I × StdSimplex ℝ (Fin (m + 3)), B) := s.comp (contract (m + 2))
  have H0 : ∀ w, H (0, w) = p (ContinuousMap.const _ e w) := fun w => by
    change s (contractPt 0 w) = p e
    rw [contractPt_zero, hs0, he]
  let Γ := cov.liftHomotopy H (ContinuousMap.const _ e) H0
  have hΓ : ∀ tw, p (Γ tw) = H tw := fun tw => congrFun (cov.liftHomotopy_lifts H _ H0) tw
  let τ : C(StdSimplex ℝ (Fin (m + 3)), E) := ⟨fun w => Γ (1, w), by fun_prop⟩
  have hlift : ∀ w, p (τ w) = s w := fun w => by
    change p (Γ (1, w)) = s w
    rw [hΓ]
    change s (contractPt 1 w) = s w
    rw [contractPt_one]
  -- The lift is `e` at the vertex `0`: the track of that vertex stays in the fibre.
  have hv0 : τ (.single 0) = e := by
    have hc : Continuous fun t : I => Γ (t, .single 0) := by fun_prop
    have := const_of_fiber cov hc (b := b) (fun t => by
      rw [hΓ]
      change s (contractPt t (.single 0)) = b
      rw [contractPt_single_zero, hs0]) 1 0
    change Γ (1, _) = e
    rw [this]
    exact cov.liftHomotopy_zero H _ H0 _
  -- Each face of the lift is constant.
  have hface : ∀ (j : Fin (m + 3)) (z z' : StdSimplex ℝ (Fin (m + 2))),
      τ (StdSimplex.map j.succAbove z) = τ (StdSimplex.map j.succAbove z') := fun j z z' =>
    const_of_fiber cov (g := fun z => τ (StdSimplex.map j.succAbove z))
      (τ.continuous.comp (StdSimplex.continuous_map ℝ _)) (b := b)
      (fun z => by rw [hlift, hs]) z z'
  have hfaceNe : ∀ j : Fin (m + 3), j ≠ 0 →
      ∀ z, τ (StdSimplex.map j.succAbove z) = e := fun j hj z => by
    rw [hface j z (.single 0), map_single, Fin.succAbove_ne_zero_zero hj, hv0]
  have hv1 : τ (.single 1) = e := by
    have := hfaceNe 2 (by simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]) (.single 1)
    rwa [map_single] at this
  refine ⟨τ, hlift, fun j z => ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [hface 0 z (.single 0), map_single]
    exact hv1
  · exact hfaceNe j hj z

end Lift

/-! ### Pointed singular simplices -/

section Simplicial

variable {E B : TopCat.{0}}

lemma toSSetObjEquiv_map_apply (g : E ⟶ B) {n : ℕ} (s : (toSSet.obj E) _⦋n⦌)
    (z : StdSimplex ℝ (Fin (n + 1))) :
    B.toSSetObjEquiv _ ((toSSet.map g).app _ s) z = g (E.toSSetObjEquiv _ s z) := rfl

lemma toSSetObjEquiv_const_apply {n : ℕ} (x : (toSSet.obj B) _⦋0⦌)
    (z : StdSimplex ℝ (Fin (n + 1))) :
    B.toSSetObjEquiv _ (yonedaEquiv (const x : Δ[n] ⟶ toSSet.obj B)) z = toSSetObj₀Equiv x := by
  change B.toSSetObjEquiv _ x (StdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) z) =
    B.toSSetObjEquiv _ x default
  congr 1
  exact Subsingleton.elim _ _

lemma toSSetObj₀Equiv_map (g : E ⟶ B) (x : (toSSet.obj E) _⦋0⦌) :
    toSSetObj₀Equiv ((toSSet.map g).app _ x) = g (toSSetObj₀Equiv x) := rfl

/-- The faces of a pointed simplex, read as continuous maps, are constant. -/
lemma ptSimplex_face_apply {n : ℕ} {x : (toSSet.obj B) _⦋0⦌}
    (f : (toSSet.obj B).PtSimplex (n + 1) x) (j : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))) :
    B.toSSetObjEquiv _ (yonedaEquiv f.map) (StdSimplex.map j.succAbove z) = toSSetObj₀Equiv x := by
  change B.toSSetObjEquiv _ ((toSSet.obj B).δ j (yonedaEquiv f.map)) z = _
  rw [← yonedaEquiv_δ_comp, PtSimplex.δ_map, toSSetObjEquiv_const_apply]

/-- A singular simplex with all faces constant at `e` is a pointed simplex. -/
def ptOfCont {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 2)), E)) (e : E)
    (hs : ∀ (j : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))), s (StdSimplex.map j.succAbove z) = e) :
    (toSSet.obj E).PtSimplex (n + 1) (pt e) :=
  ptSimplexOfδ (yonedaEquiv.symm ((E.toSSetObjEquiv _).symm s)) (fun j => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply (E.toSSetObjEquiv _).injective
    ext z
    rw [toSSetObjEquiv_const_apply]
    change s (StdSimplex.map j.succAbove z) = _
    rw [hs]
    rfl)

/-- **Homotopy classes descend along a covering map.** If `p : E → B` is a surjective covering
map and the pointed `(n + 2)`-simplices of `Sing E` have trivial homotopy classes at every vertex,
the same holds for `Sing B`. -/
theorem subsingleton_homotopyClasses_of_covering (g : E ⟶ B) (cov : IsCoveringMap g)
    (hsurj : Function.Surjective g) (n : ℕ)
    (hE : ∀ y : (toSSet.obj E) _⦋0⦌, Subsingleton (HomotopyClasses (toSSet.obj E) (n + 2) y))
    (x : (toSSet.obj B) _⦋0⦌) : Subsingleton (HomotopyClasses (toSSet.obj B) (n + 2) x) := by
  obtain ⟨e, he⟩ := hsurj (toSSetObj₀Equiv x)
  have hx : x = (toSSet.map g).app _ (pt e) := by
    apply toSSetObj₀Equiv.injective
    rw [toSSetObj₀Equiv_map, pt, Equiv.apply_symm_apply, he]
  subst hx
  rw [subsingleton_homotopyClasses_iff]
  intro f
  obtain ⟨τ, hτ, hτf⟩ := exists_lift_of_faces_const cov
    (B.toSSetObjEquiv _ (yonedaEquiv f.map)) (b := g e)
    (fun j z => by rw [ptSimplex_face_apply]; rfl) e rfl
  let f' := ptOfCont τ e hτf
  have hf : Based.pushPt (toSSet.map g) f' = f := by
    apply RelativeMorphism.ext
    apply yonedaEquiv.injective
    apply (B.toSSetObjEquiv _).injective
    ext z
    change g ((E.toSSetObjEquiv _) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((E.toSSetObjEquiv _).symm τ)))
      z) = _
    simp only [Equiv.apply_symm_apply]
    exact hτ z
  have hc : Based.pushPt (toSSet.map g) (RelativeMorphism.const : (toSSet.obj E).PtSimplex (n + 2) (pt e)) =
      RelativeMorphism.const := by
    apply RelativeMorphism.ext
    exact const_comp _ _
  obtain ⟨ρ⟩ := (subsingleton_homotopyClasses_iff.1 (hE (pt e))) f'
  have := Based.pushRel (toSSet.map g) ρ
  rw [hf, hc] at this
  exact ⟨this⟩

end Simplicial

/-! ### The circle -/

/-- The circle `S¹ = {z : ℂ | ‖z‖ = 1}` (Mathlib's `Circle`). -/
abbrev S1 : TopCat.{0} := TopCat.of Circle

/-- The universal cover `ℝ → S¹`, `t ↦ exp (i t)`. -/
def expHom : TopCat.of ℝ ⟶ S1 := TopCat.ofHom Circle.exp

lemma coe_expHom : (⇑(ConcreteCategory.hom expHom) : ℝ → Circle) = ⇑Circle.exp := rfl

lemma isCoveringMap_expHom : IsCoveringMap ⇑(ConcreteCategory.hom expHom) := by
  rw [coe_expHom]; exact Circle.isCoveringMap_exp

lemma surjective_expHom : Function.Surjective ⇑(ConcreteCategory.hom expHom) := by
  rw [coe_expHom]; exact Circle.exp_surjective

/-- `Sing ℝ` has trivial homotopy classes in every degree (it is simplicially contractible). -/
theorem subsingleton_homotopyClasses_real (k : ℕ) (y : (toSSet.obj (TopCat.of ℝ)) _⦋0⦌) :
    Subsingleton (HomotopyClasses (toSSet.obj (TopCat.of ℝ)) k y) :=
  (forall_extends_iff_subsingleton.1
    (isContractibleKan_iff_forall_extends.1
      ((simpliciallyContractible_toSSet (TopCat.of ℝ)).isContractibleKan) (k + 1))) y

/-- **`πₙ (Sing S¹) = 0` for `n ≥ 2`**, through the universal cover `ℝ → S¹`: at every vertex,
every pointed `(n + 2)`-simplex of `Sing S¹` is homotopic to the constant one. -/
theorem subsingleton_homotopyClasses_circle (n : ℕ) (x : (toSSet.obj S1) _⦋0⦌) :
    Subsingleton (HomotopyClasses (toSSet.obj S1) (n + 2) x) :=
  subsingleton_homotopyClasses_of_covering expHom isCoveringMap_expHom surjective_expHom n
    (fun y => subsingleton_homotopyClasses_real (n + 2) y) x

/-- **`π₂` of the based singular circle vanishes** (and every `πₙ`, `n ≥ 2`): for the
based-vertex singular subcomplex `S(S¹, z)` at any point `z`. -/
theorem subsingleton_homotopyClasses_basedCircle (n : ℕ) (z : S1) :
    Subsingleton (HomotopyClasses (basedSingular S1 z) (n + 1 + 1) (basePt (pt z))) := by
  have := subsingleton_homotopyClasses_circle n (pt z)
  exact (basedSingular_homotopyClassesEquiv S1 z (n + 1)).subsingleton_congr.2 this

end CoveringLift

end NaturalCoherence
