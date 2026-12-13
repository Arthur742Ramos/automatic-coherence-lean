import NaturalCoherence.CoveringLift

/-!
# Based singular loops and Mathlib's fundamental group

For a topological space `T` and `t₀ ∈ T`, the pointed `1`-simplices of `Sing T` at `t₀` are
exactly the loops at `t₀`, and the simplicial homotopy relation on them maps into path homotopy:

* `loopEquiv T t₀ : (Sing T).PtSimplex 1 (pt t₀) ≃ Path t₀ t₀` (**based singular loop mapping
  equivalence**). The parametrisation is Mathlib's `StdSimplex.homeomorphI` (a point of the
  `1`-simplex goes to its weight at the vertex `1`).
* `basedLoopEquiv T t₀`: the same for the based singular subcomplex `S(T, t₀)`, through
  `Based.pullPt`/`pushB`.
* `homotopic_of_relStruct₀`: a `PtSimplex.RelStruct₀ f g` (a singular triangle with faces
  `d₀ = f`, `d₁ = g`, `d₂ = const`) gives a path homotopy `loop g ≃ loop f` rel endpoints. The
  homotopy is the triangle restricted to the segments `u ↦ ((1 - u)(1 - s), u (1 - s), s)`.
* `toFundamentalGroup : HomotopyClasses (Sing T) 1 (pt t₀) → FundamentalGroup T t₀`, the
  **transfer to the topological fundamental group**, well defined by the previous item, and
  `toFundamentalGroup_surjective`.

The converse (a path homotopy gives a simplicial `RelStruct₀`) is proved here only for the
circle, through the universal cover (`SingularCircle.lean`); in general it would need the
construction of a singular triangle from a homotopy of loops, which is not done.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace SingularLoops

open Geometric Based IntervalExample CoveringLift

/-! ### Points of the topological `1`- and `2`-simplices -/

/-- The point of the `1`-simplex with weights `(1 - s, s)`. -/
def seg (s : I) : StdSimplex ℝ (Fin 2) := StdSimplex.homeomorphI.symm s

lemma seg_weights_one (s : I) : (seg s).weights 1 = s := by
  rw [← StdSimplex.homeomorphI_apply_coe, seg, Homeomorph.apply_symm_apply]

lemma seg_weights_zero (s : I) : (seg s).weights 0 = 1 - s := by
  have := weights_two (seg s)
  rw [seg_weights_one] at this
  linarith

lemma continuous_seg : Continuous seg := StdSimplex.homeomorphI.symm.continuous

lemma seg_zero : seg 0 = .single 0 := StdSimplex.homeomorphI_symm_zero

lemma seg_one : seg 1 = .single 1 := StdSimplex.homeomorphI_symm_one

/-- The point of the `2`-simplex with weights `(a, b, c)`. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![a, b, c]
  nonneg i := by fin_cases i <;> simpa
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa [Fin.sum_univ_three] using h

@[simp] lemma mk3_weights_zero (a b c : ℝ) (ha hb hc h) :
    (mk3 a b c ha hb hc h).weights 0 = a := rfl
@[simp] lemma mk3_weights_one (a b c : ℝ) (ha hb hc h) :
    (mk3 a b c ha hb hc h).weights 1 = b := rfl
@[simp] lemma mk3_weights_two (a b c : ℝ) (ha hb hc h) :
    (mk3 a b c ha hb hc h).weights 2 = c := rfl

lemma ext3 {w w' : StdSimplex ℝ (Fin 3)} (h0 : w.weights 0 = w'.weights 0)
    (h1 : w.weights 1 = w'.weights 1) (h2 : w.weights 2 = w'.weights 2) : w = w' := by
  ext i
  fin_cases i <;> assumption

/-- The point `((1 - u)(1 - s), u (1 - s), s)`. -/
def triPt (u s : I) : StdSimplex ℝ (Fin 3) :=
  mk3 ((1 - u) * (1 - s)) (u * (1 - s)) s
    (mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 s.2.2))
    (mul_nonneg u.2.1 (sub_nonneg.2 s.2.2)) s.2.1 (by ring)

lemma continuous_triPt : Continuous fun us : I × I => triPt us.1 us.2 := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun us : I × I => (1 - (us.1 : ℝ)) * (1 - us.2); fun_prop
  · change Continuous fun us : I × I => (us.1 : ℝ) * (1 - us.2); fun_prop
  · change Continuous fun us : I × I => (us.2 : ℝ); fun_prop

lemma triPt_zero (s : I) : triPt 0 s = StdSimplex.map (Fin.succAbove (1 : Fin 3)) (seg s) := by
  apply ext3
  · rw [show (0 : Fin 3) = Fin.succAbove 1 0 from rfl, map_weights_succAbove]
    simp [triPt, seg_weights_zero]
  · rw [map_weights_self]; simp [triPt]
  · rw [show (2 : Fin 3) = Fin.succAbove 1 1 from rfl, map_weights_succAbove]
    simp [triPt, seg_weights_one]

lemma triPt_one (s : I) : triPt 1 s = StdSimplex.map (Fin.succAbove (0 : Fin 3)) (seg s) := by
  apply ext3
  · rw [map_weights_self]; simp [triPt]
  · rw [show (1 : Fin 3) = Fin.succAbove 0 0 from rfl, map_weights_succAbove]
    simp [triPt, seg_weights_zero]
  · rw [show (2 : Fin 3) = Fin.succAbove 0 1 from rfl, map_weights_succAbove]
    simp [triPt, seg_weights_one]

lemma triPt_left (u : I) : triPt u 0 = StdSimplex.map (Fin.succAbove (2 : Fin 3)) (seg u) := by
  apply ext3
  · rw [show (0 : Fin 3) = Fin.succAbove 2 0 from rfl, map_weights_succAbove]
    simp [triPt, seg_weights_zero]
  · have := map_weights_succAbove (2 : Fin 3) (seg u) 1
    rw [seg_weights_one] at this
    exact this.symm ▸ by simp [triPt]
  · rw [map_weights_self]; simp [triPt]

lemma triPt_right (u : I) : triPt u 1 = StdSimplex.map (Fin.succAbove (0 : Fin 3)) (seg 1) := by
  rw [← triPt_one]
  apply ext3 <;> simp [triPt]

/-! ### Singular simplices as continuous maps -/

variable {T : TopCat.{0}}

/-- The continuous map underlying a simplex `Δ[n] ⟶ Sing T`. -/
def cont {n : ℕ} (m : Δ[n] ⟶ toSSet.obj T) : C(StdSimplex ℝ (Fin (n + 1)), T) :=
  T.toSSetObjEquiv _ (yonedaEquiv m)

lemma cont_face {n : ℕ} {m : Δ[n + 1] ⟶ toSSet.obj T} {m' : Δ[n] ⟶ toSSet.obj T}
    (j : Fin (n + 2)) (h : stdSimplex.δ j ≫ m = m') (z : StdSimplex ℝ (Fin (n + 1))) :
    cont m (StdSimplex.map j.succAbove z) = cont m' z := by
  change T.toSSetObjEquiv _ ((toSSet.obj T).δ j (yonedaEquiv m)) z = _
  rw [← yonedaEquiv_δ_comp, h]
  rfl

lemma cont_const {n : ℕ} (t₀ : T) (z : StdSimplex ℝ (Fin (n + 1))) :
    cont (const (pt t₀) : Δ[n] ⟶ toSSet.obj T) z = t₀ := by
  rw [cont, toSSetObjEquiv_const_apply, pt, Equiv.apply_symm_apply]

lemma cont_injective {n : ℕ} {m m' : Δ[n] ⟶ toSSet.obj T} (h : ∀ z, cont m z = cont m' z) :
    m = m' := by
  apply yonedaEquiv.injective
  apply (T.toSSetObjEquiv _).injective
  ext z
  exact h z

/-! ### Loops -/

variable {t₀ : T}

lemma ptSimplex_vertex (f : (toSSet.obj T).PtSimplex 1 (pt t₀)) (k : Fin 2) :
    cont f.map (.single k) = t₀ := by
  have := ptSimplex_face_apply f (1 - k) (.single 0)
  rw [map_single] at this
  have hk : (1 - k).succAbove 0 = k := by fin_cases k <;> rfl
  rw [hk] at this
  rw [cont, this, pt, Equiv.apply_symm_apply]

/-- The loop at `t₀` of a pointed `1`-simplex. -/
def loopOf (f : (toSSet.obj T).PtSimplex 1 (pt t₀)) : Path t₀ t₀ where
  toFun s := cont f.map (seg s)
  continuous_toFun := (cont f.map).continuous.comp continuous_seg
  source' := by simp only [seg_zero, ptSimplex_vertex]
  target' := by simp only [seg_one, ptSimplex_vertex]

lemma loopOf_apply (f : (toSSet.obj T).PtSimplex 1 (pt t₀)) (s : I) :
    loopOf f s = cont f.map (seg s) := rfl

/-- The pointed `1`-simplex of a loop. -/
def ofLoop (γ : Path t₀ t₀) : (toSSet.obj T).PtSimplex 1 (pt t₀) :=
  ptOfCont (n := 0) (γ.toContinuousMap.comp ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩) t₀
    (fun j z => by
      rw [Subsingleton.elim z (.single 0), map_single]
      change γ (StdSimplex.homeomorphI _) = t₀
      fin_cases j
      · change γ (StdSimplex.homeomorphI (.single 1)) = t₀
        rw [StdSimplex.homeomorphI_single_one, γ.target]
      · change γ (StdSimplex.homeomorphI (.single 0)) = t₀
        rw [StdSimplex.homeomorphI_single_zero, γ.source])

lemma cont_ofLoop (γ : Path t₀ t₀) (w : StdSimplex ℝ (Fin 2)) :
    cont (ofLoop γ).map w = γ (StdSimplex.homeomorphI w) := by
  change T.toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((T.toSSetObjEquiv _).symm _))) w = _
  simp only [Equiv.apply_symm_apply]
  rfl

/-- **Based singular loop mapping equivalence**: pointed `1`-simplices of `Sing T` at `t₀` are
exactly the loops at `t₀`. -/
def loopEquiv (T : TopCat.{0}) (t₀ : T) : (toSSet.obj T).PtSimplex 1 (pt t₀) ≃ Path t₀ t₀ where
  toFun := loopOf
  invFun := ofLoop
  left_inv f := by
    apply RelativeMorphism.ext
    apply cont_injective
    intro w
    rw [cont_ofLoop, loopOf_apply, seg, Homeomorph.symm_apply_apply]
  right_inv γ := by
    ext s
    rw [loopOf_apply, cont_ofLoop, seg, Homeomorph.apply_symm_apply]

/-- The same for the based singular subcomplex `S(T, t₀)`. -/
def basedLoopEquiv (T : TopCat.{0}) (t₀ : T) :
    (basedSingular T t₀).PtSimplex 1 (basePt (pt t₀)) ≃ Path t₀ t₀ :=
  { toFun := fun f => loopOf (pushB f)
    invFun := fun γ => pullPt (ofLoop γ)
    left_inv := fun f =>
      (congrArg pullPt ((loopEquiv T t₀).left_inv (pushB f))).trans (pullPt_pushPt f)
    right_inv := fun γ =>
      (congrArg loopOf (pushPt_pullPt (ofLoop γ))).trans ((loopEquiv T t₀).right_inv γ) }

/-! ### Simplicial homotopies are path homotopies -/

/-- A singular triangle `d₀ = f`, `d₁ = g`, `d₂ = const` gives a path homotopy from the loop of
`g` to the loop of `f`. -/
def homotopyOfRelStruct₀ {f g : (toSSet.obj T).PtSimplex 1 (pt t₀)}
    (ρ : PtSimplex.RelStruct₀ f g) : Path.Homotopy (loopOf g) (loopOf f) where
  toFun us := cont ρ.map (triPt us.1 us.2)
  continuous_toFun := (cont ρ.map).continuous.comp continuous_triPt
  map_zero_left s := by
    change cont ρ.map (triPt 0 s) = cont g.map (seg s)
    rw [triPt_zero, cont_face (1 : Fin 3) ρ.δ_succ_map]
  map_one_left s := by
    change cont ρ.map (triPt 1 s) = cont f.map (seg s)
    rw [triPt_one, cont_face (0 : Fin 3) ρ.δ_castSucc_map]
  prop' u s hs := by
    change cont ρ.map (triPt u s) = cont g.map (seg s)
    rcases hs with rfl | hs
    · rw [triPt_left, cont_face (2 : Fin 3) (ρ.δ_map_of_gt 2 (by decide)), cont_const, seg_zero,
        ptSimplex_vertex]
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [triPt_right, cont_face (0 : Fin 3) ρ.δ_castSucc_map, seg_one, ptSimplex_vertex, ptSimplex_vertex]

theorem homotopic_of_relStruct₀ {f g : (toSSet.obj T).PtSimplex 1 (pt t₀)}
    (ρ : PtSimplex.RelStruct₀ f g) : (loopOf f).Homotopic (loopOf g) :=
  ⟨(homotopyOfRelStruct₀ ρ).symm⟩

/-- **Transfer to the topological fundamental group.** -/
def toFundamentalGroup (T : TopCat.{0}) (t₀ : T) :
    HomotopyClasses (toSSet.obj T) 1 (pt t₀) → FundamentalGroup T t₀ :=
  Quot.lift (fun f => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf f)))
    (fun _ _ ⟨ρ⟩ => congrArg _ (Path.Homotopic.Quotient.eq.2 (homotopic_of_relStruct₀ ρ)))

lemma toFundamentalGroup_mk (f : (toSSet.obj T).PtSimplex 1 (pt t₀)) :
    toFundamentalGroup T t₀ (HomotopyClasses.mk f) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf f)) := rfl

theorem toFundamentalGroup_surjective (T : TopCat.{0}) (t₀ : T) :
    Function.Surjective (toFundamentalGroup T t₀) := by
  intro γ
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  refine ⟨HomotopyClasses.mk (ofLoop p), ?_⟩
  rw [toFundamentalGroup_mk]
  have : loopOf (ofLoop p) = p := (loopEquiv T t₀).right_inv p
  rw [this, hp]

end SingularLoops

end NaturalCoherence
