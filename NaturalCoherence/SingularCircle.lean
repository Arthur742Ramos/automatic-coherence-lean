import NaturalCoherence.SingularLoops

/-!
# `π₁ (Sing S¹)` is the topological fundamental group of the circle

For Mathlib's unit circle `S¹ = Circle ⊆ ℂ` and any point `t₀`:

* `relStruct₀_of_homotopic`: two pointed singular loops of `Sing S¹` at `t₀` whose loops are path
  homotopic are related by a singular triangle (`PtSimplex.RelStruct₀`). Proof through the
  universal cover `Circle.exp : ℝ → S¹`: lift both loops from a point `r` over `t₀`
  (`IsCoveringMap.liftPath`); homotopic loops have lifts with the same endpoint
  (`liftPath_apply_one_eq_of_homotopicRel`); the three edges (lift of `f`, lift of `g`, constant)
  form a boundary `∂Δ[2] ⟶ Sing ℝ`, which extends because `Sing ℝ` is a contractible Kan
  complex; pushing the triangle down along `Sing exp` gives the relation.
* `toFundamentalGroup_circle_bijective`: the transfer map of `SingularLoops.lean`,
  `HomotopyClasses (Sing S¹) 1 (pt t₀) → FundamentalGroup S¹ t₀`, is a bijection;
  `circlePi1Equiv`.
* `circlePi1EquivMul`: composed with Mathlib's `IsAddQuotientCoveringMap.fundamentalGroupEquiv` for
  `Circle.exp` (deck group `ℤ ∙ 2π`), the simplicial `π₁` of `Sing S¹` at `t₀` is in bijection with
  the (multiplicative, opposite) group `ℤ ∙ 2π ≅ ℤ`.
* `basedCirclePi1Equiv`: the same for the based singular subcomplex `S(S¹, t₀)`.

The simplicial classes carry no group law in this repository (`HomotopyClasses` is a set), so
these are bijections of sets; the group structure is the one transported from Mathlib.
-/

open CategoryTheory Simplicial SSet TopCat Convexity
open scoped unitInterval

noncomputable section

namespace NaturalCoherence

namespace SingularCircle

open Geometric Based IntervalExample CoveringLift SingularLoops

/-- The edge of `Sing ℝ` of a continuous map on the `1`-simplex. -/
def edgeOf (c : C(StdSimplex ℝ (Fin 2), ℝ)) : Δ[1] ⟶ toSSet.obj (TopCat.of ℝ) :=
  SSet.yonedaEquiv.symm (((TopCat.of ℝ).toSSetObjEquiv _).symm c)

lemma cont_edgeOf (c : C(StdSimplex ℝ (Fin 2), ℝ)) (w : StdSimplex ℝ (Fin 2)) :
    cont (edgeOf c) w = c w := by
  change (TopCat.of ℝ).toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)) w = _
  simp only [Equiv.apply_symm_apply]

lemma cont_comp {E B : TopCat.{0}} {n : ℕ} (m : Δ[n] ⟶ toSSet.obj E) (h : E ⟶ B)
    (z : StdSimplex ℝ (Fin (n + 1))) : cont (m ≫ toSSet.map h) z = h (cont m z) := rfl

lemma cont_δ_comp {T : TopCat.{0}} {n : ℕ} (j : Fin (n + 2)) (m : Δ[n + 1] ⟶ toSSet.obj T)
    (z : StdSimplex ℝ (Fin (n + 1))) :
    cont (stdSimplex.δ j ≫ m) z = cont m (StdSimplex.map j.succAbove z) :=
  (cont_face j rfl z).symm

lemma single_eq (z : StdSimplex ℝ (Fin 1)) : z = .single 0 := Subsingleton.elim _ _

variable {t₀ : S1}

/-- The lift from `r` of a pointed loop of `Sing S¹`, as a continuous map on the `1`-simplex. -/
def liftC (f : (toSSet.obj S1).PtSimplex 1 (pt t₀)) (r : ℝ) (hr : Circle.exp r = t₀) :
    C(StdSimplex ℝ (Fin 2), ℝ) :=
  (Circle.isCoveringMap_exp.liftPath (loopOf f).toContinuousMap r (by simp [hr])).comp
    ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩

lemma liftC_apply (f : (toSSet.obj S1).PtSimplex 1 (pt t₀)) (r : ℝ) (hr : Circle.exp r = t₀)
    (w : StdSimplex ℝ (Fin 2)) :
    liftC f r hr w = Circle.isCoveringMap_exp.liftPath (loopOf f).toContinuousMap r
      (by simp [hr]) (StdSimplex.homeomorphI w) := rfl

lemma exp_liftC (f : (toSSet.obj S1).PtSimplex 1 (pt t₀)) (r : ℝ) (hr : Circle.exp r = t₀)
    (w : StdSimplex ℝ (Fin 2)) : Circle.exp (liftC f r hr w) = cont f.map w := by
  rw [liftC_apply]
  have := congrFun (Circle.isCoveringMap_exp.liftPath_lifts (loopOf f).toContinuousMap r
    (by simp [hr])) (StdSimplex.homeomorphI w)
  rw [Function.comp_apply] at this
  rw [this]
  change loopOf f _ = _
  rw [loopOf_apply, seg, Homeomorph.symm_apply_apply]

lemma liftC_zero (f : (toSSet.obj S1).PtSimplex 1 (pt t₀)) (r : ℝ) (hr : Circle.exp r = t₀) :
    liftC f r hr (.single 0) = r := by
  rw [liftC_apply, StdSimplex.homeomorphI_single_zero, IsCoveringMap.liftPath_zero]

/-- **Homotopic singular loops on the circle are simplicially related.** -/
theorem relStruct₀_of_homotopic {f g : (toSSet.obj S1).PtSimplex 1 (pt t₀)}
    (h : (loopOf f).Homotopic (loopOf g)) : Nonempty (PtSimplex.RelStruct₀ f g) := by
  obtain ⟨r, hr⟩ := Circle.exp_surjective t₀
  have hend : liftC f r hr (.single 1) = liftC g r hr (.single 1) := by
    rw [liftC_apply, liftC_apply, StdSimplex.homeomorphI_single_one]
    exact Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h r _ _
  let C : C(StdSimplex ℝ (Fin 2), ℝ) := ContinuousMap.const _ r
  let F : Fin 3 → (Δ[1] ⟶ toSSet.obj (TopCat.of ℝ)) :=
    ![edgeOf (liftC f r hr), edgeOf (liftC g r hr), edgeOf C]
  have hF : boundary.IsCompatible F := by
    rw [boundary.isCompatible_iff]
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp only [Fin.lt_def] at hjk <;> (try omega) <;>
      apply cont_injective <;> intro z
    · change cont (stdSimplex.δ 0 ≫ edgeOf (liftC f r hr)) z =
        cont (stdSimplex.δ 0 ≫ edgeOf (liftC g r hr)) z
      rw [cont_δ_comp, cont_δ_comp, cont_edgeOf, cont_edgeOf, single_eq z, map_single]
      exact hend
    · change cont (stdSimplex.δ 1 ≫ edgeOf (liftC f r hr)) z = cont (stdSimplex.δ 0 ≫ edgeOf C) z
      rw [cont_δ_comp, cont_δ_comp, cont_edgeOf, cont_edgeOf, single_eq z, map_single]
      exact liftC_zero f r hr
    · change cont (stdSimplex.δ 1 ≫ edgeOf (liftC g r hr)) z = cont (stdSimplex.δ 1 ≫ edgeOf C) z
      rw [cont_δ_comp, cont_δ_comp, cont_edgeOf, cont_edgeOf, single_eq z, map_single]
      exact liftC_zero g r hr
  obtain ⟨τ, hτ⟩ := (isContractibleKan_iff_forall_extends.1
    ((simpliciallyContractible_toSSet (TopCat.of ℝ)).isContractibleKan)) 2 hF.desc
  have hface : ∀ j, stdSimplex.δ j ≫ τ = F j := fun j => by
    rw [← boundary.ι_ι, Category.assoc, hτ, hF.ι_desc]
  have hdown : ∀ (j : Fin 3) (m : Δ[1] ⟶ toSSet.obj S1),
      (∀ z, Circle.exp (cont (F j) z) = cont m z) →
        stdSimplex.δ j ≫ τ ≫ toSSet.map expHom = m := fun j m hm => by
    apply cont_injective
    intro z
    rw [← Category.assoc, hface, cont_comp]
    exact hm z
  exact ⟨{
    map := τ ≫ toSSet.map expHom
    δ_castSucc_map := hdown 0 f.map (fun z => by
      change Circle.exp (cont (edgeOf (liftC f r hr)) z) = _
      rw [cont_edgeOf, exp_liftC])
    δ_succ_map := hdown 1 g.map (fun z => by
      change Circle.exp (cont (edgeOf (liftC g r hr)) z) = _
      rw [cont_edgeOf, exp_liftC])
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => by
      obtain rfl : j = 2 := by
        fin_cases j <;> simp_all [Fin.lt_def]
      exact hdown 2 _ (fun z => by
        change Circle.exp (cont (edgeOf C) z) = _
        rw [cont_edgeOf, cont_const]
        exact hr) }⟩

/-- **The transfer `π₁ (Sing S¹, t₀) → π₁ (S¹, t₀)` is a bijection.** -/
theorem toFundamentalGroup_circle_bijective (t₀ : S1) :
    Function.Bijective (toFundamentalGroup S1 t₀) := by
  refine ⟨fun a b hab => ?_, toFundamentalGroup_surjective S1 t₀⟩
  induction a using Quot.ind with | mk f =>
  induction b using Quot.ind with | mk g =>
  have h1 := congrArg FundamentalGroup.toPath hab
  have h2 : (loopOf f).Homotopic (loopOf g) := Path.Homotopic.Quotient.exact h1
  obtain ⟨ρ⟩ := relStruct₀_of_homotopic h2
  exact Quot.sound ⟨ρ⟩

/-- `π₁ (Sing S¹, t₀) ≃ π₁ (S¹, t₀)`. -/
def circlePi1Equiv (t₀ : S1) : HomotopyClasses (toSSet.obj S1) 1 (pt t₀) ≃ FundamentalGroup S1 t₀ :=
  Equiv.ofBijective _ (toFundamentalGroup_circle_bijective t₀)

/-- **`π₁ (Sing S¹, t₀)` is in bijection with the deck group `ℤ ∙ 2π` of `exp : ℝ → S¹`**, through
Mathlib's computation of the fundamental group of the base of a simply connected quotient
covering. -/
def circlePi1EquivMul (t₀ : S1) (e : Circle.exp ⁻¹' {t₀}) :
    HomotopyClasses (toSSet.obj S1) 1 (pt t₀) ≃
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
  (circlePi1Equiv t₀).trans
    (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).toEquiv

/-- The same for the based singular subcomplex `S(S¹, t₀)`. -/
def basedCirclePi1Equiv (t₀ : S1) :
    HomotopyClasses (basedSingular S1 t₀) 1 (basePt (pt t₀)) ≃ FundamentalGroup S1 t₀ :=
  (basedSingular_homotopyClassesEquiv S1 t₀ 0).trans (circlePi1Equiv t₀)

end SingularCircle

end NaturalCoherence
