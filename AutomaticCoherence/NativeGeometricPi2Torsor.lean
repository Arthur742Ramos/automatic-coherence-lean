module

public import Mathlib
public import AutomaticCoherence.GeometricPathBicategory
public import AutomaticCoherence.NativeSingularTriangleClassFullness
public import AutomaticCoherence.NativeGeometricLocalFunctor

@[expose] public section

/-!
# Parallel comparison classes form a torsor for `π₂` of the carrier

Let `X` be a topological space and `p q : Path a b` two parallel paths. The *comparison
classes* from `p` to `q` are the morphisms `PObj p ⟶ PObj q` of the fundamental groupoid of
the endpoint-fixed path space, i.e. path homotopies rel endpoints up to homotopy.

The group acting is `LoopPi2 a = FundamentalGroup (Path a a) (Path.refl a)`, the fundamental
group of the based loop space at the constant loop, i.e. `π₁(Ω(X, a)) = π₂(X, a)`. It is a
different object from any comparison set: its elements are classes of homotopies from the
constant loop at `a` to itself, and nothing about `p, q` enters its definition.

The action is explicit (`act`): `γ • θ = θ ≫ whiskerEnd q γ`, where
`whiskerEnd q γ = λ⁻¹ ≫ horizontal γ (𝟙 q) ≫ λ` is the right whiskering of `γ` by `q`,
conjugated by the left unitor `λ = [reflTrans q]`.

* `act_one`, `act_mul`: it is an action; `act_comp_left`: it commutes with precomposition;
  `act_eq_whisker_left`: it can equally be applied at the source `p` (interchange).
* `whiskerEnd_bijective`: whiskering by a path is a bijection on automorphism classes. This is
  the nontrivial input; it is proved from the ambient path bicategory `pathBicategory`:
  postcomposition with `q` is an equivalence of hom-categories with inverse postcomposition
  with `q.symm`.
* `act_free`, `act_transitive`, `existsUnique_act`: the action is free and transitive, so a
  nonempty comparison set is a torsor.
* `diff θ' θ`: the unique element with `diff θ' θ • θ = θ'`. `diff_eq_one_iff`:
  `diff θ' θ = 1 ↔ θ' = θ`. `diff_trans`, `diff_self`, `diff_symm`: cocycle identities.
* `refEquiv θ : LoopPi2 a ≃ (PObj p ⟶ PObj q)`, `g ↦ g • θ`, and `refEquiv_change`: changing
  the reference `θ` to `θ'` multiplies by `diff θ θ'` on the right.

`pi2MulEquiv a : π_ 2 X a ≃* LoopPi2 a` identifies the acting group with Mathlib's second
homotopy group (`HomotopyGroup.Pi 2`), via `homotopyGroupEquivFundamentalGroup` and the
homeomorphism `genLoopHomeoPath` between one-dimensional generalized loops and loops;
`actPi2`, `existsUnique_actPi2` restate the torsor for Mathlib's `π_ 2`.

For a native Kan complex `K` (namespace `KanComplex`) this is transported along the existing
native/geometric fixed-edge bijection `realizedTrackClassEquiv` (fullness plus reflection,
`NativeSingularTriangleClassFullness.lean`), with `X` the realization of `K` and the base
point the realized vertex `a`:

* `KanComplex.carrierPi2 a`, a `MulAction` on `VerticalClasses.Hom K p q`,
  `KanComplex.trackSmul_free`, `trackSmul_pretransitive`, `KanComplex.trackDiff`.
* **`KanComplex.trackDiff_eq_one_iff_path3`**: for native `2`-cells `η θ : Path2 p q`, the
  difference class of `[θ]` and `[η]` in `π₂` of the carrier at `a` is trivial iff there is
  one literal native `Path3 η θ`.
* `KanComplex.trackSmul_ofPath2_iff`: the action on representatives, read through the
  realized track classes.
-/

open CategoryTheory GenLoop
open scoped Topology Topology.Homotopy unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrack GeometricTrackClasses

namespace Pi2Torsor

universe u
variable {X : Type u} [TopologicalSpace X]

/-- `π₂(X, a)`, as the fundamental group of the based loop space `Path a a` at the constant
loop. -/
abbrev LoopPi2 (a : X) : Type u := FundamentalGroup (Path a a) (Path.refl a)

section Bicat

set_option warn.classDefReducibility false in
attribute [local instance] pathBicategory

/-- The vertex of the ambient path bicategory at a point. -/
abbrev V (x : X) : GeometricPathVertex X := ⟨x⟩

variable {a b : X}

/-- The unit of the hom-equivalence: `f ≫ f⁻¹ ≅ 𝟙`. -/
noncomputable def cancelIso (q : Path a b) :
    ((PObj q : V a ⟶ V b) ≫ (PObj q.symm : V b ⟶ V a)) ≅ 𝟙 (V a) :=
  geomIso (classOf (Path.Homotopy.reflTransSymm q).symm)

/-- The counit of the hom-equivalence: `f⁻¹ ≫ f ≅ 𝟙`. -/
noncomputable def cancelIso' (q : Path a b) :
    ((PObj q.symm : V b ⟶ V a) ≫ (PObj q : V a ⟶ V b)) ≅ 𝟙 (V b) :=
  geomIso (classOf (Path.Homotopy.reflSymmTrans q).symm)

/-- Postcomposition with a path is an equivalence of hom-categories of the ambient path
bicategory, with inverse postcomposition with the reversed path. -/
noncomputable def postEquivalence (q : Path a b) : (V a ⟶ V a) ≌ (V a ⟶ V b) :=
  CategoryTheory.Equivalence.mk (Bicategory.postcomp (V a) (PObj q : V a ⟶ V b))
    (Bicategory.postcomp (V a) (PObj q.symm : V b ⟶ V a))
    ((Bicategory.rightUnitorNatIso (V a) (V a)).symm ≪≫
      ((Bicategory.postcomposing (V a) (V a) (V a)).mapIso (cancelIso q)).symm ≪≫
      (Bicategory.associatorNatIsoLeft (V a) _ _).symm)
    (Bicategory.associatorNatIsoLeft (V a) _ _ ≪≫
      (Bicategory.postcomposing (V a) (V b) (V b)).mapIso (cancelIso' q) ≪≫
      Bicategory.rightUnitorNatIso (V a) (V b))

theorem postEquivalence_functor (q : Path a b) :
    (postEquivalence q).functor = Bicategory.postcomp (V a) (PObj q : V a ⟶ V b) := rfl

/-- Right whiskering by `q` is a bijection from the classes `refl a ⟶ refl a` onto the
classes `refl a · q ⟶ refl a · q`. -/
theorem horizontal_right_bijective (q : Path a b) :
    Function.Bijective (fun γ : PObj (Path.refl a) ⟶ PObj (Path.refl a) =>
      horizontal γ (𝟙 (PObj q))) := by
  have h := (postEquivalence q).fullyFaithfulFunctor.map_bijective (𝟙 (V a)) (𝟙 (V a))
  rw [postEquivalence_functor] at h
  exact h

end Bicat

variable {a b : X}

/-- The left unitor class `refl · q ⟶ q`. -/
noncomputable abbrev lunit (q : Path a b) : PObj ((Path.refl a).trans q) ⟶ PObj q :=
  classOf (Path.Homotopy.reflTrans q)

/-- Whiskering an automorphism class of the constant loop at `a` by `q`, conjugated back to
an automorphism class of `q` by the left unitor. -/
noncomputable def whiskerEnd (q : Path a b) (γ : PObj (Path.refl a) ⟶ PObj (Path.refl a)) :
    PObj q ⟶ PObj q :=
  Groupoid.inv (lunit q) ≫ horizontal γ (𝟙 (PObj q)) ≫ lunit q

theorem whiskerEnd_id (q : Path a b) : whiskerEnd q (𝟙 _) = 𝟙 _ := by
  simp [whiskerEnd, horizontal_id]

theorem whiskerEnd_comp (q : Path a b) (γ δ : PObj (Path.refl a) ⟶ PObj (Path.refl a)) :
    whiskerEnd q (γ ≫ δ) = whiskerEnd q γ ≫ whiskerEnd q δ := by
  have h := horizontal_comp γ δ (𝟙 (PObj q)) (𝟙 (PObj q))
  rw [Category.comp_id] at h
  simp [whiskerEnd, h]

/-- **Whiskering is bijective**: every automorphism class of `q` is the whiskering of exactly
one automorphism class of the constant loop at `a`. -/
theorem whiskerEnd_bijective (q : Path a b) : Function.Bijective (whiskerEnd q) := by
  have hc : Function.Bijective
      (fun m : PObj ((Path.refl a).trans q) ⟶ PObj ((Path.refl a).trans q) =>
        Groupoid.inv (lunit q) ≫ m ≫ lunit q) :=
    (Iso.homCongr (geomIso (lunit q)) (geomIso (lunit q))).bijective
  exact hc.comp (horizontal_right_bijective q)

/-- Interchange: whiskering at the source and at the target of a comparison agree. -/
theorem whisker_natural {p q : Path a b} (θ : PObj p ⟶ PObj q)
    (γ : PObj (Path.refl a) ⟶ PObj (Path.refl a)) :
    whiskerEnd p γ ≫ θ = θ ≫ whiskerEnd q γ := by
  have hL : lunit p ≫ θ = horizontal (𝟙 _) θ ≫ lunit q := by
    obtain ⟨H, rfl⟩ := morphism_has_track θ
    exact (ambient_left_natural H).symm
  have hx : horizontal γ (𝟙 (PObj p)) ≫ horizontal (𝟙 _) θ =
      horizontal (𝟙 _) θ ≫ horizontal γ (𝟙 (PObj q)) := by
    rw [← horizontal_comp, ← horizontal_comp]
    simp
  have hL' : ∀ {Z} (k : PObj q ⟶ Z), lunit p ≫ θ ≫ k = horizontal (𝟙 _) θ ≫ lunit q ≫ k := by
    intro Z k; rw [← Category.assoc, hL, Category.assoc]
  apply (cancel_epi (lunit p)).mp
  calc lunit p ≫ whiskerEnd p γ ≫ θ = horizontal γ (𝟙 (PObj p)) ≫ lunit p ≫ θ := by
          simp [whiskerEnd]
    _ = horizontal γ (𝟙 (PObj p)) ≫ horizontal (𝟙 _) θ ≫ lunit q := by rw [hL]
    _ = horizontal (𝟙 _) θ ≫ horizontal γ (𝟙 (PObj q)) ≫ lunit q := by
          rw [← Category.assoc, hx, Category.assoc]
    _ = lunit p ≫ θ ≫ whiskerEnd q γ := by rw [hL']; simp [whiskerEnd]

/-- The explicit action of `π₂(X, a)` on comparison classes `p ⟶ q`. -/
noncomputable def act {p q : Path a b} (γ : LoopPi2 a) (θ : PObj p ⟶ PObj q) :
    PObj p ⟶ PObj q :=
  θ ≫ whiskerEnd q γ.asHom

theorem act_def {p q : Path a b} (γ : LoopPi2 a) (θ : PObj p ⟶ PObj q) :
    act γ θ = θ ≫ Groupoid.inv (lunit q) ≫ horizontal γ.asHom (𝟙 (PObj q)) ≫ lunit q := rfl

/-- The action can be applied at the source instead of the target. -/
theorem act_eq_whisker_left {p q : Path a b} (γ : LoopPi2 a) (θ : PObj p ⟶ PObj q) :
    act γ θ = whiskerEnd p γ.asHom ≫ θ :=
  (whisker_natural θ γ.asHom).symm

theorem act_one {p q : Path a b} (θ : PObj p ⟶ PObj q) : act 1 θ = θ := by
  simp only [act]
  erw [whiskerEnd_id]
  exact Category.comp_id θ

theorem act_mul {p q : Path a b} (γ δ : LoopPi2 a) (θ : PObj p ⟶ PObj q) :
    act (γ * δ) θ = act γ (act δ θ) := by
  simp only [act]
  erw [whiskerEnd_comp]
  exact (Category.assoc _ _ _).symm

/-- The action commutes with composition on the left. -/
theorem act_comp_left {o p q : Path a b} (γ : LoopPi2 a) (κ : PObj o ⟶ PObj p)
    (θ : PObj p ⟶ PObj q) : act γ (κ ≫ θ) = κ ≫ act γ θ :=
  Category.assoc _ _ _

/-- The action, packaged as a `MulAction` (not registered as an instance: Mathlib already acts
by `End (PObj q)` on the same hom types, by plain composition). -/
@[reducible] noncomputable def mulAction (p q : Path a b) :
    MulAction (LoopPi2 a) (PObj p ⟶ PObj q) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

/-- An element of `π₂` is determined by the whiskered automorphism class. -/
theorem asHom_injective {γ δ : LoopPi2 a} (h : γ.asHom = δ.asHom) : γ = δ := by
  cases γ; cases δ; cases h; rfl

/-- **Freeness.** -/
theorem act_free {p q : Path a b} (γ : LoopPi2 a) (θ : PObj p ⟶ PObj q)
    (h : act γ θ = θ) : γ = 1 := by
  have h1 : whiskerEnd q γ.asHom = whiskerEnd q (𝟙 _) := by
    rw [whiskerEnd_id]
    apply (cancel_epi θ).mp
    simpa [act] using h
  exact asHom_injective ((whiskerEnd_bijective q).1 h1)

/-- **Transitivity.** -/
theorem act_transitive {p q : Path a b} (θ θ' : PObj p ⟶ PObj q) :
    ∃ γ : LoopPi2 a, act γ θ = θ' := by
  obtain ⟨m, hm⟩ := (whiskerEnd_bijective q).2 (Groupoid.inv θ ≫ θ')
  exact ⟨.of m, by simp [act, hm]⟩

/-- **Torsor**: between two comparison classes there is exactly one element of `π₂`. -/
theorem existsUnique_act {p q : Path a b} (θ θ' : PObj p ⟶ PObj q) :
    ∃! γ : LoopPi2 a, act γ θ = θ' := by
  obtain ⟨γ, hγ⟩ := act_transitive θ θ'
  refine ⟨γ, hγ, fun δ hδ => ?_⟩
  have : act (γ⁻¹ * δ) θ = θ := by
    rw [act_mul, hδ, ← hγ, ← act_mul, inv_mul_cancel, act_one]
  exact (inv_mul_eq_one.mp (act_free _ _ this)).symm

/-- The difference class: the unique element of `π₂` carrying `θ` to `θ'`. -/
noncomputable def diff {p q : Path a b} (θ' θ : PObj p ⟶ PObj q) : LoopPi2 a :=
  (act_transitive θ θ').choose

theorem diff_act {p q : Path a b} (θ' θ : PObj p ⟶ PObj q) : act (diff θ' θ) θ = θ' :=
  (act_transitive θ θ').choose_spec

theorem eq_diff_iff {p q : Path a b} (γ : LoopPi2 a) (θ' θ : PObj p ⟶ PObj q) :
    γ = diff θ' θ ↔ act γ θ = θ' :=
  ⟨fun h => h ▸ diff_act θ' θ,
    fun h => (existsUnique_act θ θ').unique h (diff_act θ' θ)⟩

theorem diff_act_self {p q : Path a b} (γ : LoopPi2 a) (θ : PObj p ⟶ PObj q) :
    diff (act γ θ) θ = γ :=
  ((eq_diff_iff γ _ θ).2 rfl).symm

/-- **Zero detection**: the difference class is trivial iff the comparison classes agree. -/
theorem diff_eq_one_iff {p q : Path a b} (θ' θ : PObj p ⟶ PObj q) :
    diff θ' θ = 1 ↔ θ' = θ := by
  rw [eq_comm, eq_diff_iff, act_one, eq_comm]

theorem diff_self {p q : Path a b} (θ : PObj p ⟶ PObj q) : diff θ θ = 1 :=
  (diff_eq_one_iff θ θ).2 rfl

/-- Cocycle identity. -/
theorem diff_trans {p q : Path a b} (θ'' θ' θ : PObj p ⟶ PObj q) :
    diff θ'' θ = diff θ'' θ' * diff θ' θ := by
  symm
  rw [eq_diff_iff, act_mul, diff_act, diff_act]

theorem diff_symm {p q : Path a b} (θ' θ : PObj p ⟶ PObj q) :
    diff θ θ' = (diff θ' θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← diff_trans, diff_self]

/-- The parametrization of the comparison classes by `π₂`, relative to a reference class. -/
noncomputable def refEquiv {p q : Path a b} (θ : PObj p ⟶ PObj q) :
    LoopPi2 a ≃ (PObj p ⟶ PObj q) where
  toFun γ := act γ θ
  invFun θ' := diff θ' θ
  left_inv γ := diff_act_self γ θ
  right_inv θ' := diff_act θ' θ

@[simp] theorem refEquiv_apply {p q : Path a b} (θ : PObj p ⟶ PObj q) (γ : LoopPi2 a) :
    refEquiv θ γ = act γ θ := rfl

@[simp] theorem refEquiv_symm_apply {p q : Path a b} (θ θ' : PObj p ⟶ PObj q) :
    (refEquiv θ).symm θ' = diff θ' θ := rfl

/-- **Changing the reference.** Parametrizing from `θ'` instead of `θ` multiplies on the right
by the difference class `diff θ' θ`. -/
theorem refEquiv_change {p q : Path a b} (θ θ' : PObj p ⟶ PObj q) (γ : LoopPi2 a) :
    refEquiv θ' γ = refEquiv θ (γ * diff θ' θ) := by
  simp [act_mul, diff_act]

theorem refEquiv_symm_change {p q : Path a b} (θ θ' ξ : PObj p ⟶ PObj q) :
    (refEquiv θ').symm ξ = (refEquiv θ).symm ξ * (diff θ' θ)⁻¹ := by
  simp only [refEquiv_symm_apply]
  rw [eq_mul_inv_iff_mul_eq, ← diff_trans]

/-! ### Comparison with Mathlib's `π₂` -/

set_option warn.classDefReducibility false in
/-- The other coordinate of `Fin 2`. -/
def uniqueNe (i : Fin 2) : Unique {j : Fin 2 // j ≠ i} where
  default := ⟨i.rev, by fin_cases i <;> decide⟩
  uniq := by
    rintro ⟨j, hj⟩
    apply Subtype.ext
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj

/-- One-dimensional generalized loops are homeomorphic to loops. -/
noncomputable def genLoopHomeoPath (i : Fin 2) (a : X) :
    Ω^ {j : Fin 2 // j ≠ i} X a ≃ₜ Path a a :=
  letI := uniqueNe i
  { genLoopEquivOfUnique {j : Fin 2 // j ≠ i} with
    continuous_toFun := by
      refine Path.continuous_uncurry_iff.1 ?_
      have hf : Continuous (fun p : Ω^ {j : Fin 2 // j ≠ i} X a =>
          (p.val.comp (⟨fun t _ => t, by fun_prop⟩ : C(I, I^{j : Fin 2 // j ≠ i})) : C(I, X))) :=
        (ContinuousMap.continuous_precomp _).comp continuous_subtype_val
      exact continuous_eval.comp (hf.prodMap continuous_id)
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact (ContinuousMap.continuous_precomp
        (⟨fun c => c default, by fun_prop⟩ : C(I^{j : Fin 2 // j ≠ i}, I))).comp
          continuous_induced_dom }

theorem genLoopHomeoPath_const (i : Fin 2) (a : X) :
    genLoopHomeoPath i a GenLoop.const = Path.refl a := rfl

theorem genLoopHomeoPath_symm_refl (i : Fin 2) (a : X) :
    (genLoopHomeoPath i a).symm (Path.refl a) = GenLoop.const := rfl

/-- `π₁(Ω^{N∖i}, const) → π₁(Path a a, refl)`. -/
noncomputable def toLoopPi2 (i : Fin 2) (a : X) :
    FundamentalGroup (Ω^ {j : Fin 2 // j ≠ i} X a) GenLoop.const →* LoopPi2 a :=
  FundamentalGroup.map (X := Ω^ {j : Fin 2 // j ≠ i} X a) (Y := Path a a)
    ⟨genLoopHomeoPath i a, (genLoopHomeoPath i a).continuous⟩ GenLoop.const

/-- `π₁(Path a a, refl) → π₁(Ω^{N∖i}, const)`. -/
noncomputable def ofLoopPi2 (i : Fin 2) (a : X) :
    LoopPi2 a →* FundamentalGroup (Ω^ {j : Fin 2 // j ≠ i} X a) GenLoop.const :=
  FundamentalGroup.map (X := Path a a) (Y := Ω^ {j : Fin 2 // j ≠ i} X a)
    ⟨(genLoopHomeoPath i a).symm, (genLoopHomeoPath i a).symm.continuous⟩ (Path.refl a)

/-- The fundamental group of `Ω^{N∖i}` at `const` is that of the loop space at `refl`. -/
noncomputable def loopPi2MulEquiv (i : Fin 2) (a : X) :
    FundamentalGroup (Ω^ {j : Fin 2 // j ≠ i} X a) GenLoop.const ≃* LoopPi2 a :=
  MonoidHom.toMulEquiv (toLoopPi2 i a) (ofLoopPi2 i a)
    (by
      ext ⟨m⟩
      induction m using Quotient.inductionOn with | h P => ?_
      apply Quotient.sound
      exact Nonempty.intro ((Path.Homotopy.refl P).cast
        (Path.ext (funext fun t => ((genLoopHomeoPath i a).symm_apply_apply (P t)).symm)) rfl))
    (by
      ext ⟨m⟩
      induction m using Quotient.inductionOn with | h P => ?_
      apply Quotient.sound
      exact Nonempty.intro ((Path.Homotopy.refl P).cast
        (Path.ext (funext fun t => ((genLoopHomeoPath i a).apply_symm_apply (P t)).symm)) rfl))

/-- **Mathlib's `π₂` is `π₁` of the loop space**, as groups. -/
noncomputable def pi2MulEquiv (a : X) : π_ 2 X a ≃* LoopPi2 a :=
  (homotopyGroupEquivFundamentalGroup (X := X) (x := a)
    (Classical.arbitrary (Fin 2))).mulEquiv.trans (loopPi2MulEquiv _ a)

/-- The action of Mathlib's `π_ 2 X a` on comparison classes, through `pi2MulEquiv`. -/
noncomputable def actPi2 {p q : Path a b} (g : π_ 2 X a) (θ : PObj p ⟶ PObj q) :
    PObj p ⟶ PObj q :=
  act (pi2MulEquiv a g) θ

theorem actPi2_one {p q : Path a b} (θ : PObj p ⟶ PObj q) : actPi2 1 θ = θ := by
  rw [actPi2, map_one, act_one]

theorem actPi2_mul {p q : Path a b} (g h : π_ 2 X a) (θ : PObj p ⟶ PObj q) :
    actPi2 (g * h) θ = actPi2 g (actPi2 h θ) := by
  simp only [actPi2, map_mul, act_mul]

/-- **Torsor for Mathlib's `π₂`.** -/
theorem existsUnique_actPi2 {p q : Path a b} (θ θ' : PObj p ⟶ PObj q) :
    ∃! g : π_ 2 X a, actPi2 g θ = θ' := by
  obtain ⟨γ, hγ, hu⟩ := existsUnique_act θ θ'
  refine ⟨(pi2MulEquiv a).symm γ, ?_, fun g hg => ?_⟩
  · change act (pi2MulEquiv a ((pi2MulEquiv a).symm γ)) θ = θ'
    rw [MulEquiv.apply_symm_apply, hγ]
  · have h : pi2MulEquiv a g = γ := hu _ hg
    rw [← h, MulEquiv.symm_apply_apply]

end Pi2Torsor

open Pi2Torsor

namespace KanComplex

variable (K : KanComplex)

/-- `π₂` of the carrier (the realization of `K`) at the realized vertex `a`. -/
abbrev carrierPi2 (a : K.Obj) : Type _ := LoopPi2 (K.toSimplicialSet.realizedVertex a)

/-- The native/geometric fixed-edge class bijection, landing in the fundamental groupoid of
the endpoint path space. Its underlying function is `geometricLocalImage`. -/
noncomputable def trackGeomEquiv {a b : K.Obj} {p q : K.PathSpace a b} :
    VerticalClasses.Hom K p q ≃ (PObj (K.realizedEdge p) ⟶ PObj (K.realizedEdge q)) :=
  K.realizedTrackClassEquiv.trans fundamentalHomEquiv

theorem trackGeomEquiv_apply {a b : K.Obj} {p q : K.PathSpace a b}
    (x : VerticalClasses.Hom K p q) : K.trackGeomEquiv x = K.geometricLocalImage x := rfl

theorem trackGeomEquiv_ofPath2 {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    K.trackGeomEquiv (VerticalClasses.ofPath2 K η) = classOf (K.realizedPath2 η) := rfl

/-- The action of `π₂` of the carrier on native comparison classes. -/
noncomputable def trackSmul {a b : K.Obj} {p q : K.PathSpace a b} (γ : K.carrierPi2 a)
    (x : VerticalClasses.Hom K p q) : VerticalClasses.Hom K p q :=
  K.trackGeomEquiv.symm (act γ (K.trackGeomEquiv x))

noncomputable instance trackMulAction {a b : K.Obj} {p q : K.PathSpace a b} :
    MulAction (K.carrierPi2 a) (VerticalClasses.Hom K p q) where
  smul := K.trackSmul
  one_smul x := by
    change K.trackGeomEquiv.symm _ = x
    rw [act_one, Equiv.symm_apply_apply]
  mul_smul γ δ x := by
    change K.trackGeomEquiv.symm _ = K.trackGeomEquiv.symm (act γ (K.trackGeomEquiv
      (K.trackGeomEquiv.symm _)))
    rw [Equiv.apply_symm_apply, act_mul]

theorem trackGeomEquiv_smul {a b : K.Obj} {p q : K.PathSpace a b} (γ : K.carrierPi2 a)
    (x : VerticalClasses.Hom K p q) :
    K.trackGeomEquiv (γ • x) = act γ (K.trackGeomEquiv x) :=
  Equiv.apply_symm_apply _ _

/-- The action on representatives: `γ • [η] = [θ]` iff the realized class of `θ` is the
realized class of `η` followed by the whiskering of `γ` by the realized edge `q`. -/
theorem trackSmul_ofPath2_iff {a b : K.Obj} {p q : K.PathSpace a b} (γ : K.carrierPi2 a)
    (η θ : K.Path2 p q) :
    γ • VerticalClasses.ofPath2 K η = VerticalClasses.ofPath2 K θ ↔
      classOf (K.realizedPath2 θ) =
        classOf (K.realizedPath2 η) ≫ whiskerEnd (K.realizedEdge q) γ.asHom := by
  rw [← K.trackGeomEquiv.injective.eq_iff, trackGeomEquiv_smul, trackGeomEquiv_ofPath2,
    trackGeomEquiv_ofPath2, act, eq_comm]

/-- The action commutes with vertical composition on the left. -/
theorem trackSmul_compose {a b : K.Obj} {o p q : K.PathSpace a b} (γ : K.carrierPi2 a)
    (x : VerticalClasses.Hom K o p) (y : VerticalClasses.Hom K p q) :
    γ • VerticalClasses.compose K x y = VerticalClasses.compose K x (γ • y) := by
  apply K.trackGeomEquiv.injective
  rw [trackGeomEquiv_smul, trackGeomEquiv_apply, trackGeomEquiv_apply,
    KanComplex.geometricLocalImage_comp, KanComplex.geometricLocalImage_comp, act_comp_left]
  congr 1
  exact (K.trackGeomEquiv_smul γ y).symm

/-- **Freeness** of the action on native comparison classes. -/
theorem trackSmul_free {a b : K.Obj} {p q : K.PathSpace a b} (γ : K.carrierPi2 a)
    (x : VerticalClasses.Hom K p q) (h : γ • x = x) : γ = 1 := by
  apply act_free γ (K.trackGeomEquiv x)
  rw [← trackGeomEquiv_smul, h]

/-- **Transitivity** of the action on native comparison classes. -/
instance trackSmul_pretransitive {a b : K.Obj} {p q : K.PathSpace a b} :
    MulAction.IsPretransitive (K.carrierPi2 a) (VerticalClasses.Hom K p q) where
  exists_smul_eq x y := by
    obtain ⟨γ, hγ⟩ := act_transitive (K.trackGeomEquiv x) (K.trackGeomEquiv y)
    exact ⟨γ, K.trackGeomEquiv.injective (by rw [trackGeomEquiv_smul, hγ])⟩

theorem existsUnique_trackSmul {a b : K.Obj} {p q : K.PathSpace a b}
    (x y : VerticalClasses.Hom K p q) : ∃! γ : K.carrierPi2 a, γ • x = y := by
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq (K.carrierPi2 a) x y
  refine ⟨γ, hγ, fun δ hδ => ?_⟩
  simp only at hδ
  have : (γ⁻¹ * δ) • x = x := by rw [mul_smul, hδ, ← hγ, inv_smul_smul]
  exact (inv_mul_eq_one.mp (K.trackSmul_free _ _ this)).symm

/-- The difference class of two native comparison classes in `π₂` of the carrier. -/
noncomputable def trackDiff {a b : K.Obj} {p q : K.PathSpace a b}
    (y x : VerticalClasses.Hom K p q) : K.carrierPi2 a :=
  diff (K.trackGeomEquiv y) (K.trackGeomEquiv x)

theorem trackDiff_smul {a b : K.Obj} {p q : K.PathSpace a b}
    (y x : VerticalClasses.Hom K p q) : K.trackDiff y x • x = y :=
  K.trackGeomEquiv.injective (by rw [trackGeomEquiv_smul, trackDiff, diff_act])

theorem eq_trackDiff_iff {a b : K.Obj} {p q : K.PathSpace a b} (γ : K.carrierPi2 a)
    (y x : VerticalClasses.Hom K p q) : γ = K.trackDiff y x ↔ γ • x = y := by
  rw [trackDiff, eq_diff_iff, ← trackGeomEquiv_smul, K.trackGeomEquiv.injective.eq_iff]

theorem trackDiff_eq_one_iff {a b : K.Obj} {p q : K.PathSpace a b}
    (y x : VerticalClasses.Hom K p q) : K.trackDiff y x = 1 ↔ y = x := by
  rw [trackDiff, diff_eq_one_iff, K.trackGeomEquiv.injective.eq_iff]

/-- **Zero iff one literal `Path3`**: for native `2`-cells `η θ : Path2 p q`, the difference
class of `[θ]` and `[η]` in `π₂` of the carrier at `a` is trivial iff there is a native
`Path3 η θ`. -/
theorem trackDiff_eq_one_iff_path3 {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q) :
    K.trackDiff (VerticalClasses.ofPath2 K θ) (VerticalClasses.ofPath2 K η) = 1 ↔
      Nonempty (K.Path3 η θ) := by
  rw [trackDiff_eq_one_iff, eq_comm, VerticalClasses.equal_iff_path3]

/-- Cocycle identity for native difference classes. -/
theorem trackDiff_trans {a b : K.Obj} {p q : K.PathSpace a b}
    (z y x : VerticalClasses.Hom K p q) :
    K.trackDiff z x = K.trackDiff z y * K.trackDiff y x :=
  diff_trans _ _ _

/-- The parametrization of native comparison classes by `π₂` of the carrier, from a
reference class. -/
noncomputable def trackRefEquiv {a b : K.Obj} {p q : K.PathSpace a b}
    (x : VerticalClasses.Hom K p q) : K.carrierPi2 a ≃ VerticalClasses.Hom K p q where
  toFun γ := γ • x
  invFun y := K.trackDiff y x
  left_inv γ := ((K.eq_trackDiff_iff γ _ x).2 rfl).symm
  right_inv y := K.trackDiff_smul y x

/-- **Changing the reference** from `x` to `x'` multiplies by `trackDiff x' x`. -/
theorem trackRefEquiv_change {a b : K.Obj} {p q : K.PathSpace a b}
    (x x' : VerticalClasses.Hom K p q) (γ : K.carrierPi2 a) :
    K.trackRefEquiv x' γ = K.trackRefEquiv x (γ * K.trackDiff x' x) := by
  change γ • x' = (γ * K.trackDiff x' x) • x
  rw [mul_smul, trackDiff_smul]


/-- The action of Mathlib's `π_ 2` of the carrier at `a` on native comparison classes. -/
noncomputable instance trackPi2MulAction {a b : K.Obj} {p q : K.PathSpace a b} :
    MulAction (π_ 2 _ (K.toSimplicialSet.realizedVertex a)) (VerticalClasses.Hom K p q) :=
  MulAction.compHom _ (pi2MulEquiv (K.toSimplicialSet.realizedVertex a)).toMonoidHom

theorem trackPi2_smul_def {a b : K.Obj} {p q : K.PathSpace a b}
    (g : π_ 2 _ (K.toSimplicialSet.realizedVertex a)) (x : VerticalClasses.Hom K p q) :
    g • x = pi2MulEquiv _ g • x := rfl

/-- **Native comparison classes are a torsor for Mathlib's `π₂` of the carrier.** -/
theorem existsUnique_trackPi2Smul {a b : K.Obj} {p q : K.PathSpace a b}
    (x y : VerticalClasses.Hom K p q) :
    ∃! g : π_ 2 _ (K.toSimplicialSet.realizedVertex a), g • x = y := by
  obtain ⟨γ, hγ, hu⟩ := K.existsUnique_trackSmul x y
  refine ⟨(pi2MulEquiv _).symm γ, ?_, fun g hg => ?_⟩
  · change pi2MulEquiv _ ((pi2MulEquiv _).symm γ) • x = y
    rw [MulEquiv.apply_symm_apply, hγ]
  · have h : pi2MulEquiv _ g = γ := hu _ hg
    rw [← h, MulEquiv.symm_apply_apply]

/-- The difference class in Mathlib's `π₂` of the carrier. -/
noncomputable def trackDiffPi2 {a b : K.Obj} {p q : K.PathSpace a b}
    (y x : VerticalClasses.Hom K p q) : π_ 2 _ (K.toSimplicialSet.realizedVertex a) :=
  (pi2MulEquiv _).symm (K.trackDiff y x)

theorem trackDiffPi2_smul {a b : K.Obj} {p q : K.PathSpace a b}
    (y x : VerticalClasses.Hom K p q) : K.trackDiffPi2 y x • x = y := by
  rw [trackPi2_smul_def, trackDiffPi2, MulEquiv.apply_symm_apply, trackDiff_smul]

/-- **Zero iff one literal `Path3`**, with Mathlib's `π₂` of the carrier. -/
theorem trackDiffPi2_eq_one_iff_path3 {a b : K.Obj} {p q : K.PathSpace a b}
    (η θ : K.Path2 p q) :
    K.trackDiffPi2 (VerticalClasses.ofPath2 K θ) (VerticalClasses.ofPath2 K η) = 1 ↔
      Nonempty (K.Path3 η θ) := by
  rw [trackDiffPi2, MulEquiv.map_eq_one_iff, trackDiff_eq_one_iff_path3]

/-- Reference change, with Mathlib's `π₂`: `[z] - [x] = ([z] - [y]) + ([y] - [x])`. -/
theorem trackDiffPi2_trans {a b : K.Obj} {p q : K.PathSpace a b}
    (z y x : VerticalClasses.Hom K p q) :
    K.trackDiffPi2 z x = K.trackDiffPi2 z y * K.trackDiffPi2 y x := by
  rw [trackDiffPi2, trackDiffPi2, trackDiffPi2, trackDiff_trans, map_mul]

end KanComplex

end HigherLambdaModel.Lambda.ExtensionalKan
