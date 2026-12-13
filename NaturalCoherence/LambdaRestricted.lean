import NaturalCoherence.LambdaFullRetract

/-!
# Restricted (admissible-function) λ-models: soundness, and a separating instance

`AdmLambdaModel X`: a restricted retract (`AdmRetract`: abstraction only on admissible functions)
together with a class `Def` of *definable* valuation functionals `(ℕ → X) → X` that contains the
projections, is closed under pointwise application, whose sections `x ↦ φ (x .: ρ)` are
admissible, and which is closed under abstraction of those sections. These closure conditions
are exactly what is needed to define the interpretation; no equation between interpretations is
assumed. `ExtAdmLambdaModel` adds extensionality `ab (ev a) = a` (whenever `ev a` is admissible).

* `den`: the interpretation of the repository's terms. `den_rename`, `den_inst` (substitution
  lemma, through the bridge `subst0_eq_inst` of `LambdaChurchRosser.lean`).
* **Soundness for the repository's relations**: `betaStep_sound` (any model),
  `etaStep_sound`, `betaEtaStep_sound`, `conv_sound` (extensional models).
* `fullModel K`: a reflexive Kan complex is the instance admitting everything, and
  `den_fullModel`: then `den` is exactly the repository's `interpret`. So the full semantics is
  a special case, and by `LambdaFullRetract.lean` it collapses.
* **The βη term model** `termModel` (carrier: terms modulo the repository's `=βη`, admissible
  functions: those represented by a term) is an extensional restricted model, built from
  Church–Rosser and an extensionality lemma (`conv_lam_of_forall`). `termModel_den`:
  `den M ρ = [M with ρ's representatives substituted]`. **`termModel_complete`**:
  at the generic valuation, `den M = den N ↔ M =βη N`. `termModel_separates`: it distinguishes
  `tru` and `fls`. `termModel_not_forall_adm`: its admissible class is a proper restriction,
  as it must be by the collapse theorem.
-/

namespace NaturalCoherence.Lambda

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan Term

universe u

/-- Extend a valuation by a new variable `0`. -/
def scons {X : Type u} (x : X) (ρ : ℕ → X) : ℕ → X
  | 0 => x
  | n + 1 => ρ n

@[simp] theorem scons_zero {X : Type u} (x : X) (ρ : ℕ → X) : scons x ρ 0 = x := rfl
@[simp] theorem scons_succ {X : Type u} (x : X) (ρ : ℕ → X) (n : ℕ) :
    scons x ρ (n + 1) = ρ n := rfl

/-- A restricted λ-model: abstraction only on admissible functions, with a class of definable
valuation functionals closed under the term formers. -/
structure AdmLambdaModel (X : Type u) extends AdmRetract X where
  Def : ((ℕ → X) → X) → Prop
  def_var : ∀ n, Def (fun ρ => ρ n)
  def_app : ∀ {φ ψ : (ℕ → X) → X}, Def φ → Def ψ → Def (fun ρ => ev (φ ρ) (ψ ρ))
  adm_section : ∀ {φ : (ℕ → X) → X}, Def φ → ∀ ρ, Adm (fun x => φ (scons x ρ))
  def_lam : ∀ {φ : (ℕ → X) → X} (h : Def φ), Def (fun ρ => ab _ (adm_section h ρ))

/-- An extensional restricted λ-model. -/
structure ExtAdmLambdaModel (X : Type u) extends AdmLambdaModel X where
  ab_ev : ∀ (a : X) (h : Adm (ev a)), ab (ev a) h = a

namespace AdmLambdaModel

variable {X : Type u} (𝓜 : AdmLambdaModel X)

theorem ab_congr {f g : X → X} (hfg : f = g) (hf : 𝓜.Adm f) (hg : 𝓜.Adm g) :
    𝓜.ab f hf = 𝓜.ab g hg := by
  subst hfg; rfl

/-- The interpretation, as a definable functional. -/
def interp : Term → {φ : (ℕ → X) → X // 𝓜.Def φ}
  | var n => ⟨fun ρ => ρ n, 𝓜.def_var n⟩
  | app M N => ⟨fun ρ => 𝓜.ev ((interp M).1 ρ) ((interp N).1 ρ),
      𝓜.def_app (interp M).2 (interp N).2⟩
  | lam M => ⟨fun ρ => 𝓜.ab _ (𝓜.adm_section (interp M).2 ρ), 𝓜.def_lam (interp M).2⟩

/-- The denotation of a term at a valuation. -/
def den (M : Term) (ρ : ℕ → X) : X := (𝓜.interp M).1 ρ

@[simp] theorem den_var (n : ℕ) (ρ : ℕ → X) : 𝓜.den (var n) ρ = ρ n := rfl

@[simp] theorem den_app (M N : Term) (ρ : ℕ → X) :
    𝓜.den (app M N) ρ = 𝓜.ev (𝓜.den M ρ) (𝓜.den N ρ) := rfl

/-- The sections of a denotation are admissible. -/
theorem adm_den (M : Term) (ρ : ℕ → X) : 𝓜.Adm (fun x => 𝓜.den M (scons x ρ)) :=
  𝓜.adm_section (𝓜.interp M).2 ρ

theorem den_lam (M : Term) (ρ : ℕ → X) (h : 𝓜.Adm (fun x => 𝓜.den M (scons x ρ))) :
    𝓜.den (lam M) ρ = 𝓜.ab (fun x => 𝓜.den M (scons x ρ)) h := rfl

theorem den_lam_congr {M N : Term} (h : ∀ ρ, 𝓜.den M ρ = 𝓜.den N ρ) (ρ : ℕ → X) :
    𝓜.den (lam M) ρ = 𝓜.den (lam N) ρ := by
  rw [𝓜.den_lam M ρ (𝓜.adm_den M ρ), 𝓜.den_lam N ρ (𝓜.adm_den N ρ)]
  exact 𝓜.ab_congr (funext fun x => h _) _ _

theorem scons_comp_liftR (x : X) (ρ : ℕ → X) (f : ℕ → ℕ) :
    scons x ρ ∘ liftR f = scons x (ρ ∘ f) := by
  funext n; cases n <;> rfl

theorem den_rename (f : ℕ → ℕ) (M : Term) (ρ : ℕ → X) :
    𝓜.den (rename f M) ρ = 𝓜.den M (ρ ∘ f) := by
  induction M generalizing f ρ with
  | var n => rfl
  | app M N ihM ihN => simp [rename, ihM, ihN]
  | lam M ih =>
    simp only [rename]
    rw [𝓜.den_lam _ ρ (𝓜.adm_den _ ρ), 𝓜.den_lam _ _ (𝓜.adm_den _ _)]
    exact 𝓜.ab_congr (funext fun x => by rw [ih, scons_comp_liftR]) _ _

/-- **Substitution lemma.** -/
theorem den_inst (σ : ℕ → Term) (M : Term) (ρ : ℕ → X) :
    𝓜.den (inst σ M) ρ = 𝓜.den M (fun n => 𝓜.den (σ n) ρ) := by
  induction M generalizing σ ρ with
  | var n => rfl
  | app M N ihM ihN => simp [inst, ihM, ihN]
  | lam M ih =>
    simp only [inst]
    rw [𝓜.den_lam _ ρ (𝓜.adm_den _ ρ), 𝓜.den_lam _ _ (𝓜.adm_den _ _)]
    refine 𝓜.ab_congr (funext fun x => ?_) _ _
    rw [ih]
    congr 1
    funext n
    cases n with
    | zero => rfl
    | succ n => simp only [up_succ, den_rename]; rfl

theorem den_beta (M N : Term) (ρ : ℕ → X) :
    𝓜.den (app (lam M) N) ρ = 𝓜.den (inst (cons N var) M) ρ := by
  rw [den_app, 𝓜.den_lam M ρ (𝓜.adm_den M ρ), 𝓜.ev_ab, den_inst]
  congr 1
  funext n
  cases n <;> rfl

theorem beta_sound {M N : Term} (h : Beta M N) (ρ : ℕ → X) : 𝓜.den M ρ = 𝓜.den N ρ := by
  induction h generalizing ρ with
  | root M N => exact 𝓜.den_beta M N ρ
  | appL _ ih => simp [ih]
  | appR _ ih => simp [ih]
  | lam _ ih => exact 𝓜.den_lam_congr (fun ρ => ih ρ) ρ

/-- **β-soundness for the repository's `BetaStep`**, in every restricted model. -/
theorem betaStep_sound {M N : Term} (h : BetaStep M N) (ρ : ℕ → X) :
    𝓜.den M ρ = 𝓜.den N ρ :=
  𝓜.beta_sound ((betaStep_iff M N).1 h) ρ

end AdmLambdaModel

namespace ExtAdmLambdaModel

variable {X : Type u} (𝓜 : ExtAdmLambdaModel X)

theorem eta_sound {M N : Term} (h : Eta M N) (ρ : ℕ → X) :
    𝓜.den M ρ = 𝓜.den N ρ := by
  induction h generalizing ρ with
  | root P =>
    rw [𝓜.den_lam _ ρ (𝓜.adm_den _ ρ)]
    have hf : (fun x => 𝓜.den (app (rename Nat.succ P) (var 0)) (scons x ρ)) =
        𝓜.ev (𝓜.den P ρ) := by
      funext x
      simp only [AdmLambdaModel.den_app, AdmLambdaModel.den_rename, AdmLambdaModel.den_var]
      rfl
    have ha : 𝓜.Adm (𝓜.ev (𝓜.den P ρ)) := hf ▸ 𝓜.adm_den _ ρ
    rw [𝓜.ab_congr hf _ ha, 𝓜.ab_ev]
  | appL _ ih => simp [ih]
  | appR _ ih => simp [ih]
  | lam _ ih => exact 𝓜.den_lam_congr (fun ρ => ih ρ) ρ

/-- η-soundness for the repository's `EtaStep`, in every extensional restricted model. -/
theorem etaStep_sound {M N : Term} (h : EtaStep M N) (ρ : ℕ → X) :
    𝓜.den M ρ = 𝓜.den N ρ :=
  𝓜.eta_sound ((etaStep_iff M N).1 h) ρ

theorem betaEtaStep_sound {M N : Term} (h : BetaEtaStep M N) (ρ : ℕ → X) :
    𝓜.den M ρ = 𝓜.den N ρ := by
  rcases (betaEtaStep_iff M N).1 h with h | h
  · exact 𝓜.toAdmLambdaModel.beta_sound h ρ
  · exact 𝓜.eta_sound h ρ

/-- **Soundness of the repository's `=βη`** in every extensional restricted model. -/
theorem conv_sound {M N : Term} (h : BetaEtaConv M N) (ρ : ℕ → X) :
    𝓜.den M ρ = 𝓜.den N ρ := by
  induction h generalizing ρ with
  | refl => rfl
  | step s _ ih => exact (𝓜.betaEtaStep_sound s ρ).trans (ih ρ)
  | stepInv s _ ih => exact (𝓜.betaEtaStep_sound s ρ).symm.trans (ih ρ)

end ExtAdmLambdaModel

/-! ## The full semantics is the instance admitting everything -/

/-- A reflexive Kan complex as the restricted model admitting all functions. -/
def fullModel (K : ReflexiveKanComplex) : AdmLambdaModel K.Obj where
  Adm _ := True
  ev := K.F
  ab f _ := K.G f
  ev_ab f _ x := K.eta f x
  Def _ := True
  def_var _ := trivial
  def_app _ _ := trivial
  adm_section _ _ := trivial
  def_lam _ := trivial

/-- In `fullModel K`, the denotation is exactly the repository's `interpret`. -/
theorem den_fullModel (K : ReflexiveKanComplex) (M : Term) (ρ : ℕ → K.Obj) :
    (fullModel K).den M ρ = interpret K ρ M := by
  induction M generalizing ρ with
  | var n => rfl
  | app M N ihM ihN =>
    rw [AdmLambdaModel.den_app, ihM, ihN]; rfl
  | lam M ih =>
    rw [(fullModel K).den_lam M ρ ((fullModel K).adm_den M ρ)]
    simp only [interpret]
    change K.G _ = K.G _
    congr 1
    funext x
    rw [ih]
    congr 1
    funext n
    cases n <;> rfl

/-! ## Conversion is a congruence for substitution -/

theorem Beta.inst_step {M N : Term} (h : Beta M N) (σ : ℕ → Term) :
    Beta (inst σ M) (inst σ N) := by
  induction h generalizing σ with
  | root M N => rw [inst_beta]; exact Beta.root _ _
  | appL _ ih => exact Beta.appL (ih σ)
  | appR _ ih => exact Beta.appR (ih σ)
  | lam _ ih => exact Beta.lam (ih _)

theorem betaEtaStep_inst {M N : Term} (h : BetaEtaStep M N) (σ : ℕ → Term) :
    BetaEtaStep (inst σ M) (inst σ N) := by
  rw [betaEtaStep_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl (h.inst_step σ)
  · exact Or.inr (h.inst_step σ)

theorem conv_inst_left {M N : Term} (h : BetaEtaConv M N) (σ : ℕ → Term) :
    BetaEtaConv (inst σ M) (inst σ N) := by
  induction h with
  | refl => exact BetaEtaConv.refl _
  | step s _ ih => exact BetaEtaConv.step (betaEtaStep_inst s σ) ih
  | stepInv s _ ih => exact BetaEtaConv.stepInv (betaEtaStep_inst s σ) ih

theorem conv_rename {M N : Term} (h : BetaEtaConv M N) (f : ℕ → ℕ) :
    BetaEtaConv (rename f M) (rename f N) := by
  rw [rename_eq_inst, rename_eq_inst]; exact conv_inst_left h _

theorem conv_inst_right (M : Term) {σ τ : ℕ → Term} (h : ∀ n, BetaEtaConv (σ n) (τ n)) :
    BetaEtaConv (inst σ M) (inst τ M) := by
  induction M generalizing σ τ with
  | var n => exact h n
  | app M N ihM ihN => exact BetaEtaConv.app' (ihM h) (ihN h)
  | lam M ih =>
    refine BetaEtaConv.lam' (ih ?_)
    intro n
    cases n with
    | zero => exact BetaEtaConv.refl _
    | succ n => exact conv_rename (h n) _

theorem inst_congr_occurs (σ τ : ℕ → Term) (M : Term) (h : ∀ k, Occurs k M → σ k = τ k) :
    inst σ M = inst τ M := by
  induction M generalizing σ τ with
  | var n => exact h n rfl
  | app M N ihM ihN =>
    simp only [inst]
    rw [ihM σ τ (fun k hk => h k (Or.inl hk)), ihN σ τ (fun k hk => h k (Or.inr hk))]
  | lam M ih =>
    simp only [inst]
    rw [ih (up σ) (up τ)]
    intro k hk
    cases k with
    | zero => rfl
    | succ k => simp [h k hk]

/-- A strict upper bound for the free variables. -/
def fvBound : Term → ℕ
  | var n => n + 1
  | app M N => max (fvBound M) (fvBound N)
  | lam M => fvBound M - 1

theorem occurs_lt_fvBound {k : ℕ} {M : Term} (h : Occurs k M) : k < fvBound M := by
  induction M generalizing k with
  | var n => simp only [Occurs] at h; simp [fvBound, h]
  | app M N ihM ihN =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ihM h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ihN h) (le_max_right _ _)
  | lam M ih => have := ih (k := k + 1) h; simp only [fvBound]; omega

/-- **Extensionality of the syntax**: bodies that agree (up to `=βη`) at every argument give
convertible abstractions. Proved with a fresh variable and a renaming. -/
theorem conv_lam_of_forall {A B : Term}
    (h : ∀ N, BetaEtaConv (inst (cons N var) A) (inst (cons N var) B)) :
    BetaEtaConv (lam A) (lam B) := by
  classical
  let k := max (fvBound A) (fvBound B)
  let g : ℕ → ℕ := fun n => if n = k then 0 else n + 1
  have back : ∀ C : Term, fvBound C ≤ k → rename g (inst (cons (var k) var) C) = C := by
    intro C hC
    rw [rename_inst]
    conv_rhs => rw [← inst_var C]
    apply inst_congr_occurs
    intro j hj
    have hj' := occurs_lt_fvBound hj
    cases j with
    | zero => simp [rename, g]
    | succ j =>
      have : j ≠ k := by omega
      simp [rename, g, this]
  have hA := back A (le_max_left _ _)
  have hB := back B (le_max_right _ _)
  have := conv_rename (h (var k)) g
  rw [hA, hB] at this
  exact BetaEtaConv.lam' this

/-! ## The βη term model -/

/-- Terms modulo the repository's `=βη`. -/
def convSetoid : Setoid Term where
  r := BetaEtaConv
  iseqv := ⟨BetaEtaConv.refl, BetaEtaConv.symm', BetaEtaConv.trans'⟩

/-- The carrier of the term model. -/
abbrev TM : Type := Quotient convSetoid

/-- The class of a term. -/
abbrev cls (M : Term) : TM := Quotient.mk convSetoid M

theorem cls_eq_iff {M N : Term} : cls M = cls N ↔ BetaEtaConv M N :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem cls_out (a : TM) : cls a.out = a := Quotient.out_eq a

theorem out_cls (M : Term) : BetaEtaConv (cls M).out M := Quotient.mk_out (s := convSetoid) M

/-- Application on classes. -/
def tmApp : TM → TM → TM :=
  Quotient.map₂ app (fun _ _ h₁ _ _ h₂ => BetaEtaConv.app' h₁ h₂)

@[simp] theorem tmApp_cls (M N : Term) : tmApp (cls M) (cls N) = cls (app M N) := rfl

/-- Representatives of a valuation. -/
noncomputable def rep (ρ : ℕ → TM) : ℕ → Term := fun n => (ρ n).out

theorem rep_scons_conv (N : Term) (ρ : ℕ → TM) (n : ℕ) :
    BetaEtaConv (rep (scons (cls N) ρ) n) (cons N (rep ρ) n) := by
  cases n with
  | zero => exact out_cls N
  | succ n => exact BetaEtaConv.refl _

theorem inst_cons_up (N : Term) (τ : ℕ → Term) (M : Term) :
    inst (cons N var) (inst (up τ) M) = inst (cons N τ) M := by
  rw [inst_inst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp, up_succ, inst_rename]
    change inst var (τ n) = τ n
    exact inst_var _

/-- The section of a represented functional, at a class `cls N`. -/
theorem section_eq (M N : Term) (ρ : ℕ → TM) :
    cls (inst (rep (scons (cls N) ρ)) M) = cls (inst (cons N var) (inst (up (rep ρ)) M)) := by
  rw [inst_cons_up, cls_eq_iff]
  exact conv_inst_right M (rep_scons_conv N ρ)

/-- The βη term model: admissible functions are those represented by a term. -/
noncomputable def termModel : ExtAdmLambdaModel TM where
  Adm f := ∃ M : Term, ∀ N : Term, f (cls N) = cls (inst (cons N var) M)
  ev := tmApp
  ab _ h := cls (lam (Classical.choose h))
  ev_ab f h x := by
    induction x using Quotient.inductionOn with
    | h N =>
      rw [Classical.choose_spec h N]
      change cls (app (lam _) N) = _
      rw [cls_eq_iff]
      exact BetaEtaConv.step (BetaEtaStep.beta ((betaStep_iff _ _).2 (Beta.root _ _)))
        (BetaEtaConv.refl _)
  Def φ := ∃ M : Term, ∀ ρ, φ ρ = cls (inst (rep ρ) M)
  def_var n := ⟨var n, fun ρ => (cls_out (ρ n)).symm⟩
  def_app := by
    rintro φ ψ ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨app M N, fun ρ => by show tmApp (φ ρ) (ψ ρ) = _; rw [hM, hN]; rfl⟩
  adm_section := by
    rintro φ ⟨M, hM⟩ ρ
    exact ⟨inst (up (rep ρ)) M, fun N => by show φ (scons (cls N) ρ) = _; rw [hM, section_eq]⟩
  def_lam := by
    rintro φ ⟨M, hM⟩
    refine ⟨lam M, fun ρ => ?_⟩
    have hadm : ∃ M' : Term, ∀ N : Term,
        φ (scons (cls N) ρ) = cls (inst (cons N var) M') :=
      ⟨inst (up (rep ρ)) M, fun N => by rw [hM, section_eq]⟩
    show cls (lam (Classical.choose hadm)) = cls (lam (inst (up (rep ρ)) M))
    rw [cls_eq_iff]
    apply conv_lam_of_forall
    intro N
    rw [← cls_eq_iff, ← Classical.choose_spec hadm N, hM, section_eq]
  ab_ev a := by
    induction a using Quotient.inductionOn with
    | h A =>
      intro h
      show cls (lam (Classical.choose h)) = cls A
      rw [cls_eq_iff]
      have hη : BetaEtaConv (lam (app (rename Nat.succ A) (var 0))) A :=
        BetaEtaConv.step (BetaEtaStep.eta ((etaStep_iff _ _).2 (Eta.root A)))
          (BetaEtaConv.refl _)
      refine BetaEtaConv.trans' (conv_lam_of_forall fun N => ?_) hη
      rw [← cls_eq_iff, ← Classical.choose_spec h N]
      have : inst (cons N var) (app (rename Nat.succ A) (var 0)) = app A N := by
        simp only [inst, inst_rename]
        have : (cons N var ∘ Nat.succ) = var := by funext n; rfl
        rw [this, inst_var]; rfl
      rw [this]
      rfl

/-- **Representation**: in the term model, `den M ρ` is the class of `M` with the
representatives of `ρ` substituted. -/
theorem termModel_den (M : Term) (ρ : ℕ → TM) :
    termModel.den M ρ = cls (inst (rep ρ) M) := by
  induction M generalizing ρ with
  | var n => exact (cls_out (ρ n)).symm
  | app M N ihM ihN =>
    rw [AdmLambdaModel.den_app, ihM, ihN]; rfl
  | lam M ih =>
    have hadm := termModel.toAdmLambdaModel.adm_den M ρ
    rw [termModel.toAdmLambdaModel.den_lam M ρ hadm]
    change cls (lam (Classical.choose hadm)) = cls (lam (inst (up (rep ρ)) M))
    rw [cls_eq_iff]
    apply conv_lam_of_forall
    intro N
    rw [← cls_eq_iff, ← Classical.choose_spec hadm N]
    change termModel.den M (scons (cls N) ρ) = _
    rw [ih, section_eq]

/-- The generic valuation `n ↦ [var n]`. -/
def generic : ℕ → TM := fun n => cls (var n)

theorem termModel_den_generic (M : Term) : termModel.den M generic = cls M := by
  rw [termModel_den, cls_eq_iff]
  conv_rhs => rw [← inst_var M]
  exact conv_inst_right M (fun n => out_cls (var n))

/-- **Completeness of the term model** for the repository's `=βη`. -/
theorem termModel_complete (M N : Term) :
    termModel.den M generic = termModel.den N generic ↔ BetaEtaConv M N := by
  rw [termModel_den_generic, termModel_den_generic, cls_eq_iff]

/-- The term model separates `tru` and `fls` (at every valuation). -/
theorem termModel_separates (ρ : ℕ → TM) :
    termModel.den Term.tru ρ ≠ termModel.den Term.fls ρ := by
  rw [termModel_den, termModel_den]
  intro h
  exact tru_not_conv_fls (cls_eq_iff.1 h)

/-- The term model is nontrivial, so its admissible class is a proper restriction. -/
theorem termModel_not_forall_adm : ¬ ∀ f : TM → TM, termModel.Adm f := by
  intro h
  have := termModel.toAdmRetract.subsingleton_of_forall_adm h
  exact termModel_separates generic (Subsingleton.elim _ _)

end NaturalCoherence.Lambda
