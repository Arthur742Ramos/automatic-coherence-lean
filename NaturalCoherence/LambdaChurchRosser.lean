import AutomaticCoherence.HigherLambdaModel.Lambda.Reduction

/-!
# Church–Rosser for the repository's βη-reduction, and separation of normal forms

This file is about the **repository's own syntax**: `HigherLambdaModel.Lambda.Term` (de Bruijn
terms), `subst`/`shift`, and the step relations `BetaStep`, `EtaStep`, `BetaEtaStep`,
`BetaEtaClosure`, `BetaEtaConv` of `Reduction.lean`. Nothing about these is assumed: the
statements below are proved for them.

Method (Takahashi for β, Nipkow's commutation argument for η, Hindley–Rosen for the union).

* A clean σ-calculus: `rename`, `inst` (parallel substitution), `up`, `cons`, with the
  composition laws.
* Bridge to the repository: `shift_one_eq_rename`, `subst_eq_inst`
  (`M[N] = inst (cons N var) M`), and `etaStep_iff`/`betaStep_iff`: the repository's step
  relations are exactly `Beta`/`Eta` below (the η side condition `hasFreeVar 0 M = false` with
  contractum `shift (-1) 0 M` is the same as the redex `λ. (↑P) 0 ⟶ P`).
* `Par` (parallel β) with the complete development `cd` and the triangle `par_cd`; β confluence.
* η: stability under substitution, reflection through renaming, local diamond; β/η square.
* **`church_rosser`**: `M =βη N → ∃ P, M →*βη P ∧ N →*βη P`, for the repository's relations.
* **`eq_of_conv_of_normal`**: two βη-normal terms that are βη-convertible are equal.
  `tru_not_conv_fls` (`λλ.1 ≠βη λλ.0`), `I_not_conv_K`, `zero_not_conv_one`.
-/

namespace NaturalCoherence.Lambda

open HigherLambdaModel.Lambda Term Relation

/-! ## σ-calculus -/

/-- Lift a renaming under one binder. -/
def liftR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + 1

/-- Renaming of free variables. -/
def rename (f : ℕ → ℕ) : Term → Term
  | var n => var (f n)
  | app M N => app (rename f M) (rename f N)
  | lam M => lam (rename (liftR f) M)

/-- Lift a parallel substitution under one binder. -/
def up (σ : ℕ → Term) : ℕ → Term
  | 0 => var 0
  | n + 1 => rename Nat.succ (σ n)

/-- Parallel substitution. -/
def inst (σ : ℕ → Term) : Term → Term
  | var n => σ n
  | app M N => app (inst σ M) (inst σ N)
  | lam M => lam (inst (up σ) M)

/-- `cons N σ` sends `0` to `N` and `n + 1` to `σ n`. -/
def cons (N : Term) (σ : ℕ → Term) : ℕ → Term
  | 0 => N
  | n + 1 => σ n

@[simp] theorem liftR_zero (f : ℕ → ℕ) : liftR f 0 = 0 := rfl
@[simp] theorem liftR_succ (f : ℕ → ℕ) (n : ℕ) : liftR f (n + 1) = f n + 1 := rfl
@[simp] theorem up_zero (σ : ℕ → Term) : up σ 0 = var 0 := rfl
@[simp] theorem up_succ (σ : ℕ → Term) (n : ℕ) : up σ (n + 1) = rename Nat.succ (σ n) := rfl
@[simp] theorem cons_zero (N : Term) (σ : ℕ → Term) : cons N σ 0 = N := rfl
@[simp] theorem cons_succ (N : Term) (σ : ℕ → Term) (n : ℕ) : cons N σ (n + 1) = σ n := rfl

theorem liftR_comp (f g : ℕ → ℕ) : liftR g ∘ liftR f = liftR (g ∘ f) := by
  funext n; cases n <;> rfl

theorem liftR_id : liftR id = id := by
  funext n; cases n <;> rfl

theorem rename_rename (f g : ℕ → ℕ) (M : Term) :
    rename g (rename f M) = rename (g ∘ f) M := by
  induction M generalizing f g with
  | var n => rfl
  | app M N ihM ihN => simp [rename, ihM, ihN]
  | lam M ih => simp [rename, ih, liftR_comp]

theorem rename_id (M : Term) : rename id M = M := by
  induction M with
  | var n => rfl
  | app M N ihM ihN => simp [rename, ihM, ihN]
  | lam M ih => simp [rename, liftR_id, ih]

theorem up_comp_liftR (σ : ℕ → Term) (f : ℕ → ℕ) : up σ ∘ liftR f = up (σ ∘ f) := by
  funext n; cases n <;> rfl

theorem inst_rename (σ : ℕ → Term) (f : ℕ → ℕ) (M : Term) :
    inst σ (rename f M) = inst (σ ∘ f) M := by
  induction M generalizing σ f with
  | var n => rfl
  | app M N ihM ihN => simp [rename, inst, ihM, ihN]
  | lam M ih => simp [rename, inst, ih, up_comp_liftR]

theorem rename_up (f : ℕ → ℕ) (σ : ℕ → Term) :
    rename (liftR f) ∘ up σ = up (rename f ∘ σ) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp, up_succ, rename_rename]
    rfl

theorem rename_inst (f : ℕ → ℕ) (σ : ℕ → Term) (M : Term) :
    rename f (inst σ M) = inst (rename f ∘ σ) M := by
  induction M generalizing f σ with
  | var n => rfl
  | app M N ihM ihN => simp [rename, inst, ihM, ihN]
  | lam M ih => simp [rename, inst, ih, rename_up]

theorem up_var : up var = var := by
  funext n; cases n <;> rfl

theorem inst_var (M : Term) : inst var M = M := by
  induction M with
  | var n => rfl
  | app M N ihM ihN => simp [inst, ihM, ihN]
  | lam M ih => simp [inst, up_var, ih]

theorem up_var_comp (f : ℕ → ℕ) : up (var ∘ f) = var ∘ liftR f := by
  funext n; cases n <;> rfl

theorem rename_eq_inst (f : ℕ → ℕ) (M : Term) : rename f M = inst (var ∘ f) M := by
  induction M generalizing f with
  | var n => rfl
  | app M N ihM ihN => simp [rename, inst, ihM, ihN]
  | lam M ih => simp [rename, inst, ih, up_var_comp]

theorem up_inst (σ τ : ℕ → Term) : inst (up τ) ∘ up σ = up (inst τ ∘ σ) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp, up_succ, inst_rename, rename_inst]
    rfl

theorem inst_inst (σ τ : ℕ → Term) (M : Term) :
    inst τ (inst σ M) = inst (inst τ ∘ σ) M := by
  induction M generalizing σ τ with
  | var n => rfl
  | app M N ihM ihN => simp [inst, ihM, ihN]
  | lam M ih => simp [inst, ih, up_inst]

/-- Substitution commutes with a single β-instantiation. -/
theorem inst_beta (τ : ℕ → Term) (M N : Term) :
    inst τ (inst (cons N var) M) = inst (cons (inst τ N) var) (inst (up τ) M) := by
  rw [inst_inst, inst_inst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp, up_succ, inst_rename]
    change τ n = inst var (τ n)
    rw [inst_var]

theorem rename_beta (f : ℕ → ℕ) (M N : Term) :
    rename f (inst (cons N var) M) = inst (cons (rename f N) var) (rename (liftR f) M) := by
  rw [rename_eq_inst, rename_eq_inst, rename_eq_inst, inst_beta, up_var_comp]

/-- `rename (liftR succ)` followed by instantiating `0` with `var 0` is the identity
(the η/β critical pair). -/
theorem inst_cons_var_zero_rename (M : Term) :
    inst (cons (var 0) var) (rename (liftR Nat.succ) M) = M := by
  rw [inst_rename]
  have : (cons (var 0) var ∘ liftR Nat.succ) = var := by
    funext n; cases n <;> rfl
  rw [this, inst_var]

theorem rename_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (rename f) := by
  intro M N h
  induction M generalizing f N with
  | var n =>
    cases N <;> simp [rename] at h
    exact congrArg var (hf h)
  | app M₁ M₂ ih₁ ih₂ =>
    cases N <;> simp [rename] at h
    exact congrArg₂ app (ih₁ hf h.1) (ih₂ hf h.2)
  | lam M ih =>
    cases N <;> simp [rename] at h
    have hl : Function.Injective (liftR f) := by
      intro a b hab
      cases a <;> cases b <;> simp [liftR] at hab ⊢
      exact hf hab
    exact congrArg lam (ih hl h)

/-! ## Occurrences -/

/-- `Occurs k M`: the variable `k` occurs free in `M`. -/
def Occurs : ℕ → Term → Prop
  | k, var n => n = k
  | k, app M N => Occurs k M ∨ Occurs k N
  | k, lam M => Occurs (k + 1) M

theorem occurs_rename (f : ℕ → ℕ) (k : ℕ) (M : Term) (h : Occurs k M) :
    Occurs (f k) (rename f M) := by
  induction M generalizing f k with
  | var n => simp only [Occurs] at h; subst h; rfl
  | app M N ihM ihN =>
    rcases h with h | h
    · exact Or.inl (ihM f k h)
    · exact Or.inr (ihN f k h)
  | lam M ih => exact ih (liftR f) (k + 1) h

theorem rename_congr_occurs (f g : ℕ → ℕ) (M : Term) (h : ∀ k, Occurs k M → f k = g k) :
    rename f M = rename g M := by
  induction M generalizing f g with
  | var n => simp [rename, h n rfl]
  | app M N ihM ihN =>
    simp only [rename]
    rw [ihM f g (fun k hk => h k (Or.inl hk)), ihN f g (fun k hk => h k (Or.inr hk))]
  | lam M ih =>
    simp only [rename]
    rw [ih (liftR f) (liftR g)]
    intro k hk
    cases k with
    | zero => rfl
    | succ k => simp [h k hk]

theorem not_occurs_zero_rename_succ (P : Term) : ¬ Occurs 0 (rename Nat.succ P) := by
  suffices ∀ (c : ℕ) (P : Term) (f : ℕ → ℕ), (∀ n, f n ≠ c) → ¬ Occurs c (rename f P) from
    this 0 P Nat.succ (fun n => Nat.succ_ne_zero n)
  intro c P
  induction P generalizing c with
  | var n => intro f hf h; exact hf n h
  | app M N ihM ihN =>
    intro f hf h
    rcases h with h | h
    · exact ihM c f hf h
    · exact ihN c f hf h
  | lam M ih =>
    intro f hf h
    refine ih (c + 1) (liftR f) ?_ h
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n => exact hf n (by simpa using hn)

theorem eq_rename_succ_of_not_occurs (M : Term) (h : ¬ Occurs 0 M) :
    M = rename Nat.succ (rename Nat.pred M) := by
  rw [rename_rename]
  conv_lhs => rw [← rename_id M]
  apply rename_congr_occurs
  intro k hk
  cases k with
  | zero => exact absurd hk h
  | succ k => rfl

/-! ## Bridge with the repository's `shift` and `subst` -/

/-- The renaming performed by `shift 1 c`. -/
def shiftFn (c : ℕ) (n : ℕ) : ℕ := if n < c then n else n + 1

theorem liftR_shiftFn (c : ℕ) : liftR (shiftFn c) = shiftFn (c + 1) := by
  funext n
  cases n with
  | zero => simp [shiftFn]
  | succ n => simp only [liftR, shiftFn]; split <;> split <;> omega

theorem shift_one_eq_rename (c : ℕ) (M : Term) : shift 1 c M = rename (shiftFn c) M := by
  induction M generalizing c with
  | var n =>
    simp only [shift, rename, shiftFn]
    split
    · rfl
    · congr 1
  | app M N ihM ihN => simp [shift, rename, ihM, ihN]
  | lam M ih => simp [shift, rename, ih, liftR_shiftFn]

theorem shiftFn_zero : shiftFn 0 = Nat.succ := by
  funext n; simp [shiftFn]

theorem shift1_eq_rename (M : Term) : shift1 M = rename Nat.succ M := by
  show shift 1 0 M = _
  rw [shift_one_eq_rename, shiftFn_zero]

/-- The substitution performed by `subst j N`. -/
def substFn (j : ℕ) (N : Term) (n : ℕ) : Term :=
  if n = j then N else if n > j then var (n - 1) else var n

theorem up_substFn (j : ℕ) (N : Term) : up (substFn j N) = substFn (j + 1) (rename Nat.succ N) := by
  funext n
  cases n with
  | zero => simp [substFn]
  | succ n =>
    simp only [up_succ, substFn]
    by_cases h1 : n = j
    · simp [h1]
    · by_cases h2 : n > j
      · simp [h1, h2, rename]
        omega
      · simp [h1, h2, rename]

theorem subst_eq_inst (j : ℕ) (N M : Term) : subst j N M = inst (substFn j N) M := by
  induction M generalizing j N with
  | var n => rfl
  | app M₁ M₂ ih₁ ih₂ => simp [subst, inst, ih₁, ih₂]
  | lam M ih => simp [subst, inst, ih, up_substFn, shift1_eq_rename]

theorem substFn_zero (N : Term) : substFn 0 N = cons N var := by
  funext n
  cases n with
  | zero => simp [substFn]
  | succ n => simp [substFn]

/-- **Bridge**: the repository's `M[N]` is the β-instantiation `inst (cons N var) M`. -/
theorem subst0_eq_inst (N M : Term) : M[N] = inst (cons N var) M := by
  show subst 0 N M = _
  rw [subst_eq_inst, substFn_zero]

theorem hasFreeVar_eq_false_iff (c : ℕ) (M : Term) : hasFreeVar c M = false ↔ ¬ Occurs c M := by
  induction M generalizing c with
  | var n => simp [hasFreeVar, Occurs]
  | app M N ihM ihN => simp [hasFreeVar, Occurs, ihM, ihN]
  | lam M ih => simp [hasFreeVar, Occurs, ih]

/-- The renaming undone by `shift (-1) c` on terms where `c` does not occur. -/
theorem rename_shift_neg (c : ℕ) (M : Term) (h : ¬ Occurs c M) :
    rename (shiftFn c) (shift (-1) c M) = M := by
  induction M generalizing c with
  | var n =>
    simp only [Occurs] at h
    simp only [shift]
    split
    · simp [rename, shiftFn, *]
    · simp only [rename, shiftFn]
      have h1 : (↑n + (-1 : ℤ)).toNat = n - 1 := by omega
      rw [h1]
      split <;> (congr 1; omega)
  | app M N ihM ihN =>
    simp only [Occurs, not_or] at h
    simp [shift, rename, ihM c h.1, ihN c h.2]
  | lam M ih =>
    simp only [Occurs] at h
    simp [shift, rename, liftR_shiftFn, ih (c + 1) h]

theorem shift_neg_rename (c : ℕ) (P : Term) : shift (-1) c (rename (shiftFn c) P) = P := by
  induction P generalizing c with
  | var n =>
    simp only [rename, shift, shiftFn]
    split
    · simp [*]
    · have : ¬ (n + 1 < c) := by omega
      simp only [this, ite_false]
      congr 1; omega
  | app M N ihM ihN => simp [shift, rename, ihM, ihN]
  | lam M ih => simp [shift, rename, liftR_shiftFn, ih]


/-! ## Clean step relations, and their equivalence with the repository's -/

/-- One β-step, stated with `inst`. -/
inductive Beta : Term → Term → Prop where
  | root (M N : Term) : Beta (app (lam M) N) (inst (cons N var) M)
  | appL {M M' N : Term} : Beta M M' → Beta (app M N) (app M' N)
  | appR {M N N' : Term} : Beta N N' → Beta (app M N) (app M N')
  | lam {M M' : Term} : Beta M M' → Beta (lam M) (lam M')

/-- One η-step, stated with the redex `λ. (↑P) 0 ⟶ P`. -/
inductive Eta : Term → Term → Prop where
  | root (P : Term) : Eta (lam (app (rename Nat.succ P) (var 0))) P
  | appL {M M' N : Term} : Eta M M' → Eta (app M N) (app M' N)
  | appR {M N N' : Term} : Eta N N' → Eta (app M N) (app M N')
  | lam {M M' : Term} : Eta M M' → Eta (lam M) (lam M')

theorem betaStep_iff (M N : Term) : BetaStep M N ↔ Beta M N := by
  constructor
  · intro h
    induction h with
    | beta M N => rw [subst0_eq_inst]; exact Beta.root M N
    | appL _ ih => exact Beta.appL ih
    | appR _ ih => exact Beta.appR ih
    | lam _ ih => exact Beta.lam ih
  · intro h
    induction h with
    | root M N => rw [← subst0_eq_inst]; exact BetaStep.beta M N
    | appL _ ih => exact BetaStep.appL ih
    | appR _ ih => exact BetaStep.appR ih
    | lam _ ih => exact BetaStep.lam ih

theorem etaStep_iff (M N : Term) : EtaStep M N ↔ Eta M N := by
  constructor
  · intro h
    induction h with
    | eta M hM =>
      have hM' : ¬ Occurs 0 M := by
        rw [← hasFreeVar_eq_false_iff]; simpa using hM
      have key := rename_shift_neg 0 M hM'
      rw [shiftFn_zero] at key
      conv_lhs => rw [← key]
      exact Eta.root _
    | appL _ ih => exact Eta.appL ih
    | appR _ ih => exact Eta.appR ih
    | lam _ ih => exact Eta.lam ih
  · intro h
    induction h with
    | root P =>
      have h1 : ¬ hasFreeVar 0 (rename Nat.succ P) = true := by
        have := (hasFreeVar_eq_false_iff 0 (rename Nat.succ P)).2 (not_occurs_zero_rename_succ P)
        simp [this]
      have h2 := shift_neg_rename 0 P
      rw [shiftFn_zero] at h2
      have := EtaStep.eta (rename Nat.succ P) h1
      rwa [h2] at this
    | appL _ ih => exact EtaStep.appL ih
    | appR _ ih => exact EtaStep.appR ih
    | lam _ ih => exact EtaStep.lam ih

/-- The repository's βη-step is the union of the clean β- and η-steps. -/
theorem betaEtaStep_iff (M N : Term) : BetaEtaStep M N ↔ Beta M N ∨ Eta M N := by
  constructor
  · rintro (h | h)
    · exact Or.inl ((betaStep_iff _ _).1 h)
    · exact Or.inr ((etaStep_iff _ _).1 h)
  · rintro (h | h)
    · exact BetaEtaStep.beta ((betaStep_iff _ _).2 h)
    · exact BetaEtaStep.eta ((etaStep_iff _ _).2 h)


/-! ## Congruence of the reflexive-transitive closures -/

section Congr

variable {R : Term → Term → Prop}

theorem rtg_app (hL : ∀ {M M' N}, R M M' → R (app M N) (app M' N))
    (hR : ∀ {M N N'}, R N N' → R (app M N) (app M N'))
    {M M' N N' : Term} (h₁ : ReflTransGen R M M') (h₂ : ReflTransGen R N N') :
    ReflTransGen R (app M N) (app M' N') :=
  (h₁.lift (fun X => app X N) (fun _ _ h => hL h)).trans
    (h₂.lift (fun X => app M' X) (fun _ _ h => hR h))

theorem rtg_lam (hl : ∀ {M M'}, R M M' → R (lam M) (lam M'))
    {M M' : Term} (h : ReflTransGen R M M') : ReflTransGen R (lam M) (lam M') :=
  h.lift lam (fun _ _ h => hl h)

end Congr

/-! ## Parallel β-reduction and β-confluence (Takahashi) -/

/-- Parallel β-reduction. -/
inductive Par : Term → Term → Prop where
  | var (n : ℕ) : Par (var n) (var n)
  | app {M M' N N' : Term} : Par M M' → Par N N' → Par (app M N) (app M' N')
  | lam {M M' : Term} : Par M M' → Par (lam M) (lam M')
  | beta {M M' N N' : Term} : Par M M' → Par N N' →
      Par (app (lam M) N) (inst (cons N' var) M')

theorem Par.refl : ∀ M : Term, Par M M
  | .var n => Par.var n
  | .app M N => Par.app (Par.refl M) (Par.refl N)
  | .lam M => Par.lam (Par.refl M)

theorem Par.rename {M M' : Term} (h : Par M M') (f : ℕ → ℕ) :
    Par (Lambda.rename f M) (Lambda.rename f M') := by
  induction h generalizing f with
  | var n => exact Par.var _
  | app _ _ ih₁ ih₂ => exact Par.app (ih₁ f) (ih₂ f)
  | lam _ ih => exact Par.lam (ih _)
  | beta _ _ ih₁ ih₂ =>
    rw [rename_beta]
    exact Par.beta (ih₁ _) (ih₂ f)

theorem Par.inst {M M' : Term} (h : Par M M') {σ τ : ℕ → Term} (hσ : ∀ n, Par (σ n) (τ n)) :
    Par (Lambda.inst σ M) (Lambda.inst τ M') := by
  induction h generalizing σ τ with
  | var n => exact hσ n
  | app _ _ ih₁ ih₂ => exact Par.app (ih₁ hσ) (ih₂ hσ)
  | lam _ ih =>
    refine Par.lam (ih ?_)
    intro n
    cases n with
    | zero => exact Par.var 0
    | succ n => exact (hσ n).rename _
  | beta _ _ ih₁ ih₂ =>
    rw [inst_beta]
    refine Par.beta (ih₁ ?_) (ih₂ hσ)
    intro n
    cases n with
    | zero => exact Par.var 0
    | succ n => exact (hσ n).rename _

theorem Par.cons {M M' : Term} (h : Par M M') :
    ∀ n, Par (Lambda.cons M Term.var n) (Lambda.cons M' Term.var n)
  | 0 => h
  | _ + 1 => Par.var _

/-- The complete development. -/
def cd : Term → Term
  | var n => var n
  | app (lam M) N => inst (cons (cd N) var) (cd M)
  | app (var n) N => app (var n) (cd N)
  | app (app M₁ M₂) N => app (cd (app M₁ M₂)) (cd N)
  | lam M => lam (cd M)

theorem Par.lam_inv {M N : Term} (h : Par (Term.lam M) N) : ∃ M', N = Term.lam M' ∧ Par M M' := by
  cases h with
  | lam h => exact ⟨_, rfl, h⟩

/-- Triangle property. -/
theorem par_cd {M N : Term} (h : Par M N) : Par N (cd M) := by
  induction h with
  | var n => exact Par.var n
  | lam _ ih => exact Par.lam ih
  | beta _ _ ih₁ ih₂ => exact ih₁.inst (Par.cons ih₂)
  | @app M M' N N' h₁ _ ih₁ ih₂ =>
    cases M with
    | var n => cases h₁; exact Par.app ih₁ ih₂
    | app M₁ M₂ => exact Par.app ih₁ ih₂
    | lam A =>
      obtain ⟨A', rfl, _⟩ := h₁.lam_inv
      obtain ⟨B, hB, hA'⟩ := ih₁.lam_inv
      simp only [cd] at hB
      cases hB
      exact Par.beta hA' ih₂

theorem par_diamond {M N₁ N₂ : Term} (h₁ : Par M N₁) (h₂ : Par M N₂) :
    ∃ P, Par N₁ P ∧ Par N₂ P :=
  ⟨cd M, par_cd h₁, par_cd h₂⟩

theorem Beta.par {M N : Term} (h : Beta M N) : Par M N := by
  induction h with
  | root M N => exact Par.beta (Par.refl M) (Par.refl N)
  | appL _ ih => exact Par.app ih (Par.refl _)
  | appR _ ih => exact Par.app (Par.refl _) ih
  | lam _ ih => exact Par.lam ih

theorem Par.betaStar {M N : Term} (h : Par M N) : ReflTransGen Beta M N := by
  induction h with
  | var n => exact ReflTransGen.refl
  | app _ _ ih₁ ih₂ => exact rtg_app (R := Beta) Beta.appL Beta.appR ih₁ ih₂
  | lam _ ih => exact rtg_lam (R := Beta) Beta.lam ih
  | beta _ _ ih₁ ih₂ =>
    exact (rtg_app (R := Beta) Beta.appL Beta.appR (rtg_lam (R := Beta) Beta.lam ih₁) ih₂).tail (Beta.root _ _)

theorem rtg_beta_iff_par {M N : Term} : ReflTransGen Beta M N ↔ ReflTransGen Par M N := by
  constructor
  · intro h; exact ReflTransGen.mono (fun _ _ h => Beta.par h) _ _ h
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.trans h.betaStar

/-- **β-confluence.** -/
theorem beta_confluent {M N₁ N₂ : Term} (h₁ : ReflTransGen Beta M N₁)
    (h₂ : ReflTransGen Beta M N₂) : Join (ReflTransGen Beta) N₁ N₂ := by
  rw [rtg_beta_iff_par] at h₁ h₂
  obtain ⟨P, hP₁, hP₂⟩ := Relation.church_rosser (r := Par)
    (fun a b c hab hac => by
      obtain ⟨d, hbd, hcd⟩ := par_diamond hab hac
      exact ⟨d, ReflGen.single hbd, ReflTransGen.single hcd⟩) h₁ h₂
  exact ⟨P, rtg_beta_iff_par.2 hP₁, rtg_beta_iff_par.2 hP₂⟩


/-! ## η: substitution, reflection through renaming, local confluence -/

theorem Eta.inst_step {M N : Term} (h : Eta M N) (σ : ℕ → Term) :
    Eta (Lambda.inst σ M) (Lambda.inst σ N) := by
  induction h generalizing σ with
  | root P =>
    have : Lambda.inst (up σ) (Lambda.rename Nat.succ P) = Lambda.rename Nat.succ (Lambda.inst σ P) := by
      rw [inst_rename, rename_inst]; rfl
    show Eta (Term.lam (app (Lambda.inst (up σ) (Lambda.rename Nat.succ P)) (Term.var 0))) _
    rw [this]
    exact Eta.root _
  | appL _ ih => exact Eta.appL (ih σ)
  | appR _ ih => exact Eta.appR (ih σ)
  | lam _ ih => exact Eta.lam (ih _)

theorem Eta.rename_step {M N : Term} (h : Eta M N) (f : ℕ → ℕ) :
    Eta (Lambda.rename f M) (Lambda.rename f N) := by
  rw [rename_eq_inst, rename_eq_inst]; exact h.inst_step _

theorem etaStar_rename {M N : Term} (h : ReflTransGen Eta M N) (f : ℕ → ℕ) :
    ReflTransGen Eta (rename f M) (rename f N) :=
  h.lift (rename f) (fun _ _ h => h.rename_step f)

theorem etaStar_inst (M : Term) {σ τ : ℕ → Term} (h : ∀ n, ReflTransGen Eta (σ n) (τ n)) :
    ReflTransGen Eta (inst σ M) (inst τ M) := by
  induction M generalizing σ τ with
  | var n => exact h n
  | app M N ihM ihN => exact rtg_app (R := Eta) Eta.appL Eta.appR (ihM h) (ihN h)
  | lam M ih =>
    refine rtg_lam (R := Eta) Eta.lam (ih ?_)
    intro n
    cases n with
    | zero => exact ReflTransGen.refl
    | succ n => exact etaStar_rename (h n) _

/-- An η-step out of a renamed term comes from an η-step of the original term. -/
theorem Eta.reflect_rename {X Y : Term} (h : Eta X Y) :
    ∀ (f : ℕ → ℕ) (M : Term), X = rename f M → ∃ M', Eta M M' ∧ Y = rename f M' := by
  induction h with
  | root P =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | app _ _ => simp [rename] at hM
    | lam M₁ =>
      simp only [rename, Term.lam.injEq] at hM
      cases M₁ with
      | var _ => simp [rename] at hM
      | lam _ => simp [rename] at hM
      | app M₁₁ M₁₂ =>
        simp only [rename, Term.app.injEq] at hM
        obtain ⟨h₁, h₂⟩ := hM
        cases M₁₂ with
        | app _ _ => simp [rename] at h₂
        | lam _ => simp [rename] at h₂
        | var k =>
          simp only [rename, Term.var.injEq] at h₂
          have hk : k = 0 := by cases k with
            | zero => rfl
            | succ k => simp at h₂
          subst hk
          have hno : ¬ Occurs 0 M₁₁ := by
            intro hocc
            have := occurs_rename (liftR f) 0 M₁₁ hocc
            rw [← h₁] at this
            exact not_occurs_zero_rename_succ P this
          set R' := rename Nat.pred M₁₁
          have hM₁₁ : M₁₁ = rename Nat.succ R' := eq_rename_succ_of_not_occurs M₁₁ hno
          rw [hM₁₁, rename_rename] at h₁
          have hc : liftR f ∘ Nat.succ = Nat.succ ∘ f := by funext n; rfl
          rw [hc, ← rename_rename] at h₁
          have hP : P = rename f R' := rename_injective Nat.succ_injective h₁
          refine ⟨R', ?_, hP⟩
          rw [hM₁₁]
          exact Eta.root R'
  | @appL A A' B _ ih =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | lam _ => simp [rename] at hM
    | app M₁ M₂ =>
      simp only [rename, Term.app.injEq] at hM
      obtain ⟨M₁', h₁, rfl⟩ := ih f M₁ hM.1
      exact ⟨app M₁' M₂, Eta.appL h₁, by simp [rename, hM.2]⟩
  | @appR A B B' _ ih =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | lam _ => simp [rename] at hM
    | app M₁ M₂ =>
      simp only [rename, Term.app.injEq] at hM
      obtain ⟨M₂', h₂, rfl⟩ := ih f M₂ hM.2
      exact ⟨app M₁ M₂', Eta.appR h₂, by simp [rename, hM.1]⟩
  | @lam A A' _ ih =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | app _ _ => simp [rename] at hM
    | lam M₁ =>
      simp only [rename, Term.lam.injEq] at hM
      obtain ⟨M₁', h₁, rfl⟩ := ih (liftR f) M₁ hM
      exact ⟨Term.lam M₁', Eta.lam h₁, rfl⟩

/-- A β-step out of a renamed term comes from a β-step of the original term. -/
theorem Beta.reflect_rename {X Y : Term} (h : Beta X Y) :
    ∀ (f : ℕ → ℕ) (M : Term), X = rename f M → ∃ M', Beta M M' ∧ Y = rename f M' := by
  induction h with
  | root A B =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | lam _ => simp [rename] at hM
    | app M₁ M₂ =>
      cases M₁ with
      | var _ => simp [rename] at hM
      | app _ _ => simp [rename] at hM
      | lam A₀ =>
        simp only [rename, Term.app.injEq, Term.lam.injEq] at hM
        obtain ⟨rfl, rfl⟩ := hM
        exact ⟨_, Beta.root A₀ M₂, (rename_beta f A₀ M₂).symm⟩
  | @appL A A' B _ ih =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | lam _ => simp [rename] at hM
    | app M₁ M₂ =>
      simp only [rename, Term.app.injEq] at hM
      obtain ⟨M₁', h₁, rfl⟩ := ih f M₁ hM.1
      exact ⟨app M₁' M₂, Beta.appL h₁, by simp [rename, hM.2]⟩
  | @appR A B B' _ ih =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | lam _ => simp [rename] at hM
    | app M₁ M₂ =>
      simp only [rename, Term.app.injEq] at hM
      obtain ⟨M₂', h₂, rfl⟩ := ih f M₂ hM.2
      exact ⟨app M₁ M₂', Beta.appR h₂, by simp [rename, hM.1]⟩
  | @lam A A' _ ih =>
    intro f M hM
    cases M with
    | var _ => simp [rename] at hM
    | app _ _ => simp [rename] at hM
    | lam M₁ =>
      simp only [rename, Term.lam.injEq] at hM
      obtain ⟨M₁', h₁, rfl⟩ := ih (liftR f) M₁ hM
      exact ⟨Term.lam M₁', Beta.lam h₁, rfl⟩


/-! ## Inversion lemmas -/

theorem not_eta_var {n : ℕ} {c : Term} : ¬ Eta (var n) c := by
  intro h; cases h

theorem not_beta_var {n : ℕ} {c : Term} : ¬ Beta (var n) c := by
  intro h; cases h

theorem eta_inv_lam {X c : Term} (h : Eta (lam X) c) :
    (∃ P, X = app (rename Nat.succ P) (var 0) ∧ c = P) ∨ (∃ X', Eta X X' ∧ c = lam X') := by
  generalize hx : Term.lam X = t at h
  cases h with
  | root _ => simp only [Term.lam.injEq] at hx; exact Or.inl ⟨_, hx, rfl⟩
  | appL _ => cases hx
  | appR _ => cases hx
  | lam h' => simp only [Term.lam.injEq] at hx; subst hx; exact Or.inr ⟨_, h', rfl⟩

theorem eta_inv_app {A B c : Term} (h : Eta (app A B) c) :
    (∃ A', Eta A A' ∧ c = app A' B) ∨ (∃ B', Eta B B' ∧ c = app A B') := by
  generalize hx : Term.app A B = t at h
  cases h with
  | root P => cases hx
  | appL h' =>
    simp only [Term.app.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; exact Or.inl ⟨_, h', rfl⟩
  | appR h' =>
    simp only [Term.app.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; exact Or.inr ⟨_, h', rfl⟩
  | lam _ => cases hx

theorem beta_inv_lam {X c : Term} (h : Beta (lam X) c) : ∃ X', Beta X X' ∧ c = lam X' := by
  generalize hx : Term.lam X = t at h
  cases h with
  | root _ _ => cases hx
  | appL _ => cases hx
  | appR _ => cases hx
  | lam h' => simp only [Term.lam.injEq] at hx; subst hx; exact ⟨_, h', rfl⟩

theorem beta_inv_app {A B c : Term} (h : Beta (app A B) c) :
    (∃ A₀, A = lam A₀ ∧ c = inst (cons B var) A₀) ∨ (∃ A', Beta A A' ∧ c = app A' B) ∨
      (∃ B', Beta B B' ∧ c = app A B') := by
  generalize hx : Term.app A B = t at h
  cases h with
  | root M N =>
    simp only [Term.app.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; exact Or.inl ⟨M, rfl, rfl⟩
  | appL h' =>
    simp only [Term.app.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; exact Or.inr (Or.inl ⟨_, h', rfl⟩)
  | appR h' =>
    simp only [Term.app.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
    exact Or.inr (Or.inr ⟨_, h', rfl⟩)
  | lam _ => cases hx

/-- An η-step inside the body `(↑P) 0` of an η-redex stays inside `↑P`. -/
theorem eta_redex_body {P X : Term} (h : Eta (app (rename Nat.succ P) (var 0)) X) :
    ∃ P', Eta P P' ∧ X = app (rename Nat.succ P') (var 0) := by
  rcases eta_inv_app h with ⟨A', hA, rfl⟩ | ⟨B', hB, _⟩
  · obtain ⟨P', hP, rfl⟩ := hA.reflect_rename Nat.succ P rfl
    exact ⟨P', hP, rfl⟩
  · exact absurd hB not_eta_var

/-! ## η is locally diamond (up to reflexivity) -/

section ReflGenCongr

theorem reflGen_appL {R : Term → Term → Prop} (hR : ∀ {M M' N}, R M M' → R (app M N) (app M' N))
    {M M' N : Term} (h : ReflGen R M M') : ReflGen R (app M N) (app M' N) := by
  cases h with
  | refl => exact ReflGen.refl
  | single h => exact ReflGen.single (hR h)

theorem reflGen_appR {R : Term → Term → Prop} (hR : ∀ {M N N'}, R N N' → R (app M N) (app M N'))
    {M N N' : Term} (h : ReflGen R N N') : ReflGen R (app M N) (app M N') := by
  cases h with
  | refl => exact ReflGen.refl
  | single h => exact ReflGen.single (hR h)

theorem reflGen_lam {R : Term → Term → Prop} (hR : ∀ {M M'}, R M M' → R (lam M) (lam M'))
    {M M' : Term} (h : ReflGen R M M') : ReflGen R (lam M) (lam M') := by
  cases h with
  | refl => exact ReflGen.refl
  | single h => exact ReflGen.single (hR h)

end ReflGenCongr

theorem eta_diamond {a b : Term} (h₁ : Eta a b) :
    ∀ {c : Term}, Eta a c → ∃ d, ReflGen Eta b d ∧ ReflGen Eta c d := by
  induction h₁ with
  | root P =>
    intro c h₂
    rcases eta_inv_lam h₂ with ⟨P', hP', hc⟩ | ⟨X', hX', rfl⟩
    · simp only [Term.app.injEq, and_true] at hP'
      rw [hc, ← rename_injective Nat.succ_injective hP']
      exact ⟨P, ReflGen.refl, ReflGen.refl⟩
    · obtain ⟨P', hP, rfl⟩ := eta_redex_body hX'
      exact ⟨P', ReflGen.single hP, ReflGen.single (Eta.root P')⟩
  | @appL A A' B _ ih =>
    intro c h₂
    rcases eta_inv_app h₂ with ⟨A'', hA, rfl⟩ | ⟨B', hB, rfl⟩
    · obtain ⟨d, hd₁, hd₂⟩ := ih hA
      exact ⟨app d B, reflGen_appL (R := Eta) Eta.appL hd₁, reflGen_appL (R := Eta) Eta.appL hd₂⟩
    · exact ⟨app A' B', ReflGen.single (Eta.appR hB), ReflGen.single (Eta.appL ‹_›)⟩
  | @appR A B B' _ ih =>
    intro c h₂
    rcases eta_inv_app h₂ with ⟨A', hA, rfl⟩ | ⟨B'', hB, rfl⟩
    · exact ⟨app A' B', ReflGen.single (Eta.appL hA), ReflGen.single (Eta.appR ‹_›)⟩
    · obtain ⟨d, hd₁, hd₂⟩ := ih hB
      exact ⟨app A d, reflGen_appR (R := Eta) Eta.appR hd₁, reflGen_appR (R := Eta) Eta.appR hd₂⟩
  | @lam M M' hM ih =>
    intro c h₂
    rcases eta_inv_lam h₂ with ⟨P, rfl, hc⟩ | ⟨X', hX', rfl⟩
    · obtain ⟨P', hP, rfl⟩ := eta_redex_body hM
      rw [hc]
      exact ⟨P', ReflGen.single (Eta.root P'), ReflGen.single hP⟩
    · obtain ⟨d, hd₁, hd₂⟩ := ih hX'
      exact ⟨lam d, reflGen_lam (R := Eta) Eta.lam hd₁, reflGen_lam (R := Eta) Eta.lam hd₂⟩

theorem eta_confluent {M N₁ N₂ : Term} (h₁ : ReflTransGen Eta M N₁)
    (h₂ : ReflTransGen Eta M N₂) : Join (ReflTransGen Eta) N₁ N₂ :=
  Relation.church_rosser (fun _ _ _ hab hac => by
    obtain ⟨d, hbd, hcd⟩ := eta_diamond hab hac
    exact ⟨d, hbd, hcd.to_reflTransGen⟩) h₁ h₂

/-! ## The β/η square -/

theorem beta_eta_square {a b : Term} (h₁ : Beta a b) :
    ∀ {c : Term}, Eta a c → ∃ d, ReflTransGen Eta b d ∧ ReflGen Beta c d := by
  induction h₁ with
  | root A B =>
    intro c h₂
    rcases eta_inv_app h₂ with ⟨A₁, hA, rfl⟩ | ⟨B', hB, rfl⟩
    · rcases eta_inv_lam hA with ⟨P, rfl, hc⟩ | ⟨A', hA', rfl⟩
      · rw [hc]
        refine ⟨app P B, ?_, ReflGen.refl⟩
        have : inst (cons B var) (app (rename Nat.succ P) (var 0)) = app P B := by
          simp only [inst, inst_rename]
          have : (cons B var ∘ Nat.succ) = var := by funext n; rfl
          rw [this, inst_var]; rfl
        rw [this]
      · exact ⟨inst (cons B var) A', ReflTransGen.single (hA'.inst_step _),
          ReflGen.single (Beta.root A' B)⟩
    · refine ⟨inst (cons B' var) A, etaStar_inst A ?_, ReflGen.single (Beta.root A B')⟩
      intro n
      cases n with
      | zero => exact ReflTransGen.single hB
      | succ n => exact ReflTransGen.refl
  | @appL A A' B _ ih =>
    intro c h₂
    rcases eta_inv_app h₂ with ⟨A₁, hA, rfl⟩ | ⟨B', hB, rfl⟩
    · obtain ⟨d, hd₁, hd₂⟩ := ih hA
      exact ⟨app d B, rtg_app (R := Eta) Eta.appL Eta.appR hd₁ ReflTransGen.refl,
        reflGen_appL (R := Beta) Beta.appL hd₂⟩
    · exact ⟨app A' B', ReflTransGen.single (Eta.appR hB), ReflGen.single (Beta.appL ‹_›)⟩
  | @appR A B B' _ ih =>
    intro c h₂
    rcases eta_inv_app h₂ with ⟨A₁, hA, rfl⟩ | ⟨B₁, hB, rfl⟩
    · exact ⟨app A₁ B', ReflTransGen.single (Eta.appL hA), ReflGen.single (Beta.appR ‹_›)⟩
    · obtain ⟨d, hd₁, hd₂⟩ := ih hB
      exact ⟨app A d, rtg_app (R := Eta) Eta.appL Eta.appR ReflTransGen.refl hd₁,
        reflGen_appR (R := Beta) Beta.appR hd₂⟩
  | @lam M M' hM ih =>
    intro c h₂
    rcases eta_inv_lam h₂ with ⟨P, rfl, hc⟩ | ⟨X', hX', rfl⟩
    · rw [hc]
      rcases beta_inv_app hM with ⟨A₀, hA₀, rfl⟩ | ⟨A', hA', rfl⟩ | ⟨B', hB', _⟩
      · cases P with
        | var _ => simp [rename] at hA₀
        | app _ _ => simp [rename] at hA₀
        | lam P₀ =>
          simp only [rename, Term.lam.injEq] at hA₀
          subst hA₀
          rw [inst_cons_var_zero_rename]
          exact ⟨lam P₀, ReflTransGen.refl, ReflGen.refl⟩
      · obtain ⟨P', hP, rfl⟩ := hA'.reflect_rename Nat.succ P rfl
        exact ⟨P', ReflTransGen.single (Eta.root P'), ReflGen.single hP⟩
      · exact absurd hB' not_beta_var
    · obtain ⟨d, hd₁, hd₂⟩ := ih hX'
      exact ⟨lam d, rtg_lam (R := Eta) Eta.lam hd₁, reflGen_lam (R := Beta) Beta.lam hd₂⟩

/-! ## Abstract commutation and Hindley–Rosen -/

section Abstract

variable {α : Type*} {R S : α → α → Prop}

theorem commute_strip
    (sq : ∀ a b c, R a b → S a c → ∃ d, ReflTransGen S b d ∧ ReflGen R c d)
    {a b c : α} (hab : R a b) (hac : ReflTransGen S a c) :
    ∃ d, ReflTransGen S b d ∧ ReflGen R c d := by
  induction hac with
  | refl => exact ⟨b, ReflTransGen.refl, ReflGen.single hab⟩
  | @tail c' c _ hc'c ih =>
    obtain ⟨d', hbd', hc'd'⟩ := ih
    cases hc'd' with
    | refl => exact ⟨c, hbd'.tail hc'c, ReflGen.refl⟩
    | single hR =>
      obtain ⟨e, hd'e, hce⟩ := sq _ _ _ hR hc'c
      exact ⟨e, hbd'.trans hd'e, hce⟩

theorem commute_star
    (sq : ∀ a b c, R a b → S a c → ∃ d, ReflTransGen S b d ∧ ReflGen R c d)
    {a b c : α} (hab : ReflTransGen R a b) (hac : ReflTransGen S a c) :
    ∃ d, ReflTransGen S b d ∧ ReflTransGen R c d := by
  induction hab with
  | refl => exact ⟨c, hac, ReflTransGen.refl⟩
  | @tail b' b _ hb'b ih =>
    obtain ⟨d', hb'd', hcd'⟩ := ih
    obtain ⟨e, hbe, hd'e⟩ := commute_strip sq hb'b hb'd'
    exact ⟨e, hbe, hcd'.trans hd'e.to_reflTransGen⟩

/-- Hindley–Rosen: two confluent relations that commute have a confluent union. -/
theorem hindley_rosen
    (cR : ∀ {a b c}, ReflTransGen R a b → ReflTransGen R a c → Join (ReflTransGen R) b c)
    (cS : ∀ {a b c}, ReflTransGen S a b → ReflTransGen S a c → Join (ReflTransGen S) b c)
    (com : ∀ {a b c}, ReflTransGen R a b → ReflTransGen S a c →
      ∃ d, ReflTransGen S b d ∧ ReflTransGen R c d)
    {a b c : α} (hab : ReflTransGen (fun x y => R x y ∨ S x y) a b)
    (hac : ReflTransGen (fun x y => R x y ∨ S x y) a c) :
    Join (ReflTransGen (fun x y => R x y ∨ S x y)) b c := by
  let T : α → α → Prop := fun x y => R x y ∨ S x y
  let U : α → α → Prop := fun x y => ReflTransGen R x y ∨ ReflTransGen S x y
  have hTU : ∀ x y, ReflTransGen T x y → ReflTransGen U x y := fun x y h =>
    ReflTransGen.mono (fun x y h => h.elim (fun h => Or.inl (ReflTransGen.single h))
      (fun h => Or.inr (ReflTransGen.single h))) _ _ h
  have hR : ∀ x y, ReflTransGen R x y → ReflTransGen T x y := fun x y h =>
    ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h
  have hS : ∀ x y, ReflTransGen S x y → ReflTransGen T x y := fun x y h =>
    ReflTransGen.mono (fun _ _ h => Or.inr h) _ _ h
  have hUT : ∀ x y, ReflTransGen U x y → ReflTransGen T x y := by
    intro x y h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.trans (h.elim (hR _ _) (hS _ _))
  obtain ⟨d, hbd, hcd⟩ := Relation.church_rosser (r := U) (fun x y z hxy hxz => by
    rcases hxy with hxy | hxy <;> rcases hxz with hxz | hxz
    · obtain ⟨d, h₁, h₂⟩ := cR hxy hxz
      exact ⟨d, ReflGen.single (Or.inl h₁), ReflTransGen.single (Or.inl h₂)⟩
    · obtain ⟨d, h₁, h₂⟩ := com hxy hxz
      exact ⟨d, ReflGen.single (Or.inr h₁), ReflTransGen.single (Or.inl h₂)⟩
    · obtain ⟨d, h₁, h₂⟩ := com hxz hxy
      exact ⟨d, ReflGen.single (Or.inl h₂), ReflTransGen.single (Or.inr h₁)⟩
    · obtain ⟨d, h₁, h₂⟩ := cS hxy hxz
      exact ⟨d, ReflGen.single (Or.inr h₁), ReflTransGen.single (Or.inr h₂)⟩)
    (hTU _ _ hab) (hTU _ _ hac)
  exact ⟨d, hUT _ _ hbd, hUT _ _ hcd⟩

end Abstract

/-! ## Church–Rosser for the repository's βη -/

/-- Confluence of the clean union `Beta ∪ Eta`. -/
theorem betaEta_confluent {M N₁ N₂ : Term}
    (h₁ : ReflTransGen (fun x y => Beta x y ∨ Eta x y) M N₁)
    (h₂ : ReflTransGen (fun x y => Beta x y ∨ Eta x y) M N₂) :
    Join (ReflTransGen (fun x y => Beta x y ∨ Eta x y)) N₁ N₂ :=
  hindley_rosen beta_confluent eta_confluent
    (commute_star (fun _ _ _ hab hac => beta_eta_square hab hac)) h₁ h₂

theorem betaEtaStep_eq : BetaEtaStep = fun x y => Beta x y ∨ Eta x y := by
  funext x y; exact propext (betaEtaStep_iff x y)

/-- The repository's `BetaEtaClosure` is the reflexive-transitive closure of `BetaEtaStep`. -/
theorem betaEtaClosure_iff {M N : Term} : BetaEtaClosure M N ↔ ReflTransGen BetaEtaStep M N := by
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | step s _ ih => exact ReflTransGen.head s ih
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact BetaEtaClosure.refl _
    | head s _ ih => exact BetaEtaClosure.step s ih

/-- **Confluence** of the repository's `→*βη`. -/
theorem betaEtaClosure_confluent {M N₁ N₂ : Term} (h₁ : BetaEtaClosure M N₁)
    (h₂ : BetaEtaClosure M N₂) : ∃ P, BetaEtaClosure N₁ P ∧ BetaEtaClosure N₂ P := by
  rw [betaEtaClosure_iff, betaEtaStep_eq] at h₁ h₂
  obtain ⟨P, hP₁, hP₂⟩ := betaEta_confluent h₁ h₂
  refine ⟨P, ?_, ?_⟩ <;> rw [betaEtaClosure_iff, betaEtaStep_eq] <;> assumption

/-- **Church–Rosser** for the repository's `=βη`: convertible terms have a common reduct. -/
theorem church_rosser {M N : Term} (h : BetaEtaConv M N) :
    ∃ P, BetaEtaClosure M P ∧ BetaEtaClosure N P := by
  induction h with
  | refl M => exact ⟨M, BetaEtaClosure.refl M, BetaEtaClosure.refl M⟩
  | step s _ ih =>
    obtain ⟨P, h₁, h₂⟩ := ih
    exact ⟨P, BetaEtaClosure.step s h₁, h₂⟩
  | stepInv s _ ih =>
    obtain ⟨P, h₁, h₂⟩ := ih
    obtain ⟨Q, hQ₁, hQ₂⟩ := betaEtaClosure_confluent (BetaEtaClosure.single s) h₁
    exact ⟨Q, hQ₁, BetaEtaClosure.trans' h₂ hQ₂⟩

/-- Conversely, a common reduct gives a conversion (so `church_rosser` is an equivalence). -/
theorem conv_iff_common_reduct {M N : Term} :
    BetaEtaConv M N ↔ ∃ P, BetaEtaClosure M P ∧ BetaEtaClosure N P := by
  refine ⟨church_rosser, ?_⟩
  rintro ⟨P, h₁, h₂⟩
  exact BetaEtaConv.trans' (BetaEtaConv.of_closure h₁) (BetaEtaConv.symm' (BetaEtaConv.of_closure h₂))

/-! ## Separation of normal forms -/

/-- `M` is βη-normal for the repository's step relation. -/
def Normal (M : Term) : Prop := ∀ N, ¬ BetaEtaStep M N

theorem eq_of_closure_of_normal {M N : Term} (hM : Normal M) (h : BetaEtaClosure M N) : N = M := by
  cases h with
  | refl => rfl
  | step s _ => exact absurd s (hM _)

/-- **Separation**: βη-convertible normal forms are equal. -/
theorem eq_of_conv_of_normal {M N : Term} (hM : Normal M) (hN : Normal N)
    (h : BetaEtaConv M N) : M = N := by
  obtain ⟨P, h₁, h₂⟩ := church_rosser h
  rw [← eq_of_closure_of_normal hM h₁, eq_of_closure_of_normal hN h₂]

/-- Terms built only from variables and abstractions. -/
def AppFree : Term → Prop
  | var _ => True
  | app _ _ => False
  | lam M => AppFree M

theorem appFree_normal {M : Term} (hM : AppFree M) : Normal M := by
  intro N h
  rw [betaEtaStep_iff] at h
  induction M generalizing N with
  | var n => rcases h with h | h; exacts [not_beta_var h, not_eta_var h]
  | app _ _ => exact hM
  | lam M ih =>
    rcases h with h | h
    · obtain ⟨X', hX', rfl⟩ := beta_inv_lam h
      exact ih hM X' (Or.inl hX')
    · rcases eta_inv_lam h with ⟨P, rfl, rfl⟩ | ⟨X', hX', rfl⟩
      · exact hM
      · exact ih hM X' (Or.inr hX')

theorem normal_tru : Normal Term.tru := appFree_normal trivial
theorem normal_fls : Normal Term.fls := appFree_normal trivial
theorem normal_I : Normal Term.I := appFree_normal trivial

/-- The Church booleans `λλ.1` and `λλ.0` are not βη-convertible. -/
theorem tru_not_conv_fls : ¬ BetaEtaConv Term.tru Term.fls := fun h => by
  have := eq_of_conv_of_normal normal_tru normal_fls h
  simp [Term.tru, Term.fls, Term.K] at this

theorem I_not_conv_K : ¬ BetaEtaConv Term.I Term.K := fun h => by
  have := eq_of_conv_of_normal normal_I normal_tru h
  simp [Term.I, Term.tru, Term.K] at this

/-- The Church numerals `0` and `1` are not βη-convertible (`1` η-reduces to `I`). -/
theorem zero_not_conv_one : ¬ BetaEtaConv Term.zero Term.one := fun h => by
  have h1 : BetaEtaConv Term.one Term.I := by
    refine BetaEtaConv.step (BetaEtaStep.eta (EtaStep.lam (EtaStep.eta (var 1) (by decide)))) ?_
    exact BetaEtaConv.refl _
  have := eq_of_conv_of_normal normal_fls normal_I (BetaEtaConv.trans' h h1)
  simp [Term.fls, Term.I] at this

end NaturalCoherence.Lambda
