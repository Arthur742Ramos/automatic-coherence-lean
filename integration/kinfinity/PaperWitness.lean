module
public import PathRealization
@[expose] public section

/-! # What the two witnesses in paper §8 do, and do not, realize
The proof-relevant reduction syntax and fixed-span classification below are a
4.36 transcription of the finite source slice in Arthur742Ramos/HigherLambdaModel,
commit 415ef023cfb40bceec920ede661e5f2fc68ae583 (MIT), specifically
Lambda/Reduction.lean, Lambda/NTerms.lean and KInfinity/Examples.lean.
The syntax uses the identical de Bruijn terms, shift and substitution of Solution.
The adapter and nonfactorization results are additional lemmas, not a new
interpretation of the two paper points as loops. -/
namespace HigherLambdaModel.Lambda.ExtensionalKan.PaperWitness
open Term HigherTerms
set_option linter.unusedVariables false
set_option linter.defProp false
set_option backward.isDefEq.respectTransparency false
set_option backward.proofsInPublic true

/-- A proof-relevant single β-step witness. This keeps the exact reduction
shape in `Type`, unlike `BetaStep` which lives in `Prop`. -/
inductive BetaStepWitness : Term → Term → Type where
  | beta : ∀ M N, BetaStepWitness (app (lam M) N) (M[N])
  | appL : ∀ {M M' N}, BetaStepWitness M M' → BetaStepWitness (app M N) (app M' N)
  | appR : ∀ {M N N'}, BetaStepWitness N N' → BetaStepWitness (app M N) (app M N')
  | lam : ∀ {M M'}, BetaStepWitness M M' → BetaStepWitness (Term.lam M) (Term.lam M')

namespace BetaStepWitness

/-- Forget a proof-relevant β-step witness to the ordinary proposition-valued
β-step relation. -/
def toBetaStep : BetaStepWitness M N → BetaStep M N
  | .beta M N => BetaStep.beta M N
  | .appL h => BetaStep.appL h.toBetaStep
  | .appR h => BetaStep.appR h.toBetaStep
  | .lam h => BetaStep.lam h.toBetaStep

end BetaStepWitness

/-- A proof-relevant single η-step witness. This keeps the exact reduction
shape in `Type`, unlike `EtaStep` which lives in `Prop`. -/
inductive EtaStepWitness : Term → Term → Type where
  | eta : ∀ M, ¬hasFreeVar 0 M = true →
      EtaStepWitness (Term.lam (app M (var 0))) (shift (-1) 0 M)
  | appL : ∀ {M M' N}, EtaStepWitness M M' → EtaStepWitness (app M N) (app M' N)
  | appR : ∀ {M N N'}, EtaStepWitness N N' → EtaStepWitness (app M N) (app M N')
  | lam : ∀ {M M'}, EtaStepWitness M M' → EtaStepWitness (Term.lam M) (Term.lam M')

namespace EtaStepWitness

/-- Forget a proof-relevant η-step witness to the ordinary proposition-valued
η-step relation. -/
def toEtaStep : EtaStepWitness M N → EtaStep M N
  | .eta M h => EtaStep.eta M h
  | .appL h => EtaStep.appL h.toEtaStep
  | .appR h => EtaStep.appR h.toEtaStep
  | .lam h => EtaStep.lam h.toEtaStep

end EtaStepWitness

/-- A proof-relevant single βη-step witness. This retains which branch and
which congruence shape produced the step. -/
inductive BetaEtaStepWitness : Term → Term → Type where
  | beta : ∀ {M N}, BetaStepWitness M N → BetaEtaStepWitness M N
  | eta : ∀ {M N}, EtaStepWitness M N → BetaEtaStepWitness M N

namespace BetaEtaStepWitness

/-- Forget a proof-relevant βη-step witness to the ordinary proposition-valued
βη-step relation. -/
def toBetaEtaStep : BetaEtaStepWitness M N → BetaEtaStep M N
  | .beta h => BetaEtaStep.beta h.toBetaStep
  | .eta h => BetaEtaStep.eta h.toEtaStep

end BetaEtaStepWitness

inductive NTerm1Witness : Term → Term → Type where
  | redex : BetaEtaStepWitness M N → NTerm1Witness M N
  | seq : NTerm1Witness M P → NTerm1Witness P N → NTerm1Witness M N
  | refl : NTerm1Witness M M

/-- The open source term `(λz.xz) y` from the paper's β/η nonequivalence
example, in de Bruijn form with free variables `x = var 1` and `y = var 0`. -/
def betaEtaPaperSource : Term :=
  (ƛ ((var 2) @ (var 0))) @ (var 0)

/-- The common target `xy` of the β-side and η-side contractions from
`betaEtaPaperSource`. -/
def betaEtaPaperTarget : Term :=
  (var 1) @ (var 0)

/-- The direct β-contraction `(λz.xz) y →β xy`, kept as a proof-relevant
one-step witness. -/
def betaEtaPaper_betaWitness :
    BetaEtaStepWitness betaEtaPaperSource betaEtaPaperTarget :=
  BetaEtaStepWitness.beta (BetaStepWitness.beta ((var 2) @ (var 0)) (var 0))

/-- The η-side contraction `(λz.xz) y →η xy`, kept as a proof-relevant
one-step witness. -/
def betaEtaPaper_etaWitness :
    BetaEtaStepWitness betaEtaPaperSource betaEtaPaperTarget := by
  apply BetaEtaStepWitness.eta
  apply EtaStepWitness.appL
  refine EtaStepWitness.eta (var 2) ?_
  simp [Term.hasFreeVar]

/-- The paper's β-side witness packaged in the new proof-relevant explicit
1-term language. -/
def betaEtaPaper_beta1Witness :
    NTerm1Witness betaEtaPaperSource betaEtaPaperTarget :=
  .redex betaEtaPaper_betaWitness

/-- The paper's η-side witness packaged in the new proof-relevant explicit
1-term language. -/
def betaEtaPaper_eta1Witness :
    NTerm1Witness betaEtaPaperSource betaEtaPaperTarget :=
  .redex betaEtaPaper_etaWitness

/-- A proof-relevant wrapper for the two direct one-step witnesses appearing in
the paper's Example 4.2 source-to-target span. Unlike `NTerm1.redex`, this type
remembers whether the chosen witness was the β-side or η-side contraction. -/
inductive Example42DirectWitness where
  | beta
  | eta
deriving DecidableEq

/-- Forget the paper's direct witness tag into the general proof-relevant
one-step βη witness layer. -/
def Example42DirectWitness.toStepWitness : Example42DirectWitness →
    BetaEtaStepWitness betaEtaPaperSource betaEtaPaperTarget
  | .beta => betaEtaPaper_betaWitness
  | .eta => betaEtaPaper_etaWitness

/-- Forget the proof-relevant witness choice back to the repository's ordinary
proof-relevant explicit 1-term language. -/
def Example42DirectWitness.toNTerm1Witness : Example42DirectWitness →
    NTerm1Witness betaEtaPaperSource betaEtaPaperTarget
  | .beta => betaEtaPaper_beta1Witness
  | .eta => betaEtaPaper_eta1Witness

private theorem no_betaStepWitness_from_var
    {n : Nat} {N : Term} :
    BetaStepWitness (var n) N → False := by
  intro h
  cases h

private theorem no_etaStepWitness_from_var
    {n : Nat} {N : Term} :
    EtaStepWitness (var n) N → False := by
  intro h
  cases h

private theorem no_betaStepWitness_from_example42Body
    {N : Term} :
    BetaStepWitness ((var 2) @ (var 0)) N → False := by
  intro h
  cases h with
  | appL hL => exact no_betaStepWitness_from_var hL
  | appR hR => exact no_betaStepWitness_from_var hR

private theorem no_etaStepWitness_from_example42Body
    {N : Term} :
    EtaStepWitness ((var 2) @ (var 0)) N → False := by
  intro h
  cases h with
  | appL hL => exact no_etaStepWitness_from_var hL
  | appR hR => exact no_etaStepWitness_from_var hR

private theorem no_betaEtaStepWitness_from_target
    {N : Term} :
    BetaEtaStepWitness betaEtaPaperTarget N → False := by
  intro h
  cases h with
  | beta hb =>
      cases hb with
      | appL hL => exact no_betaStepWitness_from_var hL
      | appR hR => exact no_betaStepWitness_from_var hR
  | eta he =>
      cases he with
      | appL hL => exact no_etaStepWitness_from_var hL
      | appR hR => exact no_etaStepWitness_from_var hR

/-- Reflexive padding inside the paper's explicit proof-relevant 1-term
language. -/
inductive Example42Trivial :
    {M N : Term} → NTerm1Witness M N → Prop where
  | refl {M : Term} :
      Example42Trivial (NTerm1Witness.refl (M := M))
  | seq {M P N : Term}
      {t₁ : NTerm1Witness M P} {t₂ : NTerm1Witness P N} :
      Example42Trivial t₁ →
      Example42Trivial t₂ →
      Example42Trivial (NTerm1Witness.seq t₁ t₂)

private theorem example42Trivial_eq
    {M N : Term} {t : NTerm1Witness M N}
    (h : Example42Trivial t) :
    N = M := by
  induction h with
  | refl =>
      rfl
  | seq h₁ h₂ ih₁ ih₂ =>
      exact ih₂.trans ih₁

/-- β-reachability on the paper's explicit witness span: after removing
reflexive padding, the witness is the direct β contraction. -/
inductive Example42BetaReachable :
    {M N : Term} → NTerm1Witness M N → Prop where
  | beta :
      Example42BetaReachable betaEtaPaper_beta1Witness
  | seqLeft {M P N : Term}
      {t₁ : NTerm1Witness M P} {t₂ : NTerm1Witness P N} :
      Example42Trivial t₁ →
      Example42BetaReachable t₂ →
      Example42BetaReachable (NTerm1Witness.seq t₁ t₂)
  | seqRight {M P N : Term}
      {t₁ : NTerm1Witness M P} {t₂ : NTerm1Witness P N} :
      Example42BetaReachable t₁ →
      Example42Trivial t₂ →
      Example42BetaReachable (NTerm1Witness.seq t₁ t₂)

/-- η-reachability on the paper's explicit witness span: after removing
reflexive padding, the witness is the direct η contraction. -/
inductive Example42EtaReachable :
    {M N : Term} → NTerm1Witness M N → Prop where
  | eta :
      Example42EtaReachable betaEtaPaper_eta1Witness
  | seqLeft {M P N : Term}
      {t₁ : NTerm1Witness M P} {t₂ : NTerm1Witness P N} :
      Example42Trivial t₁ →
      Example42EtaReachable t₂ →
      Example42EtaReachable (NTerm1Witness.seq t₁ t₂)
  | seqRight {M P N : Term}
      {t₁ : NTerm1Witness M P} {t₂ : NTerm1Witness P N} :
      Example42EtaReachable t₁ →
      Example42Trivial t₂ →
      Example42EtaReachable (NTerm1Witness.seq t₁ t₂)

private theorem example42BetaReachable_endpoints
    {M N : Term} {t : NTerm1Witness M N}
    (h : Example42BetaReachable t) :
    M = betaEtaPaperSource ∧ N = betaEtaPaperTarget := by
  induction h with
  | beta =>
      constructor <;> rfl
  | seqLeft h₁ h₂ ih =>
      rcases ih with ⟨hP, hN⟩
      have hPM := example42Trivial_eq h₁
      constructor
      · exact hPM.symm.trans hP
      · exact hN
  | seqRight h₁ h₂ ih =>
      rcases ih with ⟨hM, hP⟩
      have hNP := example42Trivial_eq h₂
      constructor
      · exact hM
      · exact hNP.trans hP

private theorem example42EtaReachable_endpoints
    {M N : Term} {t : NTerm1Witness M N}
    (h : Example42EtaReachable t) :
    M = betaEtaPaperSource ∧ N = betaEtaPaperTarget := by
  induction h with
  | eta =>
      constructor <;> rfl
  | seqLeft h₁ h₂ ih =>
      rcases ih with ⟨hP, hN⟩
      have hPM := example42Trivial_eq h₁
      constructor
      · exact hPM.symm.trans hP
      · exact hN
  | seqRight h₁ h₂ ih =>
      rcases ih with ⟨hM, hP⟩
      have hNP := example42Trivial_eq h₂
      constructor
      · exact hM
      · exact hNP.trans hP

private theorem betaEtaPaperSource_ne_target :
    betaEtaPaperSource ≠ betaEtaPaperTarget := by
  decide

/-- Any explicit proof-relevant 1-term starting at the paper source or target is
either reflexive padding, β-reachable, or η-reachable. -/
private theorem example42NTerm1Witness_classify
    {M N : Term} (t : NTerm1Witness M N) :
    M = betaEtaPaperSource ∨ M = betaEtaPaperTarget →
      Example42Trivial t ∨ Example42BetaReachable t ∨ Example42EtaReachable t := by
  induction t with
  | refl =>
      intro hM
      exact Or.inl Example42Trivial.refl
  | redex s =>
      intro hM
      rcases hM with rfl | rfl
      · cases s with
        | beta hb =>
            cases hb with
            | beta M N =>
                exact Or.inr <| Or.inl <|
                  by simpa [betaEtaPaper_beta1Witness, betaEtaPaper_betaWitness]
                    using (Example42BetaReachable.beta :
                      Example42BetaReachable betaEtaPaper_beta1Witness)
            | appL hL =>
                cases hL with
                | lam hBody =>
                    exact False.elim (no_betaStepWitness_from_example42Body hBody)
            | appR hR =>
                exact False.elim (no_betaStepWitness_from_var hR)
        | eta he =>
            cases he with
            | appL hL =>
                cases hL with
                | eta M hFree =>
                    exact Or.inr <| Or.inr <|
                      by simpa [betaEtaPaper_eta1Witness, betaEtaPaper_etaWitness]
                        using (Example42EtaReachable.eta :
                          Example42EtaReachable betaEtaPaper_eta1Witness)
                | lam hBody =>
                    exact False.elim (no_etaStepWitness_from_example42Body hBody)
            | appR hR =>
                exact False.elim (no_etaStepWitness_from_var hR)
      · exact False.elim (no_betaEtaStepWitness_from_target s)
  | seq t₁ t₂ ih₁ ih₂ =>
      intro hM
      have h₁ := ih₁ hM
      rcases h₁ with h₁triv | h₁rest
      · have hPM := example42Trivial_eq h₁triv
        cases hPM
        have h₂ := ih₂ hM
        rcases h₂ with h₂triv | h₂rest
        · exact Or.inl (Example42Trivial.seq h₁triv h₂triv)
        · rcases h₂rest with h₂beta | h₂eta
          · exact Or.inr <| Or.inl
              (Example42BetaReachable.seqLeft h₁triv h₂beta)
          · exact Or.inr <| Or.inr
              (Example42EtaReachable.seqLeft h₁triv h₂eta)
      · rcases h₁rest with h₁beta | h₁eta
        · have hP := (example42BetaReachable_endpoints h₁beta).2
          cases hP
          have h₂ := ih₂ (Or.inr rfl)
          rcases h₂ with h₂triv | h₂rest
          · exact Or.inr <| Or.inl
              (Example42BetaReachable.seqRight h₁beta h₂triv)
          · rcases h₂rest with h₂beta | h₂eta
            · have hStart : betaEtaPaperTarget = betaEtaPaperSource :=
                (example42BetaReachable_endpoints h₂beta).1
              exact False.elim (betaEtaPaperSource_ne_target hStart.symm)
            · have hStart : betaEtaPaperTarget = betaEtaPaperSource :=
                (example42EtaReachable_endpoints h₂eta).1
              exact False.elim (betaEtaPaperSource_ne_target hStart.symm)
        · have hP := (example42EtaReachable_endpoints h₁eta).2
          cases hP
          have h₂ := ih₂ (Or.inr rfl)
          rcases h₂ with h₂triv | h₂rest
          · exact Or.inr <| Or.inr
              (Example42EtaReachable.seqRight h₁eta h₂triv)
          · rcases h₂rest with h₂beta | h₂eta
            · have hStart : betaEtaPaperTarget = betaEtaPaperSource :=
                (example42BetaReachable_endpoints h₂beta).1
              exact False.elim (betaEtaPaperSource_ne_target hStart.symm)
            · have hStart : betaEtaPaperTarget = betaEtaPaperSource :=
                (example42EtaReachable_endpoints h₂eta).1
              exact False.elim (betaEtaPaperSource_ne_target hStart.symm)

private theorem example42NTerm1Witness_beta_or_eta
    (t : NTerm1Witness betaEtaPaperSource betaEtaPaperTarget) :
    Example42BetaReachable t ∨ Example42EtaReachable t := by
  have h := example42NTerm1Witness_classify t (Or.inl rfl)
  rcases h with hTriv | hRest
  · have hEq : betaEtaPaperTarget = betaEtaPaperSource :=
        example42Trivial_eq (t := t) hTriv
    exact False.elim (betaEtaPaperSource_ne_target hEq.symm)
  · exact hRest

private theorem example42Eta1Witness_not_beta :
    ¬ Example42BetaReachable betaEtaPaper_eta1Witness := by
  intro h
  cases h

private theorem example42Beta1Witness_not_eta :
    ¬ Example42EtaReachable betaEtaPaper_beta1Witness := by
  intro h
  cases h

/-- The proof-relevant explicit Example 4.2 witness tag attached to an arbitrary
`NTerm1Witness betaEtaPaperSource betaEtaPaperTarget`, obtained from the
Prop-level β/η reachability classification. -/
noncomputable def example42NTerm1WitnessTag
    (t : NTerm1Witness betaEtaPaperSource betaEtaPaperTarget) :
    Example42DirectWitness := by
  classical
  exact if h : Example42BetaReachable t then .beta else .eta
/-- Rule-level transport preserves the paper's outer β/η choice; context
constructors are intentionally forgotten by the receiving TaggedStep. -/
def toTagged {M N} : BetaEtaStepWitness M N → TaggedStep M N
  | .beta h => .beta h.toBetaStep
  | .eta h  => .eta h.toEtaStep

theorem toTagged_forget {M N} (s : BetaEtaStepWitness M N) :
    (toTagged s).forget = s.toBetaEtaStep := Subsingleton.elim _ _

def direct (w : Example42DirectWitness) := toTagged w.toStepWitness

def tagOf {M N} : TaggedStep M N → Example42DirectWitness
  | .beta _ => .beta
  | .eta _ => .eta

theorem direct_recover (w : Example42DirectWitness) : tagOf (direct w) = w := by
  cases w <;> rfl

theorem direct_injective {u v : Example42DirectWitness} (h : direct u = direct v) :
    u = v := (direct_recover u).symm.trans ((congrArg tagOf h).trans (direct_recover v))

def prepend {M N P : Term} (t : NTerm1Witness M N) :
    TaggedReductionSeq N P → TaggedReductionSeq M P :=
  match t with
  | .refl => id
  | .redex s => fun tail => .step (toTagged s) tail
  | .seq a b => fun tail => prepend a (prepend b tail)

def encode {M N} (t : NTerm1Witness M N) : TaggedReductionSeq M N :=
  prepend t (.refl N)

def rules {M N} : TaggedReductionSeq M N → List Example42DirectWitness
  | .refl _ => []
  | .step s p => tagOf s :: rules p
  | .stepInv s p => tagOf s :: rules p

def trace {M N} : NTerm1Witness M N → List Example42DirectWitness
  | .refl => []
  | .redex s => [tagOf (toTagged s)]
  | .seq a b => trace a ++ trace b

theorem prepend_rules {M N P} (s : NTerm1Witness M N) (p : TaggedReductionSeq N P) :
    rules (prepend s p) = trace s ++ rules p := by
  induction s with
  | refl => rfl
  | redex => rfl
  | seq a b ia ib => simp only [prepend,trace,ia,ib,List.append_assoc]

theorem encode_rules {M N} (t : NTerm1Witness M N) : rules (encode t) = trace t := by
  simp [encode,prepend_rules,rules]

theorem trivial_trace {M N} {t : NTerm1Witness M N} (h : Example42Trivial t) :
    trace t = [] := by induction h <;> simp_all [trace]
theorem beta_trace {M N} {t : NTerm1Witness M N} (h : Example42BetaReachable t) :
    trace t = [.beta] := by
  induction h with
  | beta => rfl
  | seqLeft ht _ ih => simp [trace,trivial_trace ht,ih]
  | seqRight _ ht ih => simp [trace,trivial_trace ht,ih]
theorem eta_trace {M N} {t : NTerm1Witness M N} (h : Example42EtaReachable t) :
    trace t = [.eta] := by
  induction h with
  | eta => rfl
  | seqLeft ht _ ih => simp [trace,trivial_trace ht,ih]
  | seqRight _ ht ih => simp [trace,trivial_trace ht,ih]

/-- For EVERY paper witness on this span (not just the two direct constructors),
the actual revised reduction sequence has exactly one rule, the upstream classifier. -/
theorem encode_paper_span (t : NTerm1Witness betaEtaPaperSource betaEtaPaperTarget) :
    rules (encode t) = [example42NTerm1WitnessTag t] := by
  rw [encode_rules]
  by_cases h : Example42BetaReachable t
  · simp [example42NTerm1WitnessTag,h,beta_trace h]
  · exact (eta_trace ((example42NTerm1Witness_beta_or_eta t).resolve_left h)).trans
      (by simp [example42NTerm1WitnessTag,h])

theorem preserved_direct_classes (w : Example42DirectWitness) :
    example42NTerm1WitnessTag w.toNTerm1Witness = w := by
  have h := encode_paper_span w.toNTerm1Witness
  cases w with
  | beta => exact (List.cons.inj h).1.symm
  | eta => exact (List.cons.inj h).1.symm
/-- The constant simplicial carrier used in the pinned §8 source:
all simplicial degrees are the original object type, all operators identities. -/
def constantS (A : Type) : SimplicialSet where
  Simplex := fun _ => A
  face := fun _ _ => id
  degen := fun _ _ => id
  face_degen0_eq _ := rfl
  face_degen0_succ _ := rfl
  face_face := by intros; rfl
  face_degen_lt := by intros; rfl
  face_degen_eq := by intros; rfl
  face_degen_succ := by intros; rfl
  face_degen_gt := by intros; rfl
  degen_degen := by intros; rfl

def pivot (j : Nat) := if j=0 then 1 else 0
theorem pivot_ne (j : Nat) : pivot j ≠ j := by unfold pivot; split <;> omega
theorem pivot_le (n j : Nat) : pivot j ≤ n+1 := by unfold pivot; split <;> omega

theorem constant_facet_eq {A : Type} {n j} (L : Horn (constantS A) n j)
    {i k} (hi : i ≤ n+1) (hk : k ≤ n+1) (hij : i≠j) (hkj : k≠j) :
    L.facet i hij = L.facet k hkj := by
  cases n with
  | zero =>
    have := L.missing_le; have h : i=k := by omega
    subst k; rfl
  | succ m =>
    by_cases h : i=k
    · subst k; rfl
    · by_cases lt : i<k
      · exact (L.compatibility hi hk hij hkj lt).symm
      · exact L.compatibility hk hi hkj hij (by omega)

def constantKan (A : Type) : KanComplex where
  toSimplicialSet := constantS A
  fill := fun {n j} L => L.facet (pivot j) (pivot_ne j)
  fill_spec := fun {n j} L {i} hi hn => constant_facet_eq L (pivot_le n j) hi (pivot_ne j) hn

/-- This is an identification of the ACTUAL native path space, not a truncation. -/
def parallelEq {A : Type} {a b : A} (p q : (constantKan A).PathSpace a b) : p = q := by
  cases p with
  | mk s hs ht =>
    cases q with
    | mk t ks kt =>
      change s = a at hs
      change t = a at ks
      have h : s=t := hs.trans ks.symm
      cases h
      rfl

def toPaperEquality {A : Type} {a b : A} (p : (constantKan A).PathSpace a b) :
    PLift (a=b) := ⟨p.source.symm.trans p.target⟩

def fromPaperEquality {A : Type} {a b : A} (q : PLift (a=b)) :
    (constantKan A).PathSpace a b := ⟨a,rfl,q.down⟩

theorem paperEquality_left_inv {A : Type} {a b : A} (p : (constantKan A).PathSpace a b) :
    fromPaperEquality (toPaperEquality p) = p := parallelEq _ _

theorem paperEquality_right_inv {A : Type} {a b : A} (q : PLift (a=b)) :
    toPaperEquality (fromPaperEquality q) = q := Subsingleton.elim _ _

/-- The original K∞ points may distinguish the paper's witness classes as *objects*.
They then cannot be recovered from corresponding parallel edges in the same constant
carrier. This even rules out an arbitrary decoder, not just reading the underlying simplex. -/
theorem no_faithful_constant_edge_lift {A : Type} (point : Example42DirectWitness → A)
    (hne : point .beta ≠ point .eta) (a b : A) :
    ¬ ∃ (edge : Example42DirectWitness → (constantKan A).PathSpace a b)
        (read : (constantKan A).PathSpace a b → A),
      ∀ w, read (edge w) = point w := by
  rintro ⟨edge,read,h⟩
  exact hne ((h .beta).symm.trans ((congrArg read (parallelEq _ _)).trans (h .eta)))

/-- The same obstruction holds for the canonical equality-omega-groupoid on the paper
carrier, whose hom types are literally PLift(a=b). -/
theorem no_faithful_equality_edge_lift {A : Type} (point : Example42DirectWitness → A)
    (hne : point .beta ≠ point .eta) (a b : A) :
    ¬ ∃ (edge : Example42DirectWitness → PLift (a=b)) (read : PLift (a=b) → A),
      ∀ w, read (edge w) = point w := by
  rintro ⟨edge,read,h⟩
  exact hne ((h .beta).symm.trans
    ((congrArg read (Subsingleton.elim (edge .beta) (edge .eta))).trans (h .eta)))

#print axioms encode_paper_span
#print axioms no_faithful_constant_edge_lift

end HigherLambdaModel.Lambda.ExtensionalKan.PaperWitness

