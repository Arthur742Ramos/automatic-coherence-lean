module

public import HigherLambdaModel.Lambda.ExtensionalKanCore

@[expose] public section


namespace HigherLambdaModel.Lambda.ExtensionalKan

open Term HigherTerms

/-!
## Higher semantic / HoTFT layer for extensional Kan complexes.

This module contains the later Section 2 HoTFT API and the large semantic
coherence development, split out of `ExtensionalKan.lean` so edits to the
higher layer do not force recompilation of the simplicial/core interpreter.
-/

/-! ## Homotopy Type-Free Theory (Definition 2.10) -/

/-- Soundness of a single β-step in an extensional Kan complex. -/
theorem betaStep_sound
    (K : ExtensionalKanComplex) (M N : Term)
    (h : BetaStep M N) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ M =
    interpret K.toReflexiveKanComplex ρ N := by
  induction h generalizing ρ with
  | beta M N =>
    exact beta_sound K M N ρ
  | appL _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | appR _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | lam _ ih =>
    simp only [interpret]
    congr 1
    funext f
    exact ih (fun n => if n = 0 then f else ρ (n - 1))

/-- Soundness of a single η-step in an extensional Kan complex. -/
theorem etaStep_sound
    (K : ExtensionalKanComplex) (M N : Term)
    (h : EtaStep M N) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ M =
    interpret K.toReflexiveKanComplex ρ N := by
  induction h generalizing ρ with
  | eta M hfv =>
    have h_not_free : Term.hasFreeVar 0 M = false := by
      simp at hfv
      exact hfv
    simp only [interpret, ReflexiveKanComplex.app]
    have key : ∀ f, interpret K.toReflexiveKanComplex
                      (fun n => if n = 0 then f else ρ (n - 1)) M =
                   interpret K.toReflexiveKanComplex ρ (Term.shift (-1) 0 M) := by
      intro f
      exact interpret_unshift K.toReflexiveKanComplex M ρ f h_not_free
    have inner_eq : (fun f => K.F (interpret K.toReflexiveKanComplex
                                     (fun n => if n = 0 then f else ρ (n - 1)) M)
                                   (if True then f else ρ (0 - 1))) =
                    K.F (interpret K.toReflexiveKanComplex ρ (Term.shift (-1) 0 M)) := by
      funext f
      simp only [ite_true, key]
    rw [inner_eq]
    exact (K.epsilon (interpret K.toReflexiveKanComplex ρ (Term.shift (-1) 0 M))).symm
  | appL _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | appR _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | lam _ ih =>
    simp only [interpret]
    congr 1
    funext f
    exact ih (fun n => if n = 0 then f else ρ (n - 1))

/-- Soundness of a single βη-step in an extensional Kan complex. -/
theorem betaEtaStep_sound
    (K : ExtensionalKanComplex) (M N : Term)
    (h : BetaEtaStep M N) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ M =
    interpret K.toReflexiveKanComplex ρ N := by
  cases h with
  | beta hb => exact betaStep_sound K M N hb ρ
  | eta he => exact etaStep_sound K M N he ρ

/-- A single forward βη-step induces a semantic 1-conversion. At present this
basic edge is still obtained from equality soundness and is therefore
degenerate; nontrivial path structure enters when longer paths are composed via
`KanComplex.compPath`. -/
noncomputable def betaEtaStep_in_Theory1
    (K : ExtensionalKanComplex) (M N : Term) (h : BetaEtaStep M N) :
    Theory1 K M N :=
  Theory1.ofTheoryEq K (fun ρ => betaEtaStep_sound K M N h ρ)

/-- A single backward βη-step induces a semantic 1-conversion in the reverse
direction. -/
noncomputable def betaEtaStepInv_in_Theory1
    (K : ExtensionalKanComplex) (M N : Term) (h : BetaEtaStep N M) :
    Theory1 K M N :=
  Theory1.ofTheoryEq K (fun ρ => (betaEtaStep_sound K N M h ρ).symm)

/-- Equality-generated semantic 1-cell corresponding to the endpoint equality in
Proposition 2.1. -/
noncomputable def beta_nested_eq_in_Theory1
    (K : ExtensionalKanComplex) (M N P : Term) :
    Theory1 K (M[Term.app (Term.lam N) P]) (M[N[P]]) :=
  Theory1.ofTheoryEq K (fun ρ => beta_nested_compat K.toReflexiveKanComplex M N P ρ)

/-- Proof-relevant refinement of Proposition 2.1 in a fixed extensional Kan
complex: the outer-first and inner-first β-reduction orders for a nested redex
are related by a semantic 2-cell. -/
noncomputable def beta_nested_compat_in_Theory2
    (K : ExtensionalKanComplex) (M N P : Term) :
    Theory2 K
      (Theory1.comp K
        (betaEtaStep_in_Theory1 K _ _
          (BetaEtaStep.beta (BetaStep.beta M (Term.app (Term.lam N) P))))
        (beta_nested_eq_in_Theory1 K M N P))
      (Theory1.comp K
        (betaEtaStep_in_Theory1 K _ _
          (BetaEtaStep.beta (BetaStep.appR (BetaStep.beta N P))))
        (betaEtaStep_in_Theory1 K _ _
          (BetaEtaStep.beta (BetaStep.beta M (N[P]))))) := by
  let hOuter :
      TheoryEq K (Term.app (Term.lam M) (Term.app (Term.lam N) P))
        (M[Term.app (Term.lam N) P]) :=
    fun ρ =>
      betaEtaStep_sound K _ _
        (BetaEtaStep.beta (BetaStep.beta M (Term.app (Term.lam N) P))) ρ
  let hLeft :
      TheoryEq K (M[Term.app (Term.lam N) P]) (M[N[P]]) :=
    fun ρ => beta_nested_compat K.toReflexiveKanComplex M N P ρ
  let hInner :
      TheoryEq K (Term.app (Term.lam M) (Term.app (Term.lam N) P))
        (Term.app (Term.lam M) (N[P])) :=
    fun ρ =>
      betaEtaStep_sound K _ _
        (BetaEtaStep.beta (BetaStep.appR (BetaStep.beta N P))) ρ
  let hRight :
      TheoryEq K (Term.app (Term.lam M) (N[P])) (M[N[P]]) :=
    fun ρ =>
      betaEtaStep_sound K _ _
        (BetaEtaStep.beta (BetaStep.beta M (N[P]))) ρ
  let hOuterFirst :
      TheoryEq K (Term.app (Term.lam M) (Term.app (Term.lam N) P)) (M[N[P]]) :=
    fun ρ => (hOuter ρ).trans (hLeft ρ)
  let hInnerFirst :
      TheoryEq K (Term.app (Term.lam M) (Term.app (Term.lam N) P)) (M[N[P]]) :=
    fun ρ => (hInner ρ).trans (hRight ρ)
  have hFinalEq : hOuterFirst = hInnerFirst := by
    funext ρ
    exact Subsingleton.elim _ _
  simpa [beta_nested_eq_in_Theory1, hOuter, hLeft, hInner, hRight, hOuterFirst, hInnerFirst] using!
    (Theory2.trans K
      (Theory2.ofTheoryEqTrans K hOuter hLeft)
      (Theory2.trans K
        (Theory2.ofEq K
          (congrArg
            (fun h :
              TheoryEq K (Term.app (Term.lam M) (Term.app (Term.lam N) P)) (M[N[P]]) =>
                Theory1.ofTheoryEq K h)
            hFinalEq))
        (Theory2.symm K (Theory2.ofTheoryEqTrans K hInner hRight))))

/-- Every explicit βη path preserves interpretation in every extensional Kan
complex. This connects the proof-relevant higher-path layer directly to the
semantic equality layer. -/
theorem reductionSeq_sound
    (K : ExtensionalKanComplex) {M N : Term}
    (p : ReductionSeq M N) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ M =
    interpret K.toReflexiveKanComplex ρ N := by
  induction p generalizing ρ with
  | refl _ =>
    rfl
  | step s rest ih =>
    exact (betaEtaStep_sound K _ _ s ρ).trans (ih ρ)
  | stepInv s rest ih =>
    exact (betaEtaStep_sound K _ _ s ρ).symm.trans (ih ρ)

/-- Equality-generated semantic path interpretation of an explicit βη path.
This auxiliary bridge is used internally to compare the structural path
interpretation with the underlying equality semantics. -/
noncomputable def reductionSeq_eq_in_Theory1
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory1 K M N :=
  Theory1.ofTheoryEq K (fun ρ => reductionSeq_sound K p ρ)

/-- Structural semantic path interpretation of an explicit βη path. Single
steps still interpret to degenerate edges, but longer paths are composed using
the Kan-complex horn-filling operation and therefore need not collapse through
proof irrelevance. -/
noncomputable def reductionSeq_in_Theory1
    (K : ExtensionalKanComplex) {M N : Term} :
    ReductionSeq M N → Theory1 K M N
  | .refl M => fun ρ => K.reflPath (interpret K.toReflexiveKanComplex ρ M)
  | .step s rest => fun ρ =>
      Theory1.comp K (betaEtaStep_in_Theory1 K _ _ s) (reductionSeq_in_Theory1 K rest) ρ
  | .stepInv s rest => fun ρ =>
      Theory1.comp K (betaEtaStepInv_in_Theory1 K _ _ s) (reductionSeq_in_Theory1 K rest) ρ

/-- Any two parallel explicit βη paths induce the same equality-generated
semantic 1-conversion in a fixed model. This uses proof irrelevance at the
equality layer. -/
theorem reductionSeq_eq_in_Theory1_eq
    (K : ExtensionalKanComplex) {M N : Term}
    (p q : ReductionSeq M N) :
    reductionSeq_eq_in_Theory1 K p = reductionSeq_eq_in_Theory1 K q := by
  unfold reductionSeq_eq_in_Theory1
  have hproof :
      (fun ρ => reductionSeq_sound K p ρ) =
      (fun ρ => reductionSeq_sound K q ρ) :=
    Subsingleton.elim _ _
  exact congrArg (Theory1.ofTheoryEq K) hproof

/-- Every explicit βη path is structurally homotopic to its equality-generated
semantic interpretation in a fixed model. -/
noncomputable def reductionSeq_in_eq_in_Theory2
    (K : ExtensionalKanComplex) :
    {M N : Term} → (p : ReductionSeq M N) →
      Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_eq_in_Theory1 K p)
  | _, _, .refl M =>
      Theory2.ofEq K (Theory1.refl_eq_ofTheoryEq_refl K M)
  | _, _, .step s rest =>
      Theory2.trans K
        (Theory2.whiskerLeft K (betaEtaStep_in_Theory1 K _ _ s)
          (reductionSeq_in_eq_in_Theory2 K rest))
        (Theory2.ofTheoryEqTrans K
          (fun ρ => betaEtaStep_sound K _ _ s ρ)
          (fun ρ => reductionSeq_sound K rest ρ))
  | _, _, .stepInv s rest =>
      Theory2.trans K
        (Theory2.whiskerLeft K (betaEtaStepInv_in_Theory1 K _ _ s)
          (reductionSeq_in_eq_in_Theory2 K rest))
        (Theory2.ofTheoryEqTrans K
          (fun ρ => (betaEtaStep_sound K _ _ s ρ).symm)
          (fun ρ => reductionSeq_sound K rest ρ))

def HoTFT_eq (M N : Term) : Prop :=
  ∀ (K : ExtensionalKanComplex), TheoryEq K M N

scoped notation:50 M " =_HoTFT " N => HoTFT_eq M N

/-- Proof-relevant HoTFT 1-conversions: every extensional Kan complex supplies
an explicit semantic 1-simplex between the interpretations of the terms. -/
def HoTFT1 (M N : Term) : Sort _ :=
  ∀ (K : ExtensionalKanComplex), Theory1 K M N

/-- Proof-relevant HoTFT 2-conversions between parallel proof-relevant HoTFT
1-conversions. -/
def HoTFT2 {M N : Term} (α β : HoTFT1 M N) : Sort _ :=
  ∀ (K : ExtensionalKanComplex), Theory2 K (α K) (β K)

/-- Composition of proof-relevant HoTFT 1-conversions, modelwise. -/
noncomputable def HoTFT1.comp {L M N : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) : HoTFT1 L N :=
  fun K => Theory1.comp K (α K) (β K)

/-- Inversion of proof-relevant HoTFT 1-conversions, modelwise. -/
noncomputable def HoTFT1.inv {M N : Term} (α : HoTFT1 M N) : HoTFT1 N M :=
  fun K => Theory1.inv K (α K)

/-- Reflexivity of proof-relevant HoTFT 1-conversions. -/
noncomputable def HoTFT1.refl (M : Term) : HoTFT1 M M :=
  fun K => Theory1.refl K M

/-- Any equality-level HoTFT fact induces a proof-relevant HoTFT 1-conversion. -/
noncomputable def HoTFT1.ofHoTFTEq {M N : Term} (h : HoTFT_eq M N) : HoTFT1 M N :=
  fun K => Theory1.ofTheoryEq K (h K)

/-- A single forward βη-step induces a proof-relevant HoTFT 1-conversion. -/
noncomputable def betaEtaStep_in_HoTFT1 (M N : Term) (h : BetaEtaStep M N) :
    HoTFT1 M N :=
  fun K => betaEtaStep_in_Theory1 K M N h

/-- A single backward βη-step induces a proof-relevant HoTFT 1-conversion. -/
noncomputable def betaEtaStepInv_in_HoTFT1 (M N : Term) (h : BetaEtaStep N M) :
    HoTFT1 M N :=
  fun K => betaEtaStepInv_in_Theory1 K M N h

/-- Reflexivity of proof-relevant HoTFT 2-conversions. -/
noncomputable def HoTFT2.refl {M N : Term} (α : HoTFT1 M N) : HoTFT2 α α :=
  fun K => Theory2.refl K (α K)

/-- Symmetry of proof-relevant HoTFT 2-conversions, modelwise. -/
noncomputable def HoTFT2.symm {M N : Term} {α β : HoTFT1 M N} :
    HoTFT2 α β → HoTFT2 β α
  | η => fun K => Theory2.symm K (η K)

/-- Vertical composition of proof-relevant HoTFT 2-conversions, modelwise. -/
noncomputable def HoTFT2.trans {M N : Term} {α β γ : HoTFT1 M N} :
    HoTFT2 α β → HoTFT2 β γ → HoTFT2 α γ
  | η₁, η₂ => fun K => Theory2.trans K (η₁ K) (η₂ K)

/-- Left whiskering of proof-relevant HoTFT 2-conversions, modelwise. -/
noncomputable def HoTFT2.whiskerLeft {L M N : Term} (α : HoTFT1 L M)
    {β γ : HoTFT1 M N} :
    HoTFT2 β γ → HoTFT2 (HoTFT1.comp α β) (HoTFT1.comp α γ)
  | η => fun K => Theory2.whiskerLeft K (α K) (η K)

/-- Right whiskering of proof-relevant HoTFT 2-conversions, modelwise. -/
noncomputable def HoTFT2.whiskerRight {L M N : Term}
    {α β : HoTFT1 L M} (η : HoTFT2 α β) (γ : HoTFT1 M N) :
    HoTFT2 (HoTFT1.comp α γ) (HoTFT1.comp β γ) :=
  fun K => Theory2.whiskerRight K (η K) (γ K)

/-- A proof-relevant HoTFT triangle, represented modelwise by semantic
triangles. -/
def HoTFTTriangle {M₀ M₁ M₂ : Term}
    (α01 : HoTFT1 M₀ M₁) (α02 : HoTFT1 M₀ M₂) (α12 : HoTFT1 M₁ M₂) : Sort _ :=
  ∀ (K : ExtensionalKanComplex), TheoryTriangle K (α01 K) (α02 K) (α12 K)

/-- Every HoTFT 2-cell determines a HoTFT triangle with degenerate third
side. -/
noncomputable def HoTFT2.toTriangle {M N : Term}
    {α β : HoTFT1 M N} (η : HoTFT2 α β) :
    HoTFTTriangle α β (HoTFT1.refl N) :=
  fun K => Theory2.toTriangle K (η K)

/-- The chosen composition triangle at the HoTFT layer. -/
noncomputable def HoTFT1.compTriangle {L M N : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) :
    HoTFTTriangle α (HoTFT1.comp α β) β :=
  fun K => Theory1.compTriangle K (α K) (β K)

/-- The chosen source-degenerate triangle at the HoTFT layer. -/
noncomputable def HoTFT1.sourceDegenerateTriangle {M N : Term}
    (α : HoTFT1 M N) :
    HoTFTTriangle (HoTFT1.refl M) α α :=
  fun K => Theory1.sourceDegenerateTriangle K (α K)

/-- The auxiliary HoTFT triangle behind the associator 2-cell. -/
noncomputable def HoTFT1.assocTriangle {L M N P : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) (γ : HoTFT1 N P) :
    HoTFTTriangle α
      (HoTFT1.comp (HoTFT1.comp α β) γ)
      (HoTFT1.comp β γ) :=
  fun K => Theory1.assocTriangle K (α K) (β K) (γ K)

/-- The auxiliary HoTFT triangle behind right whiskering. -/
noncomputable def HoTFT1.whiskerRightTriangle {L M N : Term}
    {α β : HoTFT1 L M} (η : HoTFT2 α β) (γ : HoTFT1 M N) :
    HoTFTTriangle β (HoTFT1.comp α γ) γ :=
  fun K => Theory1.whiskerRightTriangle K (η K) (γ K)

/-- A proof-relevant HoTFT tetrahedron, represented modelwise by semantic
tetrahedra. -/
def HoTFTTetrahedron
    {M₀ M₁ M₂ M₃ : Term}
    {α01 : HoTFT1 M₀ M₁} {α02 : HoTFT1 M₀ M₂} {α03 : HoTFT1 M₀ M₃}
    {α12 : HoTFT1 M₁ M₂} {α13 : HoTFT1 M₁ M₃} {α23 : HoTFT1 M₂ M₃}
    (τ0 : HoTFTTriangle α12 α13 α23)
    (τ1 : HoTFTTriangle α02 α03 α23)
    (τ2 : HoTFTTriangle α01 α03 α13)
    (τ3 : HoTFTTriangle α01 α02 α12) : Sort _ :=
  ∀ (K : ExtensionalKanComplex), TheoryTetrahedron K (τ0 K) (τ1 K) (τ2 K) (τ3 K)

/-- Degenerating a HoTFT triangle along its middle face produces a HoTFT
tetrahedron whose middle face is the reflexive HoTFT 2-cell on that middle
edge. -/
noncomputable def HoTFTTriangle.reflTetrahedron
    {M₀ M₁ M₂ : Term}
    {α01 : HoTFT1 M₀ M₁} {α02 : HoTFT1 M₀ M₂} {α12 : HoTFT1 M₁ M₂}
    (τ : HoTFTTriangle α01 α02 α12) :
    HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl α12))
      (HoTFT2.toTriangle (HoTFT2.refl α02))
      τ
      τ :=
  fun K => TheoryTriangle.reflTetrahedron K (τ K)

/-- HoTFT triangle-comparison 2-cell between two HoTFT triangles with common
boundary. -/
noncomputable def HoTFTTriangle.comparisonPath2
    {M₀ M₁ M₂ : Term}
    {α01 : HoTFT1 M₀ M₁} {α02 : HoTFT1 M₀ M₂} {α12 : HoTFT1 M₁ M₂}
    (τ₁ τ₂ : HoTFTTriangle α01 α02 α12) :
    HoTFT2 α02 α02 :=
  fun K => TheoryTriangle.comparisonPath2 K (τ₁ K) (τ₂ K)

/-- HoTFT boundary-aware tetrahedron whose middle face is the comparison
between two HoTFT triangles with common boundary. -/
noncomputable def HoTFTTriangle.comparisonTetrahedron
    {M₀ M₁ M₂ : Term}
    {α01 : HoTFT1 M₀ M₁} {α02 : HoTFT1 M₀ M₂} {α12 : HoTFT1 M₁ M₂}
    (τ₁ τ₂ : HoTFTTriangle α01 α02 α12) :
    HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl α12))
      (HoTFT2.toTriangle (HoTFTTriangle.comparisonPath2 τ₁ τ₂))
      τ₂
      τ₁ :=
  fun K => TheoryTriangle.comparisonTetrahedron K (τ₁ K) (τ₂ K)

/-- Horizontal composition of proof-relevant HoTFT 2-conversions, modelwise. -/
noncomputable def HoTFT2.hcomp {L M N : Term}
    {α α' : HoTFT1 L M} {β β' : HoTFT1 M N}
    (η : HoTFT2 α α') (θ : HoTFT2 β β') :
    HoTFT2 (HoTFT1.comp α β) (HoTFT1.comp α' β') :=
  HoTFT2.trans
    (HoTFT2.whiskerRight η β)
    (HoTFT2.whiskerLeft α' θ)

/-- Associator for proof-relevant HoTFT 1-cell composition. -/
noncomputable def HoTFT2.associator {L M N P : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) (γ : HoTFT1 N P) :
    HoTFT2 (HoTFT1.comp (HoTFT1.comp α β) γ)
      (HoTFT1.comp α (HoTFT1.comp β γ)) :=
  fun K => Theory2.associator K (α K) (β K) (γ K)

/-- Right inverse law for proof-relevant HoTFT 1-cell composition. -/
noncomputable def HoTFT2.rightInverse {M N : Term} (α : HoTFT1 M N) :
    HoTFT2 (HoTFT1.comp α (HoTFT1.inv α)) (HoTFT1.refl M) :=
  fun K => Theory2.rightInverse K (α K)

/-- Left inverse law for proof-relevant HoTFT 1-cell composition. -/
noncomputable def HoTFT2.leftInverse {M N : Term} (α : HoTFT1 M N) :
    HoTFT2 (HoTFT1.comp (HoTFT1.inv α) α) (HoTFT1.refl N) :=
  fun K => Theory2.leftInverse K (α K)

/-- Left unitor for proof-relevant HoTFT 1-cell composition. -/
noncomputable def HoTFT2.leftUnitor {M N : Term} (α : HoTFT1 M N) :
    HoTFT2 (HoTFT1.comp (HoTFT1.refl M) α) α :=
  fun K => Theory2.leftUnitor K (α K)

/-- Right unitor for proof-relevant HoTFT 1-cell composition. -/
noncomputable def HoTFT2.rightUnitor {M N : Term} (α : HoTFT1 M N) :
    HoTFT2 (HoTFT1.comp α (HoTFT1.refl N)) α :=
  fun K => Theory2.rightUnitor K (α K)

/-- Equality of proof-relevant HoTFT 1-conversions induces a HoTFT 2-conversion. -/
noncomputable def HoTFT2.ofEq {M N : Term} {α β : HoTFT1 M N} (h : α = β) : HoTFT2 α β := by
  cases h
  exact HoTFT2.refl α

/-- HoTFT 1-cell corresponding to the endpoint equality in Proposition 2.1. -/
noncomputable def beta_nested_eq_in_HoTFT1 (M N P : Term) :
    HoTFT1 (M[Term.app (Term.lam N) P]) (M[N[P]]) :=
  fun K => beta_nested_eq_in_Theory1 K M N P

/-- Proof-relevant refinement of Proposition 2.1 in HoTFT: the two β-reduction
orders for a nested redex are related by a HoTFT 2-cell. -/
noncomputable def beta_nested_compat_in_HoTFT2 (M N P : Term) :
    HoTFT2
      (HoTFT1.comp
        (betaEtaStep_in_HoTFT1 _ _
          (BetaEtaStep.beta (BetaStep.beta M (Term.app (Term.lam N) P))))
        (beta_nested_eq_in_HoTFT1 M N P))
      (HoTFT1.comp
        (betaEtaStep_in_HoTFT1 _ _
          (BetaEtaStep.beta (BetaStep.appR (BetaStep.beta N P))))
        (betaEtaStep_in_HoTFT1 _ _
          (BetaEtaStep.beta (BetaStep.beta M (N[P]))))) :=
  fun K => beta_nested_compat_in_Theory2 K M N P

/-- Proof-relevant HoTFT 3-conversions between parallel proof-relevant HoTFT
2-conversions. -/
def HoTFT3 {M N : Term} {α β : HoTFT1 M N} (η θ : HoTFT2 α β) : Sort _ :=
  ∀ (K : ExtensionalKanComplex), Theory3 K (α := α K) (β := β K) (η K) (θ K)

/-- Reflexivity of proof-relevant HoTFT 3-conversions. -/
noncomputable def HoTFT3.refl {M N : Term} {α β : HoTFT1 M N}
    (η : HoTFT2 α β) : HoTFT3 η η :=
  fun K => Theory3.refl K (η K)

/-- Symmetry of proof-relevant HoTFT 3-conversions. -/
noncomputable def HoTFT3.symm {M N : Term} {α β : HoTFT1 M N} {η θ : HoTFT2 α β} :
    HoTFT3 η θ → HoTFT3 θ η
  | Γ => fun K => Theory3.symm K (Γ K)

/-- Vertical composition of proof-relevant HoTFT 3-conversions. -/
noncomputable def HoTFT3.trans {M N : Term} {α β : HoTFT1 M N} {η θ ι : HoTFT2 α β} :
    HoTFT3 η θ → HoTFT3 θ ι → HoTFT3 η ι
  | Γ, Δ => fun K => Theory3.trans K (Γ K) (Δ K)

/-- Equality of proof-relevant HoTFT 2-conversions induces a HoTFT
3-conversion. -/
noncomputable def HoTFT3.ofEq {M N : Term} {α β : HoTFT1 M N}
    {η θ : HoTFT2 α β} (h : η = θ) : HoTFT3 η θ := by
  cases h
  exact HoTFT3.refl η

/-- Two boundary-aware HoTFT tetrahedra with the same outer boundary and a
front face coming from a HoTFT 2-cell induce a proof-relevant HoTFT 3-cell
between their middle faces. -/
noncomputable def HoTFTTetrahedron.path3
    {L M N : Term}
    {ρ : HoTFT1 L M} {σ τ : HoTFT1 M N} {μ ν : HoTFT1 L N}
    {γ : HoTFT2 σ τ} {α β : HoTFT2 μ ν}
    {τ2 : HoTFTTriangle ρ ν τ} {τ3 : HoTFTTriangle ρ μ σ}
    (Ω₁ : HoTFTTetrahedron (HoTFT2.toTriangle γ) (HoTFT2.toTriangle α) τ2 τ3)
    (Ω₂ : HoTFTTetrahedron (HoTFT2.toTriangle γ) (HoTFT2.toTriangle β) τ2 τ3) :
    HoTFT3 α β :=
  fun K => TheoryTetrahedron.path3 K (Ω₁ K) (Ω₂ K)

/-- A proof-relevant HoTFT 3-cell between the front faces of two
boundary-aware HoTFT tetrahedra with identical remaining boundary induces a
proof-relevant HoTFT 3-cell between their middle faces. -/
noncomputable def HoTFTTetrahedron.frontPath3
    {L M N : Term}
    {ρ : HoTFT1 L M} {σ τ : HoTFT1 M N} {μ ν : HoTFT1 L N}
    {γ₁ γ₂ : HoTFT2 σ τ} {α β : HoTFT2 μ ν}
    {τ2 : HoTFTTriangle ρ ν τ} {τ3 : HoTFTTriangle ρ μ σ}
    (Κ : HoTFT3 γ₁ γ₂)
    (Ω₁ : HoTFTTetrahedron (HoTFT2.toTriangle γ₁) (HoTFT2.toTriangle α) τ2 τ3)
    (Ω₂ : HoTFTTetrahedron (HoTFT2.toTriangle γ₂) (HoTFT2.toTriangle β) τ2 τ3) :
    HoTFT3 α β :=
  fun K => TheoryTetrahedron.frontPath3 K (Κ K) (Ω₁ K) (Ω₂ K)

/-- Dually, two boundary-aware HoTFT tetrahedra with the same middle face and
identical outer boundary induce a proof-relevant HoTFT 3-cell between their
front faces. -/
noncomputable def HoTFTTetrahedron.face0Path3
    {L M N : Term}
    {ρ : HoTFT1 L M} {σ τ : HoTFT1 M N} {μ ν : HoTFT1 L N}
    {γ₁ γ₂ : HoTFT2 σ τ} {α : HoTFT2 μ ν}
    {τ2 : HoTFTTriangle ρ ν τ} {τ3 : HoTFTTriangle ρ μ σ}
    (Ω₁ : HoTFTTetrahedron (HoTFT2.toTriangle γ₁) (HoTFT2.toTriangle α) τ2 τ3)
    (Ω₂ : HoTFTTetrahedron (HoTFT2.toTriangle γ₂) (HoTFT2.toTriangle α) τ2 τ3) :
    HoTFT3 γ₁ γ₂ :=
  fun K => TheoryTetrahedron.face0Path3 K (Ω₁ K) (Ω₂ K)

/-- A proof-relevant HoTFT 3-cell between the last faces of two
boundary-aware HoTFT tetrahedra with identical front and middle faces induces a
proof-relevant HoTFT 3-cell between their second outer faces. -/
noncomputable def HoTFTTetrahedron.face2Path3
    {M N : Term}
    {α β γ : HoTFT1 M N}
    {η₁ η₂ : HoTFT2 α β} {θ : HoTFT2 β γ}
    {μ₁ μ₂ : HoTFT2 α γ}
    (Κ : HoTFT3 η₁ η₂)
    (Ω₁ : HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl (HoTFT1.refl N)))
      (HoTFT2.toTriangle θ)
      (HoTFT2.toTriangle μ₁)
      (HoTFT2.toTriangle η₁))
    (Ω₂ : HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl (HoTFT1.refl N)))
      (HoTFT2.toTriangle θ)
      (HoTFT2.toTriangle μ₂)
      (HoTFT2.toTriangle η₂)) :
    HoTFT3 μ₁ μ₂ :=
  fun K => TheoryTetrahedron.face2Path3 K (Κ K) (Ω₁ K) (Ω₂ K)

/-- Conversely, a proof-relevant HoTFT 3-cell between the second outer faces of
two boundary-aware HoTFT tetrahedra with identical front and middle faces
induces a proof-relevant HoTFT 3-cell between their last faces. -/
noncomputable def HoTFTTetrahedron.face3Path3
    {M N : Term}
    {α β γ : HoTFT1 M N}
    {η₁ η₂ : HoTFT2 α β} {θ : HoTFT2 β γ}
    {μ₁ μ₂ : HoTFT2 α γ}
    (Κ : HoTFT3 μ₁ μ₂)
    (Ω₁ : HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl (HoTFT1.refl N)))
      (HoTFT2.toTriangle θ)
      (HoTFT2.toTriangle μ₁)
      (HoTFT2.toTriangle η₁))
    (Ω₂ : HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl (HoTFT1.refl N)))
      (HoTFT2.toTriangle θ)
      (HoTFT2.toTriangle μ₂)
      (HoTFT2.toTriangle η₂)) :
    HoTFT3 η₁ η₂ :=
  fun K => TheoryTetrahedron.face3Path3 K (Κ K) (Ω₁ K) (Ω₂ K)

/-- A boundary-aware HoTFT 4-simplex comparison between tetrahedra with the
same front face and same second outer face, but potentially different last
outer faces. -/
noncomputable def HoTFTTetrahedron.comparison
    {L M N : Term}
    {ρ : HoTFT1 L M} {σ τ : HoTFT1 M N} {μ ν : HoTFT1 L N}
    {γ : HoTFT2 σ τ} {α β : HoTFT2 μ ν} {δ : HoTFT2 μ μ}
    {τ2 : HoTFTTriangle ρ ν τ}
    {τ31 τ32 : HoTFTTriangle ρ μ σ}
    (Ω₁ : HoTFTTetrahedron (HoTFT2.toTriangle γ) (HoTFT2.toTriangle α) τ2 τ31)
    (Ω₂ : HoTFTTetrahedron (HoTFT2.toTriangle γ) (HoTFT2.toTriangle β) τ2 τ32)
    (Κ : HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl σ))
      (HoTFT2.toTriangle δ)
      τ32 τ31) :
    HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl (HoTFT1.refl N)))
      (HoTFT2.toTriangle β)
      (HoTFT2.toTriangle α)
      (HoTFT2.toTriangle δ) :=
  fun K => TheoryTetrahedron.comparison K (Ω₁ K) (Ω₂ K) (Κ K)

/-- Interchange at the HoTFT 3-cell layer is immediate from the definition of
modelwise horizontal composition. -/
noncomputable def HoTFT3.interchange {L M N : Term}
    {α α' : HoTFT1 L M} {β β' : HoTFT1 M N}
    (η : HoTFT2 α α') (θ : HoTFT2 β β') :
    HoTFT3 (HoTFT2.hcomp η θ)
      (HoTFT2.trans
        (HoTFT2.whiskerRight η β)
        (HoTFT2.whiskerLeft α' θ)) :=
  HoTFT3.ofEq rfl

/-- Alternative interchange at the HoTFT 3-cell layer. -/
noncomputable def HoTFT3.interchange' {L M N : Term}
    {α α' : HoTFT1 L M} {β β' : HoTFT1 M N}
    (η : HoTFT2 α α') (θ : HoTFT2 β β') :
    HoTFT3 (HoTFT2.hcomp η θ)
      (HoTFT2.trans
        (HoTFT2.whiskerLeft α θ)
        (HoTFT2.whiskerRight η β')) :=
  fun K => Theory3.interchange' K (η K) (θ K)

/-- The boundary-aware tetrahedron whose middle face is the HoTFT semantic
associator 2-cell. -/
noncomputable def HoTFT3.associatorTetrahedron {L M N P : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) (γ : HoTFT1 N P) :=
  fun K => Theory3.associatorTetrahedron K (α K) (β K) (γ K)

/-- Triangle coherence at the HoTFT semantic 3-cell layer. -/
noncomputable def HoTFT3.triangle {L M N : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) :
    HoTFT3
      (HoTFT2.trans
        (HoTFT2.associator α (HoTFT1.refl M) β)
        (HoTFT2.whiskerLeft α (HoTFT2.leftUnitor β)))
      (HoTFT2.whiskerRight (HoTFT2.rightUnitor α) β) :=
  fun K => Theory3.triangle K (α K) (β K)

/-- HoTFT counterpart of `Theory3.rightUnitorComp`. -/
noncomputable def HoTFT3.rightUnitorComp {L M N : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) :
    HoTFT3
      (HoTFT2.trans
        (HoTFT2.associator α β (HoTFT1.refl N))
        (HoTFT2.whiskerLeft α (HoTFT2.rightUnitor β)))
      (HoTFT2.rightUnitor (HoTFT1.comp α β)) :=
  fun K => Theory3.rightUnitorComp K (α K) (β K)

/-- HoTFT counterpart of `Theory3.leftUnitorComp`. -/
noncomputable def HoTFT3.leftUnitorComp {L M N : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) :
    HoTFT3
      (HoTFT2.trans
        (HoTFT2.associator (HoTFT1.refl L) α β)
        (HoTFT2.leftUnitor (HoTFT1.comp α β)))
      (HoTFT2.whiskerRight (HoTFT2.leftUnitor α) β) :=
  fun K => Theory3.leftUnitorComp K (α K) (β K)

/-- HoTFT counterpart of `Theory3.leftUnitorNaturality`. -/
noncomputable def HoTFT3.leftUnitorNaturality {L M : Term}
    {α β : HoTFT1 L M} (η : HoTFT2 α β) :
    HoTFT3
      (HoTFT2.trans
        (HoTFT2.whiskerLeft (HoTFT1.refl L) η)
        (HoTFT2.leftUnitor β))
      (HoTFT2.trans (HoTFT2.leftUnitor α) η) :=
  fun K => Theory3.leftUnitorNaturality K (η K)

/-- HoTFT counterpart of `Theory3.reflUnitors`. -/
noncomputable def HoTFT3.reflUnitors {M : Term} :
    HoTFT3
      (HoTFT2.leftUnitor (HoTFT1.refl M))
      (HoTFT2.rightUnitor (HoTFT1.refl M)) :=
  fun K => Theory3.reflUnitors K (M := M)

/-- The boundary-aware tetrahedron whose middle face is left whiskering at the
HoTFT semantic layer. -/
noncomputable def HoTFT3.whiskerLeftTetrahedron {L M N : Term}
    (α : HoTFT1 L M) {β γ : HoTFT1 M N} (η : HoTFT2 β γ) :=
  fun K => Theory3.whiskerLeftTetrahedron K (α K) (η K)

/-- Left whiskering is congruent on HoTFT 3-cells. -/
noncomputable def HoTFT3.whiskerLeftCongr {L M N : Term}
    (α : HoTFT1 L M) {β γ : HoTFT1 M N}
    {η θ : HoTFT2 β γ} (Κ : HoTFT3 η θ) :
    HoTFT3 (HoTFT2.whiskerLeft α η) (HoTFT2.whiskerLeft α θ) :=
  fun K => Theory3.whiskerLeftCongr K (α K) (Κ K)

/-- Left whiskering preserves reflexive HoTFT 2-cells up to proof-relevant
HoTFT 3-cells. -/
noncomputable def HoTFT3.whiskerLeftRefl {L M N : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) :
    HoTFT3 (HoTFT2.whiskerLeft α (HoTFT2.refl β))
      (HoTFT2.refl (HoTFT1.comp α β)) :=
  fun K => Theory3.whiskerLeftRefl K (α K) (β K)

/-- Left whiskering of an equality-generated HoTFT 2-cell agrees with the
equality-generated whisker on HoTFT 1-cells. -/
noncomputable def HoTFT3.whiskerLeftOfEq {L M N : Term}
    (α : HoTFT1 L M) {β γ : HoTFT1 M N} (h : β = γ) :
    HoTFT3 (HoTFT2.whiskerLeft α (HoTFT2.ofEq h))
      (HoTFT2.ofEq (congrArg (fun δ => HoTFT1.comp α δ) h)) :=
  by
    cases h
    simpa using! HoTFT3.whiskerLeftRefl α β

/-- HoTFT counterpart of `Theory3.whiskerLeftCongrOfEq`. -/
noncomputable def HoTFT3.whiskerLeftCongrOfEq {L M N : Term}
    (α : HoTFT1 L M) {β γ : HoTFT1 M N}
    {η : HoTFT2 β γ} (h : β = γ) :
    HoTFT3 η (HoTFT2.ofEq h) →
      HoTFT3 (HoTFT2.whiskerLeft α η)
        (HoTFT2.ofEq (congrArg (fun δ => HoTFT1.comp α δ) h))
  | Κ => HoTFT3.trans (HoTFT3.whiskerLeftCongr α Κ) (HoTFT3.whiskerLeftOfEq α h)

/-- Left whiskering commutes with vertical composition up to proof-relevant HoTFT
3-cells. -/
noncomputable def HoTFT3.whiskerLeftTrans {L M N : Term}
    (α : HoTFT1 L M) {β γ δ : HoTFT1 M N}
    (η : HoTFT2 β γ) (θ : HoTFT2 γ δ) :
    HoTFT3
      (HoTFT2.whiskerLeft α (HoTFT2.trans η θ))
      (HoTFT2.trans (HoTFT2.whiskerLeft α η) (HoTFT2.whiskerLeft α θ)) :=
  fun K => Theory3.whiskerLeftTrans K (α K) (η K) (θ K)

/-- HoTFT counterpart of `Theory3.whiskerLeftCompFromTriangleComparison`. -/
noncomputable def HoTFT3.whiskerLeftComp
    {L M N P : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) {γ δ : HoTFT1 N P}
    (η : HoTFT2 γ δ) :
    HoTFT3
      (HoTFT2.whiskerLeft (HoTFT1.comp α β) η)
      (HoTFT2.trans
        (HoTFT2.associator α β γ)
        (HoTFT2.trans
          (HoTFT2.whiskerLeft α (HoTFT2.whiskerLeft β η))
          (HoTFT2.symm (HoTFT2.associator α β δ)))) :=
  fun K => Theory3.whiskerLeftComp K (α K) (β K) (η K)

/-- HoTFT counterpart of `Theory3.whiskerLeftCompFromTriangleComparison`. -/
noncomputable def HoTFT3.whiskerLeftCompFromTriangleComparison
    {L M N P : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) {γ δ : HoTFT1 N P}
    (η : HoTFT2 γ δ)
    (hTri :
      HoTFT3
        (fun K ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α K ρ) (β K ρ) (γ K ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (K.toReflexiveKanComplex.toKanComplex.compPath
                (α K ρ) (β K ρ))
              (η K ρ)).toTriangle)
        (fun K ρ =>
          K.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α K ρ)
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (β K ρ) (η K ρ)))
            (K.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α K ρ) (β K ρ) (δ K ρ))))) :
    HoTFT3
      (HoTFT2.whiskerLeft (HoTFT1.comp α β) η)
      (HoTFT2.trans
        (HoTFT2.associator α β γ)
        (HoTFT2.trans
          (HoTFT2.whiskerLeft α (HoTFT2.whiskerLeft β η))
          (HoTFT2.symm (HoTFT2.associator α β δ)))) :=
  fun K => Theory3.whiskerLeftCompFromTriangleComparison K
    (α K) (β K) (η K) (hTri K)

/-- HoTFT counterpart of `Theory3.whiskerLeftWhiskerRightFromTriangleComparison`. -/
noncomputable def HoTFT3.whiskerLeftWhiskerRightFromTriangleComparison
    {L M N P : Term}
    (α : HoTFT1 L M) {β γ : HoTFT1 M N}
    (η : HoTFT2 β γ) (δ : HoTFT1 N P)
    (hTri :
      HoTFT3
        (fun K ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α K ρ) (β K ρ) (δ K ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α K ρ) (η K ρ))
              (δ K ρ)).toTriangle)
        (fun K ρ =>
          K.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α K ρ)
              (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η K ρ) (δ K ρ)))
            (K.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α K ρ) (γ K ρ) (δ K ρ))))) :
    HoTFT3
      (HoTFT2.whiskerRight (HoTFT2.whiskerLeft α η) δ)
      (HoTFT2.trans
        (HoTFT2.associator α β δ)
        (HoTFT2.trans
          (HoTFT2.whiskerLeft α (HoTFT2.whiskerRight η δ))
          (HoTFT2.symm (HoTFT2.associator α γ δ)))) :=
  fun K => Theory3.whiskerLeftWhiskerRightFromTriangleComparison K
    (α K) (η K) (δ K) (hTri K)

/-- Left whiskering commutes with symmetry up to proof-relevant HoTFT
3-cells. -/
noncomputable def HoTFT3.whiskerLeftSymm {L M N : Term}
    (α : HoTFT1 L M) {β γ : HoTFT1 M N}
    (η : HoTFT2 β γ) :
    HoTFT3
      (HoTFT2.whiskerLeft α (HoTFT2.symm η))
      (HoTFT2.symm (HoTFT2.whiskerLeft α η)) :=
  fun K => Theory3.whiskerLeftSymm K (α K) (η K)

/-- The inverse direction of left-whisker symmetry at the HoTFT semantic
layer. -/
noncomputable def HoTFT3.invWhiskerLeft {L M N : Term}
    (α : HoTFT1 L M) {β γ : HoTFT1 M N}
    (η : HoTFT2 β γ) :
    HoTFT3
      (HoTFT2.symm (HoTFT2.whiskerLeft α η))
      (HoTFT2.whiskerLeft α (HoTFT2.symm η)) :=
  HoTFT3.symm (HoTFT3.whiskerLeftSymm α η)

/-- Right whiskering commutes with vertical composition up to proof-relevant HoTFT
3-cells. -/
noncomputable def HoTFT3.whiskerRightTrans {L M N : Term}
    {α β δ : HoTFT1 L M} (η : HoTFT2 α β) (θ : HoTFT2 β δ)
    (γ : HoTFT1 M N) :
    HoTFT3
      (HoTFT2.whiskerRight (HoTFT2.trans η θ) γ)
      (HoTFT2.trans
        (HoTFT2.whiskerRight η γ)
        (HoTFT2.whiskerRight θ γ)) :=
  fun K => Theory3.whiskerRightTrans K (η K) (θ K) (γ K)

/-- Right whiskering commutes with symmetry up to proof-relevant HoTFT
3-cells. -/
noncomputable def HoTFT3.whiskerRightSymm {L M N : Term}
    {α β : HoTFT1 L M} (η : HoTFT2 α β) (γ : HoTFT1 M N) :
    HoTFT3
      (HoTFT2.whiskerRight (HoTFT2.symm η) γ)
      (HoTFT2.symm (HoTFT2.whiskerRight η γ)) :=
  fun K => Theory3.whiskerRightSymm K (η K) (γ K)

/-- The inverse direction of right-whisker symmetry at the HoTFT semantic
layer. -/
noncomputable def HoTFT3.invWhiskerRight {L M N : Term}
    {α β : HoTFT1 L M} (η : HoTFT2 α β) (γ : HoTFT1 M N) :
    HoTFT3
      (HoTFT2.symm (HoTFT2.whiskerRight η γ))
      (HoTFT2.whiskerRight (HoTFT2.symm η) γ) :=
  HoTFT3.symm (HoTFT3.whiskerRightSymm η γ)

/-- Right whiskering preserves reflexive HoTFT 2-cells up to HoTFT 3-cells. -/
noncomputable def HoTFT3.whiskerRightRefl {L M N : Term}
    (α : HoTFT1 L M) (β : HoTFT1 M N) :
    HoTFT3 (HoTFT2.whiskerRight (HoTFT2.refl α) β)
      (HoTFT2.refl (HoTFT1.comp α β)) :=
  fun K => Theory3.whiskerRightRefl K (α K) (β K)

/-- Right whiskering of an equality-generated HoTFT 2-cell agrees with the
equality-generated whiskered HoTFT 2-cell. -/
noncomputable def HoTFT3.whiskerRightOfEq {L M N : Term}
    {α β : HoTFT1 L M} (h : α = β) (γ : HoTFT1 M N) :
    HoTFT3 (HoTFT2.whiskerRight (HoTFT2.ofEq h) γ)
      (HoTFT2.ofEq (congrArg (fun δ => HoTFT1.comp δ γ) h)) := by
  cases h
  exact HoTFT3.whiskerRightRefl α γ

/-- HoTFT counterpart of `Theory3.whiskerRightCongr`. -/
noncomputable def HoTFT3.whiskerRightCongr {L M N : Term}
    {α β : HoTFT1 L M} {η θ : HoTFT2 α β}
    (Κ : HoTFT3 η θ) (γ : HoTFT1 M N) :
    HoTFT3 (HoTFT2.whiskerRight η γ) (HoTFT2.whiskerRight θ γ) :=
  fun K => Theory3.whiskerRightCongr K (Κ K) (γ K)

/-- The boundary-aware tetrahedron whose middle face is right whiskering at the
HoTFT semantic layer. -/
noncomputable def HoTFT3.whiskerRightTetrahedron {L M N : Term}
    {α β : HoTFT1 L M} (η : HoTFT2 α β) (γ : HoTFT1 M N) :=
  fun K => Theory3.whiskerRightTetrahedron K (η K) (γ K)

/-- HoTFT counterpart of `Theory3.whiskerRightComparisonTetrahedron`. -/
noncomputable def HoTFT3.whiskerRightComparisonTetrahedron
    {L M N : Term} {α β : HoTFT1 L M}
    (η θ : HoTFT2 α β) (γ : HoTFT1 M N) :
    HoTFTTetrahedron
      (HoTFT2.toTriangle (HoTFT2.refl (HoTFT1.refl N)))
      (HoTFT2.toTriangle (HoTFT2.whiskerRight θ γ))
      (HoTFT2.toTriangle (HoTFT2.whiskerRight η γ))
      (HoTFT2.toTriangle
        (HoTFTTriangle.comparisonPath2
          (HoTFT1.whiskerRightTriangle η γ)
          (HoTFT1.whiskerRightTriangle θ γ))) :=
  fun K => Theory3.whiskerRightComparisonTetrahedron K (η K) (θ K) (γ K)

/-- HoTFT counterpart of `Theory3.whiskerRightCongrOfTriangleComparisonPath3`.

If the triangle comparison between the right-whiskered filler triangles of two
parallel HoTFT 2-cells contracts to reflexivity, then right whiskering those
2-cells by the same 1-cell yields a HoTFT 3-cell between the whiskered results.
-/
noncomputable def HoTFT3.whiskerRightCongrOfTriangleComparisonPath3
    {L M N : Term} {α β : HoTFT1 L M} {η θ : HoTFT2 α β}
    (γ : HoTFT1 M N)
    (triangleComparison :
      HoTFT3
        (fun K ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            ((HoTFT1.whiskerRightTriangle η γ) K ρ)
            ((HoTFT1.whiskerRightTriangle θ γ) K ρ))
        (HoTFT2.refl (HoTFT1.comp α γ))) :
    HoTFT3 (HoTFT2.whiskerRight η γ) (HoTFT2.whiskerRight θ γ) :=
  fun K => Theory3.whiskerRightCongrOfTriangleComparisonPath3 K
    (γ K) (triangleComparison K)

/-- HoTFT counterpart of `Theory3.triangleComparisonPath3OfWhiskerRightPath3`.

A HoTFT 3-cell between right-whiskered HoTFT 2-cells contracts the comparison
between their right-whiskered filler triangles. -/
noncomputable def HoTFT3.triangleComparisonPath3OfWhiskerRightPath3
    {L M N : Term} {α β : HoTFT1 L M} {η θ : HoTFT2 α β}
    (γ : HoTFT1 M N)
    (κ : HoTFT3 (HoTFT2.whiskerRight η γ) (HoTFT2.whiskerRight θ γ)) :
    HoTFT3
      (fun K ρ =>
        K.toReflexiveKanComplex.toKanComplex.trianglePath2
          ((HoTFT1.whiskerRightTriangle η γ) K ρ)
          ((HoTFT1.whiskerRightTriangle θ γ) K ρ))
      (HoTFT2.refl (HoTFT1.comp α γ)) :=
  fun K => Theory3.triangleComparisonPath3OfWhiskerRightPath3 K
    (γ K) (κ K)

/-- The boundary-aware tetrahedron whose middle face is the HoTFT semantic
left unitor 2-cell. -/
noncomputable def HoTFT3.leftUnitorTetrahedron {M N : Term}
    (α : HoTFT1 M N) :=
  fun K => Theory3.leftUnitorTetrahedron K (α K)

/-- The boundary-aware tetrahedron whose middle face is the HoTFT semantic
right unitor 2-cell. -/
noncomputable def HoTFT3.rightUnitorTetrahedron {M N : Term}
    (α : HoTFT1 M N) :=
  fun K => Theory3.rightUnitorTetrahedron K (α K)

/-- The boundary-aware tetrahedron filled by the HoTFT semantic vertical
composition operation. Its second outer face is the composite HoTFT 2-cell,
while the original right and left factors remain explicit on the boundary. -/
noncomputable def HoTFT3.transFillerTetrahedron {M N : Term}
    {α β γ : HoTFT1 M N} (η : HoTFT2 α β) (θ : HoTFT2 β γ) :=
  fun K => Theory3.transFillerTetrahedron K (η K) (θ K)

/-- Vertical composition of HoTFT 2-cells is congruent in its left argument up
to HoTFT 3-cells. -/
noncomputable def HoTFT3.transCongrLeft {M N : Term}
    {α β γ : HoTFT1 M N} {η₁ η₂ : HoTFT2 α β}
    (Κ : HoTFT3 η₁ η₂) (θ : HoTFT2 β γ) :
    HoTFT3 (HoTFT2.trans η₁ θ) (HoTFT2.trans η₂ θ) :=
  fun K => Theory3.transCongrLeft K (Κ K) (θ K)

/-- Vertical composition of HoTFT 2-cells is congruent in its right argument up
to HoTFT 3-cells. -/
noncomputable def HoTFT3.transCongrRight {M N : Term}
    {α β γ : HoTFT1 M N} (η : HoTFT2 α β)
    {θ₁ θ₂ : HoTFT2 β γ} (Κ : HoTFT3 θ₁ θ₂) :
    HoTFT3 (HoTFT2.trans η θ₁) (HoTFT2.trans η θ₂) :=
  fun K => Theory3.transCongrRight K (η K) (Κ K)

/-- Vertical composition with a reflexive left factor normalizes to the right
factor at the HoTFT semantic layer. -/
noncomputable def HoTFT3.transReflLeft {M N : Term}
    {α β : HoTFT1 M N} (η : HoTFT2 α β) :
    HoTFT3 (HoTFT2.trans (HoTFT2.refl α) η) η :=
  fun K => Theory3.transReflLeft K (η K)

/-- Vertical composition with a reflexive right factor normalizes to the left
factor at the HoTFT semantic layer. -/
noncomputable def HoTFT3.transReflRight {M N : Term}
    {α β : HoTFT1 M N} (η : HoTFT2 α β) :
    HoTFT3 (HoTFT2.trans η (HoTFT2.refl β)) η :=
  fun K => Theory3.transReflRight K (η K)

/-- Right composition with a 2-cell followed by its inverse yields the reflexive
2-cell at the HoTFT semantic layer. -/
noncomputable def HoTFT3.transRightCancel {M N : Term}
    {α β : HoTFT1 M N} (η : HoTFT2 α β) :
    HoTFT3 (HoTFT2.trans η (HoTFT2.symm η)) (HoTFT2.refl α) :=
  fun K => Theory3.transRightCancel K (η K)

/-- Left composition with the inverse of a 2-cell yields the reflexive target
2-cell at the HoTFT semantic layer. -/
noncomputable def HoTFT3.transLeftCancel {M N : Term}
    {α β : HoTFT1 M N} (η : HoTFT2 α β) :
    HoTFT3 (HoTFT2.trans (HoTFT2.symm η) η) (HoTFT2.refl β) :=
  fun K => Theory3.transLeftCancel K (η K)

/-- A HoTFT 3-cell between parallel HoTFT 2-cells contracts the triangle
comparison between their associated triangles. -/
noncomputable def HoTFT3.triangleComparisonPath3OfPath3 {M N : Term}
    {α β : HoTFT1 M N} {η θ : HoTFT2 α β}
    (Κ : HoTFT3 η θ) :
    HoTFT3
      (fun K ρ =>
        K.toReflexiveKanComplex.toKanComplex.trianglePath2
          ((η K ρ).toTriangle) ((θ K ρ).toTriangle))
      (HoTFT2.refl β) :=
  fun K => Theory3.triangleComparisonPath3OfPath3 K (Κ K)

/-- HoTFT counterpart of `Theory3.whiskerRightLeftCancel`. -/
noncomputable def HoTFT3.whiskerRightLeftCancel {L M N : Term}
    {α β : HoTFT1 L M} (η : HoTFT2 α β) (γ : HoTFT1 M N) :
    HoTFT3
      (HoTFT2.trans
        (HoTFT2.whiskerRight (HoTFT2.symm η) γ)
        (HoTFT2.whiskerRight η γ))
      (HoTFT2.refl (HoTFT1.comp β γ)) :=
  fun K => Theory3.whiskerRightLeftCancel K (η K) (γ K)

/-- Vertical composition of HoTFT 2-cells is associative up to a HoTFT 3-cell. -/
noncomputable def HoTFT3.transAssoc {M N : Term}
    {α β γ δ : HoTFT1 M N}
    (η : HoTFT2 α β) (θ : HoTFT2 β γ) (ι : HoTFT2 γ δ) :
    HoTFT3
      (HoTFT2.trans (HoTFT2.trans η θ) ι)
      (HoTFT2.trans η (HoTFT2.trans θ ι)) :=
  fun K => Theory3.transAssoc K (η K) (θ K) (ι K)

/-- The symmetry of a HoTFT vertical composite agrees with the composite of the
symmetries of its factors in reverse order, up to a HoTFT 3-cell. -/
noncomputable def HoTFT3.symmTrans {M N : Term}
    {α β γ : HoTFT1 M N} (η : HoTFT2 α β) (θ : HoTFT2 β γ) :
    HoTFT3 (HoTFT2.symm (HoTFT2.trans η θ))
      (HoTFT2.trans (HoTFT2.symm θ) (HoTFT2.symm η)) :=
  fun K => Theory3.symmTrans K (η K) (θ K)

/-- Right-cancel a common HoTFT right factor from a HoTFT 3-cell between two
composites. -/
noncomputable def HoTFT3.transRightCancelCongr {M N : Term}
    {α β γ : HoTFT1 M N} {η₁ η₂ : HoTFT2 α β} (θ : HoTFT2 β γ) :
    HoTFT3 (HoTFT2.trans η₁ θ) (HoTFT2.trans η₂ θ) → HoTFT3 η₁ η₂
  | Κ => fun K => Theory3.transRightCancelCongr K (θ K) (Κ K)

/-- Symmetry is congruent on HoTFT 3-cells. -/
noncomputable def HoTFT3.symmCongr {M N : Term}
    {α β : HoTFT1 M N} {η θ : HoTFT2 α β} :
    HoTFT3 η θ → HoTFT3 (HoTFT2.symm η) (HoTFT2.symm θ)
  | Κ => fun K => Theory3.symmCongr K (Κ K)

/-- Double symmetry on a HoTFT 2-cell contracts back to the original 2-cell up
to a HoTFT 3-cell. -/
noncomputable def HoTFT3.symmSymm {M N : Term}
    {α β : HoTFT1 M N} (η : HoTFT2 α β) :
    HoTFT3 (HoTFT2.symm (HoTFT2.symm η)) η :=
  fun K => Theory3.symmSymm K (η K)

/-- Proof-relevant HoTFT 4-conversions between parallel proof-relevant HoTFT
3-conversions. -/
def HoTFT4 {M N : Term} {α β : HoTFT1 M N} {η θ : HoTFT2 α β}
    (Γ Δ : HoTFT3 η θ) : Sort _ :=
  ∀ (K : ExtensionalKanComplex),
    Theory4 K (α := α K) (β := β K) (η := η K) (θ := θ K) (Γ K) (Δ K)

/-- Reflexivity of proof-relevant HoTFT 4-conversions. -/
noncomputable def HoTFT4.refl {M N : Term} {α β : HoTFT1 M N} {η θ : HoTFT2 α β}
    (Γ : HoTFT3 η θ) : HoTFT4 Γ Γ :=
  fun K => Theory4.refl K (Γ K)

/-- Equality of proof-relevant HoTFT 3-conversions induces a HoTFT
4-conversion. -/
noncomputable def HoTFT4.ofEq {M N : Term} {α β : HoTFT1 M N} {η θ : HoTFT2 α β}
    {Γ Δ : HoTFT3 η θ} (h : Γ = Δ) : HoTFT4 Γ Δ := by
  cases h
  exact HoTFT4.refl Γ

/-- Every explicit βη path induces HoTFT equality between its endpoints. -/
theorem reductionSeq_in_HoTFT {M N : Term} (p : ReductionSeq M N) :
    HoTFT_eq M N := by
  intro K ρ
  exact reductionSeq_sound K p ρ

/-- Every explicit βη path induces a proof-relevant HoTFT 1-conversion by
recursively composing semantic step edges via horn fillers. -/
noncomputable def reductionSeq_in_HoTFT1 {M N : Term} (p : ReductionSeq M N) :
    HoTFT1 M N :=
  fun K => reductionSeq_in_Theory1 K p

/-- The semantic inverse of the structural 1-cell induced by an explicit βη
path in a fixed model. -/
noncomputable def reductionSeq_inv_in_Theory1
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory1 K N M :=
  Theory1.inv K (reductionSeq_in_Theory1 K p)

/-- The semantic inverse of the structural HoTFT 1-cell induced by an explicit
βη path. -/
noncomputable def reductionSeq_inv_in_HoTFT1
    {M N : Term} (p : ReductionSeq M N) :
    HoTFT1 N M :=
  HoTFT1.inv (reductionSeq_in_HoTFT1 p)

/-- Structural left whiskering of a semantic 2-cell along an explicit βη path
in a fixed model. This is the semantic operation matching the syntactic
`Homotopy2.whiskerLeft` constructor. -/
noncomputable def reductionSeq_whiskerLeft_in_Theory2
    (K : ExtensionalKanComplex) :
    {L M N : Term} → (r : ReductionSeq L M) → {p q : ReductionSeq M N} →
      Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q) →
        Theory2 K (reductionSeq_in_Theory1 K (ReductionSeq.concat r p))
          (reductionSeq_in_Theory1 K (ReductionSeq.concat r q))
  | _, _, _, .refl _, _, _, η => η
  | _, _, _, .step s rest, _, _, η =>
      Theory2.whiskerLeft K (betaEtaStep_in_Theory1 K _ _ s)
        (reductionSeq_whiskerLeft_in_Theory2 K rest η)
  | _, _, _, .stepInv s rest, _, _, η =>
      Theory2.whiskerLeft K (betaEtaStepInv_in_Theory1 K _ _ s)
        (reductionSeq_whiskerLeft_in_Theory2 K rest η)

/-- Structural left whiskering along an explicit βη path is congruent on
semantic 3-cells. -/
noncomputable def reductionSeq_whiskerLeftCongr_in_Theory3
    (K : ExtensionalKanComplex) :
    {L M N : Term} → (r : ReductionSeq L M) → {p q : ReductionSeq M N} →
      {η θ : Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q)} →
      Theory3 K η θ →
        Theory3 K (reductionSeq_whiskerLeft_in_Theory2 K r η)
          (reductionSeq_whiskerLeft_in_Theory2 K r θ)
  | _, _, _, .refl _, _, _, _, _, Κ => Κ
  | _, _, _, .step s rest, _, _, _, _, Κ =>
      Theory3.whiskerLeftCongr K (betaEtaStep_in_Theory1 K _ _ s)
        (reductionSeq_whiskerLeftCongr_in_Theory3 K rest Κ)
  | _, _, _, .stepInv s rest, _, _, _, _, Κ =>
      Theory3.whiskerLeftCongr K (betaEtaStepInv_in_Theory1 K _ _ s)
        (reductionSeq_whiskerLeftCongr_in_Theory3 K rest Κ)

/-- Structural left whiskering along an explicit βη path commutes with vertical
composition up to semantic 3-cells. -/
noncomputable def reductionSeq_whiskerLeftTrans_in_Theory3
    (K : ExtensionalKanComplex) {L M N : Term} (r : ReductionSeq L M)
    {p q s : ReductionSeq M N}
    (η : Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q))
    (θ : Theory2 K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K s)) :
    Theory3 K
      (reductionSeq_whiskerLeft_in_Theory2 K r (Theory2.trans K η θ))
      (Theory2.trans K (reductionSeq_whiskerLeft_in_Theory2 K r η)
        (reductionSeq_whiskerLeft_in_Theory2 K r θ)) := by
  induction r with
  | refl _ =>
      exact Theory3.refl K (Theory2.trans K η θ)
  | step t rest ih =>
      exact Theory3.trans K
        (Theory3.whiskerLeftCongr K (betaEtaStep_in_Theory1 K _ _ t)
          (ih η θ))
        (Theory3.whiskerLeftTrans K (betaEtaStep_in_Theory1 K _ _ t)
          (reductionSeq_whiskerLeft_in_Theory2 K rest η)
          (reductionSeq_whiskerLeft_in_Theory2 K rest θ))
  | stepInv t rest ih =>
      exact Theory3.trans K
        (Theory3.whiskerLeftCongr K (betaEtaStepInv_in_Theory1 K _ _ t)
          (ih η θ))
        (Theory3.whiskerLeftTrans K (betaEtaStepInv_in_Theory1 K _ _ t)
          (reductionSeq_whiskerLeft_in_Theory2 K rest η)
          (reductionSeq_whiskerLeft_in_Theory2 K rest θ))

/-- Structural left whiskering along an explicit βη path commutes with symmetry
up to semantic 3-cells. -/
noncomputable def reductionSeq_whiskerLeftSymm_in_Theory3
    (K : ExtensionalKanComplex) :
    {L M N : Term} → (r : ReductionSeq L M) → {p q : ReductionSeq M N} →
      (η : Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q)) →
        Theory3 K
          (reductionSeq_whiskerLeft_in_Theory2 K r (Theory2.symm K η))
          (Theory2.symm K (reductionSeq_whiskerLeft_in_Theory2 K r η))
  | _, _, _, .refl _, _, _, η =>
      Theory3.refl K (Theory2.symm K η)
  | _, _, _, .step s rest, _, _, η =>
      Theory3.trans K
        (Theory3.whiskerLeftCongr K (betaEtaStep_in_Theory1 K _ _ s)
          (reductionSeq_whiskerLeftSymm_in_Theory3 K rest η))
        (Theory3.whiskerLeftSymm K (betaEtaStep_in_Theory1 K _ _ s)
          (reductionSeq_whiskerLeft_in_Theory2 K rest η))
  | _, _, _, .stepInv s rest, _, _, η =>
      Theory3.trans K
        (Theory3.whiskerLeftCongr K (betaEtaStepInv_in_Theory1 K _ _ s)
          (reductionSeq_whiskerLeftSymm_in_Theory3 K rest η))
        (Theory3.whiskerLeftSymm K (betaEtaStepInv_in_Theory1 K _ _ s)
          (reductionSeq_whiskerLeft_in_Theory2 K rest η))

/-- Structural comparison between semantic composition of interpreted explicit
βη paths and interpretation of their syntactic concatenation. -/
noncomputable def reductionSeq_comp_in_Theory2
    (K : ExtensionalKanComplex) :
    {L M N : Term} → (p : ReductionSeq L M) → (q : ReductionSeq M N) →
      Theory2 K
        (Theory1.comp K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q))
        (reductionSeq_in_Theory1 K (ReductionSeq.concat p q))
  | _, _, _, .refl _, q =>
      Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)
  | _, _, _, .step s rest, q =>
      Theory2.trans K
        (Theory2.associator K (betaEtaStep_in_Theory1 K _ _ s)
          (reductionSeq_in_Theory1 K rest) (reductionSeq_in_Theory1 K q))
        (Theory2.whiskerLeft K (betaEtaStep_in_Theory1 K _ _ s)
          (reductionSeq_comp_in_Theory2 K rest q))
  | _, _, _, .stepInv s rest, q =>
      Theory2.trans K
        (Theory2.associator K (betaEtaStepInv_in_Theory1 K _ _ s)
          (reductionSeq_in_Theory1 K rest) (reductionSeq_in_Theory1 K q))
        (Theory2.whiskerLeft K (betaEtaStepInv_in_Theory1 K _ _ s)
          (reductionSeq_comp_in_Theory2 K rest q))

/-- Generic structural right whiskering of a semantic 2-cell along an explicit
βη path in a fixed model.

The full and structural 2-cell interpreters special-case reflexive input and
use the normalized semantic whisker directly. This helper remains the generic
shell used for non-reflexive right whiskering. -/
noncomputable def reductionSeq_whiskerRight_in_Theory2
    (K : ExtensionalKanComplex) {L M N : Term} {p q : ReductionSeq L M}
    (η : Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q))
    (s : ReductionSeq M N) :
    Theory2 K (reductionSeq_in_Theory1 K (ReductionSeq.concat p s))
      (reductionSeq_in_Theory1 K (ReductionSeq.concat q s)) :=
  Theory2.trans K
    (Theory2.symm K (reductionSeq_comp_in_Theory2 K p s))
    (Theory2.trans K
      (Theory2.whiskerRight K η (reductionSeq_in_Theory1 K s))
      (reductionSeq_comp_in_Theory2 K q s))

/-- Structural-endpoint shell for the normalized semantic left whisker. The outer
endpoints stay on `reductionSeq_in_Theory1`, while the middle of the shell
passes through the normalized semantic left whisker and the structural
comparison cells for the source and target explicit composites. -/
noncomputable def reductionSeq_whiskerLeft_shell_in_Theory2
    (K : ExtensionalKanComplex) {L M N : Term} (r : ReductionSeq L M)
    {p q : ReductionSeq M N}
    (η : Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q)) :
    Theory2 K (reductionSeq_in_Theory1 K (ReductionSeq.concat r p))
      (reductionSeq_in_Theory1 K (ReductionSeq.concat r q)) :=
  Theory2.trans K
    (Theory2.symm K (reductionSeq_comp_in_Theory2 K r p))
    (Theory2.trans K
      (Theory2.whiskerLeft K (reductionSeq_in_Theory1 K r) η)
      (reductionSeq_comp_in_Theory2 K r q))

/-- Every explicit syntactic 2-cell between parallel βη paths induces a
semantic 2-conversion between the corresponding structural semantic 1-cells in
a fixed extensional Kan complex. -/
noncomputable def homotopy2Deriv_in_Theory2
    (K : ExtensionalKanComplex) :
    {M N : Term} → {p q : ReductionSeq M N} →
      Homotopy2Deriv p q →
        Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q)
  | _, _, _, _, .refl p => Theory2.refl K (reductionSeq_in_Theory1 K p)
  | _, _, _, _, .ofEq h =>
      Theory2.ofEq K (congrArg (fun r => reductionSeq_in_Theory1 K r) h)
  | _, _, _, _, .symm α =>
      Theory2.symm K (homotopy2Deriv_in_Theory2 K α)
  | _, _, _, _, .trans α β =>
      Theory2.trans K (homotopy2Deriv_in_Theory2 K α) (homotopy2Deriv_in_Theory2 K β)
  | _, _, _, _, .diamond p₁ p₂ q₁ q₂ =>
      let c₁ := ReductionSeq.concat p₁ q₁
      let c₂ := ReductionSeq.concat p₂ q₂
      Theory2.trans K
        (reductionSeq_in_eq_in_Theory2 K c₁)
        (Theory2.trans K
          (Theory2.ofEq K (reductionSeq_eq_in_Theory1_eq K c₁ c₂))
          (Theory2.symm K (reductionSeq_in_eq_in_Theory2 K c₂)))
  | _, _, _, _, .whiskerLeft r α =>
      reductionSeq_whiskerLeft_in_Theory2 K r (homotopy2Deriv_in_Theory2 K α)
  | _, _, _, _, .whiskerRight (.refl p) s =>
      Theory2.refl K (reductionSeq_in_Theory1 K (ReductionSeq.concat p s))
  | _, _, _, _, .whiskerRight α s =>
      reductionSeq_whiskerRight_in_Theory2 K (homotopy2Deriv_in_Theory2 K α) s

/-- Every explicit syntactic 2-cell between parallel βη paths induces a
semantic 2-conversion between the corresponding structural semantic 1-cells in
a fixed extensional Kan complex. -/
noncomputable def homotopy2_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term}
    {p q : ReductionSeq M N} (α : Homotopy2 p q) :
    Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q) :=
  homotopy2Deriv_in_Theory2 K α.deriv

/-- Interpreting an equality-generated syntactic 2-cell is exactly the
corresponding equality-generated semantic 2-cell. -/
theorem homotopy2_in_Theory2_ofEq
    (K : ExtensionalKanComplex) {M N : Term} {p q : ReductionSeq M N}
    (h : p = q) :
    homotopy2_in_Theory2 K (HigherTerms.Homotopy2.ofEq h) =
      Theory2.ofEq K (congrArg (fun r => reductionSeq_in_Theory1 K r) h) := by
  cases h
  rfl

/-- Interpreting a syntactic reflexive 2-cell in a fixed model is
definitionally the reflexive semantic 2-cell on the interpreted path. -/
theorem homotopy2_in_Theory2_refl
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    homotopy2_in_Theory2 K (Homotopy2.refl p) =
      Theory2.refl K (reductionSeq_in_Theory1 K p) :=
  rfl

/-- Interpreting an equality-generated syntactic left whisker unfolds
definitionally to the corresponding structural left-whisker shell. -/
theorem homotopy2_in_Theory2_whiskerLeft_ofEq
    (K : ExtensionalKanComplex) {L M N : Term}
    (r : ReductionSeq L M) {p q : ReductionSeq M N} (h : p = q) :
    homotopy2_in_Theory2 K (whiskerLeft r (HigherTerms.Homotopy2.ofEq h)) =
      reductionSeq_whiskerLeft_in_Theory2 K r
        (Theory2.ofEq K (congrArg (fun t => reductionSeq_in_Theory1 K t) h)) := by
  cases h
  rfl

/-- Interpreting a reflexive syntactic right whisker in a fixed model unfolds
definitionally to the reflexive semantic 2-cell on the interpreted
concatenation. -/
theorem homotopy2_in_Theory2_whiskerRight_refl
    (K : ExtensionalKanComplex) {L M N : Term}
    (p : ReductionSeq L M) (s : ReductionSeq M N) :
    homotopy2_in_Theory2 K (whiskerRight (Homotopy2.refl p) s) =
      Theory2.refl K (reductionSeq_in_Theory1 K (ReductionSeq.concat p s)) :=
  rfl

/-- Interpreting an equality-generated syntactic right whisker unfolds
definitionally to the corresponding structural right-whisker shell. -/
theorem homotopy2_in_Theory2_whiskerRight_ofEq
    (K : ExtensionalKanComplex) {L M N : Term}
    {p q : ReductionSeq L M} (h : p = q) (s : ReductionSeq M N) :
    homotopy2_in_Theory2 K (whiskerRight (HigherTerms.Homotopy2.ofEq h) s) =
      reductionSeq_whiskerRight_in_Theory2 K
        (Theory2.ofEq K (congrArg (fun r => reductionSeq_in_Theory1 K r) h)) s :=
  by
    cases h
    rfl

/-- Semantic 3-cell packaging the definitional bridge from the interpreted
syntactic `whiskerRight` reflexivity source to the reflexive semantic source on
the interpreted concatenation. -/
noncomputable def homotopy2_whiskerRight_refl_source_bridge_in_Theory3
    (K : ExtensionalKanComplex) {L M N : Term}
    (p : ReductionSeq L M) (s : ReductionSeq M N) :
    Theory3 K
      (homotopy2_in_Theory2 K (whiskerRight (Homotopy2.refl p) s))
      (Theory2.refl K (reductionSeq_in_Theory1 K (ReductionSeq.concat p s))) :=
  Theory3.ofEq K (homotopy2_in_Theory2_whiskerRight_refl K p s)

/-- Interpreting the reflexive syntactic 2-cell on a concatenated path is
definitionally the reflexive semantic 2-cell on the interpreted concatenation. -/
theorem homotopy2_in_Theory2_refl_concat
    (K : ExtensionalKanComplex) {L M N : Term}
    (p : ReductionSeq L M) (s : ReductionSeq M N) :
    homotopy2_in_Theory2 K (Homotopy2.refl (ReductionSeq.concat p s)) =
      Theory2.refl K (reductionSeq_in_Theory1 K (ReductionSeq.concat p s)) :=
  rfl

/-- Semantic 3-cell packaging the definitional bridge from the interpreted
syntactic reflexive target of `whiskerRightRefl` to the structural semantic
reflexive target on the concatenated path. -/
noncomputable def homotopy2_refl_concat_target_bridge_in_Theory3
    (K : ExtensionalKanComplex) {L M N : Term}
    (p : ReductionSeq L M) (s : ReductionSeq M N) :
    Theory3 K
      (homotopy2_in_Theory2 K (Homotopy2.refl (ReductionSeq.concat p s)))
      (Theory2.refl K (reductionSeq_in_Theory1 K (ReductionSeq.concat p s))) :=
  Theory3.ofEq K (homotopy2_in_Theory2_refl_concat K p s)

/-- Every explicit syntactic 2-cell admits a reflexive semantic 3-cell over
its interpreted semantic 2-cell in a fixed model. -/
noncomputable def homotopy2_refl_in_Theory3
    (K : ExtensionalKanComplex) {M N : Term}
    {p q : ReductionSeq M N} (α : Homotopy2 p q) :
    Theory3 K (homotopy2_in_Theory2 K α) (homotopy2_in_Theory2 K α) :=
  Theory3.refl K (homotopy2_in_Theory2 K α)

/-- Equality of explicit syntactic 2-cells induces a semantic 3-cell between
their interpreted semantic 2-cells in a fixed model. -/
noncomputable def homotopy2_eq_in_Theory3
    (K : ExtensionalKanComplex) {M N : Term}
    {p q : ReductionSeq M N} {α β : Homotopy2 p q} (h : α = β) :
    Theory3 K (homotopy2_in_Theory2 K α) (homotopy2_in_Theory2 K β) :=
  Theory3.ofEq K (congrArg (fun γ => homotopy2_in_Theory2 K γ) h)

/-- The semantic image of syntactic interchange is already a semantic 3-cell in
the current simplicial layer because semantic horizontal composition is defined
by the corresponding whiskering composite. -/
noncomputable def homotopy2_interchange_in_Theory3
    (K : ExtensionalKanComplex) {L M N : Term}
    {p p' : ReductionSeq L M} {q q' : ReductionSeq M N}
    (α : Homotopy2 p p') (β : Homotopy2 q q') :
    Theory3 K
      (Theory2.hcomp K (homotopy2_in_Theory2 K α) (homotopy2_in_Theory2 K β))
      (Theory2.trans K
        (Theory2.whiskerRight K (homotopy2_in_Theory2 K α) (reductionSeq_in_Theory1 K q))
        (Theory2.whiskerLeft K (reductionSeq_in_Theory1 K p') (homotopy2_in_Theory2 K β))) :=
  Theory3.interchange K (homotopy2_in_Theory2 K α) (homotopy2_in_Theory2 K β)

/-- Alternative interchange on interpreted explicit 2-cells at the semantic
3-cell layer. -/
noncomputable def homotopy2_interchange'_in_Theory3
    (K : ExtensionalKanComplex) {L M N : Term}
    {p p' : ReductionSeq L M} {q q' : ReductionSeq M N}
    (α : Homotopy2 p p') (β : Homotopy2 q q') :
    Theory3 K
      (Theory2.hcomp K (homotopy2_in_Theory2 K α) (homotopy2_in_Theory2 K β))
      (Theory2.trans K
        (Theory2.whiskerLeft K (reductionSeq_in_Theory1 K p) (homotopy2_in_Theory2 K β))
        (Theory2.whiskerRight K (homotopy2_in_Theory2 K α) (reductionSeq_in_Theory1 K q'))) :=
  Theory3.interchange' K (homotopy2_in_Theory2 K α) (homotopy2_in_Theory2 K β)

/-- Reflexivity of the structural semantic 2-cell associated to an explicit βη
path in a fixed model. -/
noncomputable def reductionSeq_refl_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K p) :=
  Theory2.refl K (reductionSeq_in_Theory1 K p)

/-- Associator for semantic composition of the structural 1-cells induced by
explicit βη paths in a fixed model. -/
noncomputable def reductionSeq_associator_in_Theory2
    (K : ExtensionalKanComplex) {L M N P : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory2 K
      (Theory1.comp K
        (Theory1.comp K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q))
        (reductionSeq_in_Theory1 K r))
      (Theory1.comp K
        (reductionSeq_in_Theory1 K p)
        (Theory1.comp K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))) :=
  Theory2.associator K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q)
    (reductionSeq_in_Theory1 K r)

/-- Right inverse law for the semantic 1-cell induced by an explicit βη path in
a fixed model. -/
noncomputable def reductionSeq_rightInverse_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory2 K
      (Theory1.comp K (reductionSeq_in_Theory1 K p) (reductionSeq_inv_in_Theory1 K p))
      (Theory1.refl K M) :=
  Theory2.rightInverse K (reductionSeq_in_Theory1 K p)

/-- Left inverse law for the semantic 1-cell induced by an explicit βη path in
a fixed model. -/
noncomputable def reductionSeq_leftInverse_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory2 K
      (Theory1.comp K (reductionSeq_inv_in_Theory1 K p) (reductionSeq_in_Theory1 K p))
      (Theory1.refl K N) :=
  Theory2.leftInverse K (reductionSeq_in_Theory1 K p)

/-- Symmetry of the structural semantic 2-cell associated to explicit βη
paths in a fixed model. -/
noncomputable def reductionSeq_symm_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} {p q : ReductionSeq M N} :
    Theory2 K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q) →
      Theory2 K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K p)
  | η => Theory2.symm K η

/-- Left unitor for the structural semantic 1-cell associated to an explicit βη
path in a fixed model. -/
noncomputable def reductionSeq_leftUnitor_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory2 K
      (Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K p))
      (reductionSeq_in_Theory1 K p) :=
  Theory2.leftUnitor K (reductionSeq_in_Theory1 K p)

/-- Composing the structural semantic comparison for `refl M · p` with the
endpoint equality of `concat_refl_left` yields the normalized semantic left
unitor, up to a semantic 3-cell.

This is the left-handed analogue of `reductionSeq_comp_rightUnitor_in_Theory3`
and is the exact normalization step needed in the `p = refl` base case of the
associator endpoint bridge. -/
noncomputable def reductionSeq_comp_leftUnitor_in_Theory3
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory3 K
      (Theory2.trans K
        (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p)
        (Theory2.ofEq K
          (congrArg (fun r => reductionSeq_in_Theory1 K r)
            (ReductionSeq.concat_refl_left p))))
      (reductionSeq_leftUnitor_in_Theory2 K p) :=
  Theory3.transReflRight K (reductionSeq_leftUnitor_in_Theory2 K p)

/-- The structural semantic comparison for `refl M · p` is already the semantic
left unitor, since the endpoint equality of `concat_refl_left` is definitionally
trivial at the `Theory1` level. This packages the normalized comparison without
the auxiliary `Theory2.ofEq` tail. -/
noncomputable def reductionSeq_comp_leftUnitor_direct_in_Theory3
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory3 K
      (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p)
      (reductionSeq_leftUnitor_in_Theory2 K p) := by
  have hEq :
      congrArg (fun r => reductionSeq_in_Theory1 K r)
        (ReductionSeq.concat_refl_left p) = rfl := by
    exact Subsingleton.elim _ _
  exact Theory3.trans K
    (Theory3.symm K
      (Theory3.transReflRight K
        (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p)))
    (by
      cases hEq
      exact reductionSeq_comp_leftUnitor_in_Theory3 K p)

/-- Left unitor on a structural semantic composite is coherently the associator
followed by right whiskering of the left unitor. This is the normalized
left-handed counterpart of `reductionSeq_comp_rightUnitor_in_Theory3`. -/
noncomputable def reductionSeq_leftUnitorComp_in_Theory3
    (K : ExtensionalKanComplex) {M N P : Term}
    (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory3 K
      (Theory2.trans K
        (Theory2.associator K
          (Theory1.refl K M)
          (reductionSeq_in_Theory1 K q)
          (reductionSeq_in_Theory1 K r))
        (Theory2.leftUnitor K
          (Theory1.comp K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))))
      (Theory2.whiskerRight K
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))
        (reductionSeq_in_Theory1 K r)) :=
  Theory3.leftUnitorComp K
    (reductionSeq_in_Theory1 K q)
    (reductionSeq_in_Theory1 K r)

/-- Structural reduction-sequence wrapper for the left-unitor triangle
comparison
`triangle(associator(refl, q, r), whiskerRight(leftUnitor q, r)) ~ leftUnitor (q · r)`.

This packages the raw semantic triangle form of `reductionSeq_leftUnitorComp` so
the refl target-side bridge can work directly with triangle comparisons instead
of rebuilding the pointwise `Theory1` inputs. -/
noncomputable def reductionSeq_leftUnitorCompTriangleComparison_in_Theory3
    (K : ExtensionalKanComplex) {M N P : Term}
    (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory3 K
      (fun ρ =>
        let K0 := K.toReflexiveKanComplex.toKanComplex
        K0.trianglePath2
          (K0.associatorPath2
            (K0.reflPath (interpret K.toReflexiveKanComplex ρ M))
            (reductionSeq_in_Theory1 K q ρ)
            (reductionSeq_in_Theory1 K r ρ)).toTriangle
          (K0.whiskerRightPath2
            (K0.leftUnitorPath2 (reductionSeq_in_Theory1 K q ρ))
            (reductionSeq_in_Theory1 K r ρ)).toTriangle)
      (Theory2.leftUnitor K
        (Theory1.comp K
          (reductionSeq_in_Theory1 K q)
          (reductionSeq_in_Theory1 K r))) :=
  Theory3.leftUnitorCompTriangleComparison K
    (reductionSeq_in_Theory1 K q)
    (reductionSeq_in_Theory1 K r)

/-- Left unitor naturality specialized to the structural semantic comparison
between an explicit composite and the interpretation of the concatenated path. -/
noncomputable def reductionSeq_leftUnitorNaturality_in_Theory3
    (K : ExtensionalKanComplex) {M N P : Term}
    (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory3 K
      (Theory2.trans K
        (Theory2.whiskerLeft K (Theory1.refl K M)
          (reductionSeq_comp_in_Theory2 K q r))
        (Theory2.leftUnitor K
          (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))))
      (Theory2.trans K
        (Theory2.leftUnitor K
          (Theory1.comp K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r)))
        (reductionSeq_comp_in_Theory2 K q r)) :=
  Theory3.leftUnitorNaturality K (reductionSeq_comp_in_Theory2 K q r)

/-- Right unitor for the structural semantic 1-cell associated to an explicit βη
path in a fixed model. -/
noncomputable def reductionSeq_rightUnitor_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory2 K
      (Theory1.comp K (reductionSeq_in_Theory1 K p) (Theory1.refl K N))
      (reductionSeq_in_Theory1 K p) :=
  Theory2.rightUnitor K (reductionSeq_in_Theory1 K p)

/-- Structural-endpoint shell for the normalized semantic right unitor. This is
the comparison shape needed to relate the interpreted syntactic right unitor to
the normalized semantic right-unitor witness while staying on
`reductionSeq_in_Theory1` endpoints. -/
noncomputable def reductionSeq_rightUnitor_shell_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory2 K
      (reductionSeq_in_Theory1 K (ReductionSeq.concat p (ReductionSeq.refl N)))
      (reductionSeq_in_Theory1 K p) :=
  Theory2.trans K
    (Theory2.symm K (reductionSeq_comp_in_Theory2 K p (ReductionSeq.refl N)))
    (reductionSeq_rightUnitor_in_Theory2 K p)

/-- Composing the structural semantic comparison for `p · refl` with the
endpoint equality of `concat_refl_right` yields the normalized semantic right
unitor, up to a semantic 3-cell. -/
noncomputable def reductionSeq_comp_rightUnitor_in_Theory3
    (K : ExtensionalKanComplex) :
    {M N : Term} → (p : ReductionSeq M N) →
      Theory3 K
        (Theory2.trans K
          (reductionSeq_comp_in_Theory2 K p (ReductionSeq.refl N))
          (Theory2.ofEq K
            (congrArg (fun r => reductionSeq_in_Theory1 K r)
              (ReductionSeq.concat_refl_right p))))
        (reductionSeq_rightUnitor_in_Theory2 K p)
  | _, _, .refl M =>
      Theory3.trans K
        (Theory3.transReflRight K
          (reductionSeq_leftUnitor_in_Theory2 K (ReductionSeq.refl M)))
        (Theory3.reflUnitors K (M := M))
  | _, _, .step s rest => by
      let α := betaEtaStep_in_Theory1 K _ _ s
      let hRest := congrArg (fun r => reductionSeq_in_Theory1 K r)
        (ReductionSeq.concat_refl_right rest)
      let eRest : Theory2 K
          (reductionSeq_in_Theory1 K (ReductionSeq.concat rest (ReductionSeq.refl _)))
          (reductionSeq_in_Theory1 K rest) :=
        Theory2.ofEq K hRest
      let eStep : Theory2 K
          (reductionSeq_in_Theory1 K
              (ReductionSeq.concat (ReductionSeq.step s rest) (ReductionSeq.refl _)))
          (reductionSeq_in_Theory1 K (ReductionSeq.step s rest)) :=
        Theory2.ofEq K (congrArg (fun δ => Theory1.comp K α δ) hRest)
      have hWhiskEq :
          Theory3 K (Theory2.whiskerLeft K α eRest) eStep :=
        Theory3.whiskerLeftOfEq K α hRest
      have hInner :
          Theory3 K
            (Theory2.trans K
              (Theory2.whiskerLeft K α
                (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)))
              eStep)
            (Theory2.whiskerLeft K α
              (reductionSeq_rightUnitor_in_Theory2 K rest)) := by
        exact Theory3.trans K
          (Theory3.transCongrRight K
            (Theory2.whiskerLeft K α
              (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)))
            (Theory3.symm K hWhiskEq))
          (Theory3.trans K
            (Theory3.symm K (Theory3.whiskerLeftTrans K α
              (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)) eRest))
            (Theory3.whiskerLeftCongr K α
              (reductionSeq_comp_rightUnitor_in_Theory3 K rest)))
      exact Theory3.trans K
        (Theory3.transAssoc K
          (Theory2.associator K α (reductionSeq_in_Theory1 K rest) (Theory1.refl K _))
          (Theory2.whiskerLeft K α
            (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)))
          eStep)
        (Theory3.trans K
          (Theory3.transCongrRight K
            (Theory2.associator K α (reductionSeq_in_Theory1 K rest) (Theory1.refl K _))
            hInner)
          (Theory3.rightUnitorComp K α (reductionSeq_in_Theory1 K rest)))
  | _, _, .stepInv s rest => by
      let α := betaEtaStepInv_in_Theory1 K _ _ s
      let hRest := congrArg (fun r => reductionSeq_in_Theory1 K r)
        (ReductionSeq.concat_refl_right rest)
      let eRest : Theory2 K
          (reductionSeq_in_Theory1 K (ReductionSeq.concat rest (ReductionSeq.refl _)))
          (reductionSeq_in_Theory1 K rest) :=
        Theory2.ofEq K hRest
      let eStep : Theory2 K
          (reductionSeq_in_Theory1 K
              (ReductionSeq.concat (ReductionSeq.stepInv s rest) (ReductionSeq.refl _)))
          (reductionSeq_in_Theory1 K (ReductionSeq.stepInv s rest)) :=
        Theory2.ofEq K (congrArg (fun δ => Theory1.comp K α δ) hRest)
      have hWhiskEq :
          Theory3 K (Theory2.whiskerLeft K α eRest) eStep :=
        Theory3.whiskerLeftOfEq K α hRest
      have hInner :
          Theory3 K
            (Theory2.trans K
              (Theory2.whiskerLeft K α
                (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)))
              eStep)
            (Theory2.whiskerLeft K α
              (reductionSeq_rightUnitor_in_Theory2 K rest)) := by
        exact Theory3.trans K
          (Theory3.transCongrRight K
            (Theory2.whiskerLeft K α
              (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)))
            (Theory3.symm K hWhiskEq))
          (Theory3.trans K
            (Theory3.symm K (Theory3.whiskerLeftTrans K α
              (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)) eRest))
            (Theory3.whiskerLeftCongr K α
              (reductionSeq_comp_rightUnitor_in_Theory3 K rest)))
      exact Theory3.trans K
        (Theory3.transAssoc K
          (Theory2.associator K α (reductionSeq_in_Theory1 K rest) (Theory1.refl K _))
          (Theory2.whiskerLeft K α
            (reductionSeq_comp_in_Theory2 K rest (ReductionSeq.refl _)))
          eStep)
        (Theory3.trans K
          (Theory3.transCongrRight K
            (Theory2.associator K α (reductionSeq_in_Theory1 K rest) (Theory1.refl K _))
            hInner)
          (Theory3.rightUnitorComp K α (reductionSeq_in_Theory1 K rest)))

/-- The interpreted syntactic right unitor agrees with the structural-endpoint
right-unitor shell built from the normalized semantic right unitor. -/
noncomputable def homotopy2_rightUnitor_bridge_in_Theory3
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory3 K
      (homotopy2_in_Theory2 K (HigherTerms.rightUnitor p))
      (reductionSeq_rightUnitor_shell_in_Theory2 K p) := by
  let e : Theory2 K
      (reductionSeq_in_Theory1 K (ReductionSeq.concat p (ReductionSeq.refl N)))
      (reductionSeq_in_Theory1 K p) :=
    Theory2.ofEq K
      (congrArg (fun r => reductionSeq_in_Theory1 K r)
        (ReductionSeq.concat_refl_right p))
  have hShell : Theory3 K (reductionSeq_rightUnitor_shell_in_Theory2 K p) e := by
    let c := reductionSeq_comp_in_Theory2 K p (ReductionSeq.refl N)
    exact Theory3.trans K
      (Theory3.transCongrRight K (Theory2.symm K c)
        (Theory3.symm K (reductionSeq_comp_rightUnitor_in_Theory3 K p)))
      (Theory3.trans K
        (Theory3.symm K (Theory3.transAssoc K (Theory2.symm K c) c e))
        (Theory3.trans K
          (Theory3.transCongrLeft K (Theory3.transLeftCancel K c) e)
          (Theory3.transReflLeft K e)))
  have hInterp :
      homotopy2_in_Theory2 K (HigherTerms.rightUnitor p) = e :=
    homotopy2_in_Theory2_ofEq K (ReductionSeq.concat_refl_right p)
  exact hInterp ▸ Theory3.symm K hShell

/-- Structural-endpoint shell for the normalized semantic left unitor. This is
the comparison shape needed to relate the interpreted syntactic left unitor to
the normalized semantic left-unitor witness while staying on
`reductionSeq_in_Theory1` endpoints. -/
noncomputable def reductionSeq_leftUnitor_shell_in_Theory2
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory2 K
      (reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) p))
      (reductionSeq_in_Theory1 K p) :=
  Theory2.trans K
    (Theory2.symm K (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p))
    (reductionSeq_leftUnitor_in_Theory2 K p)

/-- Composing the explicit semantic comparison `comp_in refl p` with the structural
left-unitor shell recovers the normalized semantic left unitor. This packages the
endpoint bookkeeping needed to replace a raw `comp_in` leg by the left-unitor
shell in refl-specialized target-side calculations. -/
noncomputable def reductionSeq_comp_leftUnitor_shell_in_Theory3
    (K : ExtensionalKanComplex) {M N : Term} (p : ReductionSeq M N) :
    Theory3 K
      (Theory2.trans K
        (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p)
        (reductionSeq_leftUnitor_shell_in_Theory2 K p))
      (reductionSeq_leftUnitor_in_Theory2 K p) := by
  exact Theory3.trans K
    (Theory3.symm K
      (Theory3.transAssoc K
        (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p)
        (Theory2.symm K (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p))
        (reductionSeq_leftUnitor_in_Theory2 K p)))
    (Theory3.trans K
      (Theory3.transCongrLeft K
        (Theory3.transRightCancel K
          (reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) p))
        (reductionSeq_leftUnitor_in_Theory2 K p))
      (Theory3.transReflLeft K (reductionSeq_leftUnitor_in_Theory2 K p)))

/-- Appending the structural left-unitor shell to the raw refl target leg
normalizes the entire inner left-unitor composite route to the semantic
right-whiskered left unitor followed by the comparison `q · r -> q ++ r`.

This isolates the exact endpoint bookkeeping needed on the target side of the
refl associator bridge: the remaining difficulty is no longer the explicit
left-unitor shell itself, but only how that normalized factor interacts with the
outer whisker by an arbitrary `α`. -/
noncomputable def reductionSeq_leftUnitorCompShell_in_Theory3
    (K : ExtensionalKanComplex) {M N P : Term}
    (q : ReductionSeq M N) (r : ReductionSeq N P) :
    let δ := reductionSeq_in_Theory1 K r
    let c₀ := reductionSeq_comp_in_Theory2 K q r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    Theory3 K
      (Theory2.trans K
        (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
        (Theory2.trans K
          (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
          (Theory2.trans K e
            (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
      (Theory2.trans K
        (Theory2.whiskerRight K
          (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ)
        c₀) := by
  let δ := reductionSeq_in_Theory1 K r
  let c₀ := reductionSeq_comp_in_Theory2 K q r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  have hShell :
      Theory3 K
        (Theory2.trans K e
          (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))
        (reductionSeq_leftUnitor_in_Theory2 K (ReductionSeq.concat q r)) := by
    simpa [e] using
      (reductionSeq_comp_leftUnitor_shell_in_Theory3 K (ReductionSeq.concat q r))
  have hTail :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
          (Theory2.trans K e
            (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r))))
        (Theory2.trans K
          (Theory2.leftUnitor K
            (Theory1.comp K (reductionSeq_in_Theory1 K q) δ))
          c₀) := by
    exact Theory3.trans K
      (Theory3.transCongrRight K
        (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
        hShell)
      (reductionSeq_leftUnitorNaturality_in_Theory3 K q r)
  have hComp :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
          (Theory2.leftUnitor K
            (Theory1.comp K (reductionSeq_in_Theory1 K q) δ)))
        (Theory2.whiskerRight K
          (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ) :=
    reductionSeq_leftUnitorComp_in_Theory3 K q r
  exact Theory3.trans K
    (Theory3.transCongrRight K
      (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
      hTail)
    (Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K
          (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
          (Theory2.leftUnitor K
            (Theory1.comp K (reductionSeq_in_Theory1 K q) δ))
          c₀))
      (Theory3.transCongrLeft K hComp c₀))

/-- Structural-endpoint shell for the normalized semantic associator. The outer
endpoints stay on `reductionSeq_in_Theory1`, while the middle of the shell
passes through the semantic right-whiskered comparison, the semantic
associator, and the semantic left whisker of the target-side composition
comparison. -/
noncomputable def reductionSeq_associator_source_in_Theory2
    (K : ExtensionalKanComplex) {L M N P : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory2 K
      (reductionSeq_in_Theory1 K
        (ReductionSeq.concat (ReductionSeq.concat p q) r))
      (Theory1.comp K
        (Theory1.comp K (reductionSeq_in_Theory1 K p) (reductionSeq_in_Theory1 K q))
        (reductionSeq_in_Theory1 K r)) :=
  Theory2.trans K
    (Theory2.symm K (reductionSeq_comp_in_Theory2 K (ReductionSeq.concat p q) r))
    (Theory2.whiskerRight K
      (Theory2.symm K (reductionSeq_comp_in_Theory2 K p q))
      (reductionSeq_in_Theory1 K r))

/-- Target-side normalization leg for the structural associator shell. -/
noncomputable def reductionSeq_associator_target_in_Theory2
    (K : ExtensionalKanComplex) {L M N P : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory2 K
      (Theory1.comp K
        (reductionSeq_in_Theory1 K p)
        (Theory1.comp K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r)))
      (reductionSeq_in_Theory1 K
        (ReductionSeq.concat p (ReductionSeq.concat q r))) :=
  Theory2.trans K
    (Theory2.whiskerLeft K (reductionSeq_in_Theory1 K p)
      (reductionSeq_comp_in_Theory2 K q r))
    (reductionSeq_comp_in_Theory2 K p (ReductionSeq.concat q r))

/-- Structural-endpoint shell for the normalized semantic associator. The outer
endpoints stay on `reductionSeq_in_Theory1`, while the middle of the shell
passes through the semantic right-whiskered comparison, the semantic
associator, and the semantic left whisker of the target-side composition
comparison. -/
noncomputable def reductionSeq_associator_shell_in_Theory2
    (K : ExtensionalKanComplex) {L M N P : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory2 K
      (reductionSeq_in_Theory1 K
        (ReductionSeq.concat (ReductionSeq.concat p q) r))
      (reductionSeq_in_Theory1 K
        (ReductionSeq.concat p (ReductionSeq.concat q r))) :=
  Theory2.trans K
    (reductionSeq_associator_source_in_Theory2 K p q r)
    (Theory2.trans K
      (reductionSeq_associator_in_Theory2 K p q r)
      (reductionSeq_associator_target_in_Theory2 K p q r))

/-- Source-side normalization for the structural associator shell when the left
explicit path begins with a forward βη step, assuming the special
left-whisker/right-whisker comparison for the composition shell on the tail.

This isolates the purely algebraic part of the source-side head bridge: once the
`whiskerLeftWhiskerRight`-style comparison for `reductionSeq_comp_in_Theory2`
is available, the remaining shell normalization is generic. -/
noncomputable def reductionSeq_associator_source_step_from_wlwr_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hWLWR :
      Theory3 K
        (Theory2.whiskerRight K
          (Theory2.whiskerLeft K (betaEtaStep_in_Theory1 K L M s)
            (reductionSeq_comp_in_Theory2 K rest q))
          (reductionSeq_in_Theory1 K r))
        (Theory2.trans K
          (Theory2.associator K
            (betaEtaStep_in_Theory1 K L M s)
            (Theory1.comp K
              (reductionSeq_in_Theory1 K rest)
              (reductionSeq_in_Theory1 K q))
            (reductionSeq_in_Theory1 K r))
          (Theory2.trans K
            (Theory2.whiskerLeft K
              (betaEtaStep_in_Theory1 K L M s)
              (Theory2.whiskerRight K
                (reductionSeq_comp_in_Theory2 K rest q)
                (reductionSeq_in_Theory1 K r)))
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStep_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q))
                (reductionSeq_in_Theory1 K r)))))) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.step s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStep_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStep_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStep_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStep_in_Theory1 K L M s
  let β := reductionSeq_in_Theory1 K rest
  let γ := reductionSeq_in_Theory1 K q
  let δ := reductionSeq_in_Theory1 K r
  let βγs := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
  let c1 := reductionSeq_comp_in_Theory2 K rest q
  let c2 := reductionSeq_comp_in_Theory2 K (ReductionSeq.concat rest q) r
  let c1s := reductionSeq_comp_in_Theory2 K (ReductionSeq.step s rest) q
  let c2s := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.step s rest) q) r
  let A1 := Theory2.associator K α β γ
  let A2 := Theory2.associator K α βγs δ
  let A2c := Theory2.associator K α (Theory1.comp K β γ) δ
  let sourceRest := reductionSeq_associator_source_in_Theory2 K rest q r
  let wrsc1 := Theory2.whiskerRight K (Theory2.symm K c1) δ
  let αwrsc1 := Theory2.whiskerLeft K α wrsc1
  let wrsA1 := Theory2.whiskerRight K (Theory2.symm K A1) δ
  have hSymmC2s :
      Theory3 K
        (Theory2.symm K c2s)
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          (Theory2.symm K A2)) := by
    exact Theory3.trans K
      (by
        simpa [c2s, A2, c2, α, βγs, δ, reductionSeq_comp_in_Theory2,
          ReductionSeq.concat, reductionSeq_in_Theory1] using
          (Theory3.symmTrans K A2 (Theory2.whiskerLeft K α c2)))
      (Theory3.transCongrLeft K
        (Theory3.invWhiskerLeft K α c2)
        (Theory2.symm K A2))
  have hWLWR' :
      Theory3 K
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)
        (Theory2.trans K A2c
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
            (Theory2.symm K A2))) := by
    simpa [A2c, A2, α, β, γ, δ, c1, reductionSeq_in_Theory1] using hWLWR
  have hWrsC1_left :
      Theory3 K
        (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
        (Theory2.trans K A2
          (Theory2.trans K αwrsc1 (Theory2.symm K A2c))) := by
    have hSymm0 :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
          (Theory2.symm K
            (Theory2.trans K A2c
              (Theory2.trans K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
                (Theory2.symm K A2)))) :=
      Theory3.symmCongr K hWLWR'
    have hSymm1 :
        Theory3 K
          (Theory2.symm K
            (Theory2.trans K A2c
              (Theory2.trans K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
                (Theory2.symm K A2))))
          (Theory2.trans K
            (Theory2.symm K
              (Theory2.trans K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
                (Theory2.symm K A2)))
            (Theory2.symm K A2c)) :=
      Theory3.symmTrans K A2c
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
          (Theory2.symm K A2))
    have hSymm2 :
        Theory3 K
          (Theory2.symm K
            (Theory2.trans K
              (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
              (Theory2.symm K A2)))
          (Theory2.trans K
            (Theory2.symm K (Theory2.symm K A2))
            (Theory2.symm K
              (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))) :=
      Theory3.symmTrans K
        (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
        (Theory2.symm K A2)
    have hA2ss :
        Theory3 K
          (Theory2.symm K (Theory2.symm K A2))
          A2 :=
      Theory3.symmSymm K A2
    have hLeftSymm :
        Theory3 K
          (Theory2.symm K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
          (Theory2.whiskerLeft K α
            (Theory2.symm K (Theory2.whiskerRight K c1 δ))) :=
      Theory3.invWhiskerLeft K α (Theory2.whiskerRight K c1 δ)
    have hRightSymm :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K c1 δ))
          wrsc1 :=
      Theory3.invWhiskerRight K c1 δ
    have hInner :
        Theory3 K
          (Theory2.trans K
            (Theory2.symm K
              (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
            (Theory2.symm K A2c))
          (Theory2.trans K αwrsc1 (Theory2.symm K A2c)) := by
      exact Theory3.trans K
        (Theory3.transCongrLeft K hLeftSymm (Theory2.symm K A2c))
        (Theory3.transCongrLeft K
          (Theory3.whiskerLeftCongr K α hRightSymm)
          (Theory2.symm K A2c))
    exact Theory3.trans K hSymm0
      (Theory3.trans K hSymm1
        (Theory3.trans K
          (Theory3.transCongrLeft K hSymm2 (Theory2.symm K A2c))
          (Theory3.trans K
            (Theory3.transAssoc K
              (Theory2.symm K (Theory2.symm K A2))
              (Theory2.symm K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
              (Theory2.symm K A2c))
            (Theory3.trans K
              (Theory3.transCongrLeft K hA2ss
                (Theory2.trans K
                  (Theory2.symm K
                    (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
                  (Theory2.symm K A2c)))
              (Theory3.transCongrRight K A2 hInner)))))
  have hWrsC1 :
      Theory3 K
        (Theory2.whiskerRight K (Theory2.symm K c1s) δ)
        (Theory2.trans K A2
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))) := by
    have h0 :
        Theory3 K
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ)
          (Theory2.symm K (Theory2.whiskerRight K c1s δ)) :=
      Theory3.whiskerRightSymm K c1s δ
    have h1 :
        Theory3 K
          (Theory2.whiskerRight K c1s δ)
          (Theory2.trans K
            (Theory2.whiskerRight K A1 δ)
            (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)) := by
      simpa [c1s, A1, c1, α, β, γ, reductionSeq_comp_in_Theory2,
        reductionSeq_in_Theory1] using!
        (Theory3.whiskerRightTrans K A1 (Theory2.whiskerLeft K α c1) δ)
    have h2 :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K c1s δ))
          (Theory2.symm K
            (Theory2.trans K
              (Theory2.whiskerRight K A1 δ)
              (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))) :=
      Theory3.symmCongr K h1
    have h3 :
        Theory3 K
          (Theory2.symm K
            (Theory2.trans K
              (Theory2.whiskerRight K A1 δ)
              (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)))
          (Theory2.trans K
            (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ))) :=
      Theory3.symmTrans K
        (Theory2.whiskerRight K A1 δ)
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)
    have h4 :
        Theory3 K
          (Theory2.trans K
            (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ)))
          (Theory2.trans K
            (Theory2.trans K A2
              (Theory2.trans K αwrsc1 (Theory2.symm K A2c)))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ))) :=
      Theory3.transCongrLeft K hWrsC1_left
        (Theory2.symm K (Theory2.whiskerRight K A1 δ))
    have h5 :
        Theory3 K
          (Theory2.trans K
            (Theory2.trans K A2
              (Theory2.trans K αwrsc1 (Theory2.symm K A2c)))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ)))
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c)
                (Theory2.symm K (Theory2.whiskerRight K A1 δ))))) := by
      exact Theory3.trans K
        (Theory3.transAssoc K A2
          (Theory2.trans K αwrsc1 (Theory2.symm K A2c))
          (Theory2.symm K (Theory2.whiskerRight K A1 δ)))
        (Theory3.transCongrRight K A2
          (Theory3.transAssoc K αwrsc1 (Theory2.symm K A2c)
            (Theory2.symm K (Theory2.whiskerRight K A1 δ))))
    have h6 :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K A1 δ))
          wrsA1 :=
      Theory3.invWhiskerRight K A1 δ
    exact Theory3.trans K h0
      (Theory3.trans K h2
        (Theory3.trans K h3
          (Theory3.trans K h4
            (Theory3.trans K h5
              (Theory3.transCongrRight K A2
                (Theory3.transCongrRight K αwrsc1
                  (Theory3.transCongrRight K (Theory2.symm K A2c) h6)))))))
  have hS0 :
      Theory3 K
        (Theory2.trans K (Theory2.symm K c2s)
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ))
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ)) :=
    Theory3.transCongrLeft K hSymmC2s
      (Theory2.whiskerRight K (Theory2.symm K c1s) δ)
  have hS1 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ))
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c) wrsA1)))) :=
    Theory3.transCongrRight K
      (Theory2.trans K
        (Theory2.whiskerLeft K α (Theory2.symm K c2))
        (Theory2.symm K A2))
      hWrsC1
  have hCancelA2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.symm K A2)
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
        (Theory2.trans K αwrsc1
          (Theory2.trans K (Theory2.symm K A2c) wrsA1)) := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K (Theory2.symm K A2) A2
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
      (Theory3.trans K
        (Theory3.transCongrLeft K (Theory3.transLeftCancel K A2)
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1)))
        (Theory3.transReflLeft K
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
  have hS2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))) := by
    exact Theory3.trans K
      (Theory3.transAssoc K
        (Theory2.whiskerLeft K α (Theory2.symm K c2))
        (Theory2.symm K A2)
        (Theory2.trans K A2
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
      (Theory3.transCongrRight K
        (Theory2.whiskerLeft K α (Theory2.symm K c2))
        hCancelA2)
  have hCombineSrc :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          αwrsc1)
        (Theory2.whiskerLeft K α sourceRest) := by
    simpa [sourceRest, reductionSeq_associator_source_in_Theory2, wrsc1, c2, c1]
      using
        (Theory3.symm K
          (Theory3.whiskerLeftTrans K α (Theory2.symm K c2) wrsc1))
  have hS3 :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1)))
        (Theory2.trans K
          (Theory2.whiskerLeft K α sourceRest)
          (Theory2.trans K (Theory2.symm K A2c) wrsA1)) := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          αwrsc1
          (Theory2.trans K (Theory2.symm K A2c) wrsA1)))
      (Theory3.transCongrLeft K hCombineSrc
        (Theory2.trans K (Theory2.symm K A2c) wrsA1))
  simpa [reductionSeq_associator_source_in_Theory2, c1s, c2s, sourceRest, wrsc1,
    αwrsc1, wrsA1, A1, A2, A2c, α, β, γ, δ, βγs, c1, c2,
    reductionSeq_comp_in_Theory2, reductionSeq_in_Theory1, ReductionSeq.concat]
    using
      (Theory3.trans K hS0
        (Theory3.trans K hS1 (Theory3.trans K hS2 hS3)))

/-- Once the WLWR midpoint/right comparison is identified with the direct
pentagon whisker-front path for the tail composition shell, the forward
source-step head bridge follows immediately. -/
noncomputable def reductionSeq_associator_source_step_from_pentagonWhiskerFront_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hMidFront :
      let α := betaEtaStep_in_Theory1 K L M s
      let η := reductionSeq_comp_in_Theory2 K rest q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
            (α ρ) (γ ρ) (δ ρ))) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.step s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStep_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStep_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStep_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStep_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  have hWLWR :
      Theory3 K
        (Theory2.whiskerRight K
          (Theory2.whiskerLeft K α η)
          δ)
        (Theory2.trans K
          (Theory2.associator K
            α
            (Theory1.comp K
              (reductionSeq_in_Theory1 K rest)
              (reductionSeq_in_Theory1 K q))
            δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K
              (Theory2.associator K
                α
                (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q))
                δ)))) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightFromTriangleComparison K α η δ
        (Theory3.whiskerLeftWhiskerRightFromPentagonWhiskerFrontComparison
          K α η δ hMidFront))
  exact reductionSeq_associator_source_step_from_wlwr_in_Theory3 K s rest q r hWLWR

/-- Forward-step reduced triangle witness for the tail composition shell, assuming
the midpoint/front comparison against the direct pentagon whisker-front path. -/
noncomputable def reductionSeq_comp_triangle_target_step_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hMidFront :
      let α := betaEtaStep_in_Theory1 K L M s
      let η := reductionSeq_comp_in_Theory2 K rest q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
            (α ρ) (γ ρ) (δ ρ))) :
    let α := betaEtaStep_in_Theory1 K L M s
    let β := Theory1.comp K
      (reductionSeq_in_Theory1 K rest)
      (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
    let η := reductionSeq_comp_in_Theory2 K rest q
    let δ := reductionSeq_in_Theory1 K r
    Theory3 K
      (fun ρ =>
        K.toReflexiveKanComplex.toKanComplex.trianglePath2
          (K.toReflexiveKanComplex.toKanComplex.associatorPath2
            (α ρ) (β ρ) (δ ρ)).toTriangle
          (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ) (η ρ))
            (δ ρ)).toTriangle)
      (fun ρ =>
        K.toReflexiveKanComplex.toKanComplex.transPath2
          (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
            (α ρ)
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (η ρ) (δ ρ)))
          (K.toReflexiveKanComplex.toKanComplex.symmPath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (γ ρ) (δ ρ)))) := by
  let α := betaEtaStep_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  simpa [α, η, δ] using
    (Theory3.whiskerLeftWhiskerRightFromPentagonWhiskerFrontComparison K α η δ
      hMidFront)

/-- Once the specialized reduced triangle comparison is available for the tail
composition shell, the forward source-step head bridge follows immediately. -/
noncomputable def reductionSeq_associator_source_step_from_triangle_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hTri :
      let α := betaEtaStep_in_Theory1 K L M s
      let β := Theory1.comp K
        (reductionSeq_in_Theory1 K rest)
        (reductionSeq_in_Theory1 K q)
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let η := reductionSeq_comp_in_Theory2 K rest q
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ)
              (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η ρ) (δ ρ)))
            (K.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ)))) ) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.step s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStep_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStep_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStep_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStep_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  have hWLWR :
      Theory3 K
        (Theory2.whiskerRight K
          (Theory2.whiskerLeft K α η)
          δ)
        (Theory2.trans K
          (Theory2.associator K
            α
            (Theory1.comp K
              (reductionSeq_in_Theory1 K rest)
              (reductionSeq_in_Theory1 K q))
            δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K
              (Theory2.associator K
                α
                (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q))
                δ)))) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightFromTriangleComparison K α η δ hTri)
  simpa [α, η, δ] using
    reductionSeq_associator_source_step_from_wlwr_in_Theory3 K s rest q r hWLWR

/-- Once the reduced WLWR right-half comparison is available for the tail
composition shell, the forward source-step head bridge follows immediately. -/
noncomputable def reductionSeq_associator_source_step_from_rightComparison_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hRight :
      let α := betaEtaStep_in_Theory1 K L M s
      let η := reductionSeq_comp_in_Theory2 K rest q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.symmPath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (γ ρ) (δ ρ)))) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.step s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStep_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStep_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStep_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStep_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  have hMidFront :
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
            (α ρ)
            (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q) ρ)
            (δ ρ)) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightPentagonWhiskerFrontComparisonFromTriangleComparison
        K α η δ hRight)
  have hTri :
      let β := Theory1.comp K
        (reductionSeq_in_Theory1 K rest)
        (reductionSeq_in_Theory1 K q)
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ)
              (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η ρ) (δ ρ)))
            (K.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ)))) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightFromPentagonWhiskerFrontComparison
        K α η δ hMidFront)
  simpa [α, η, δ] using
    reductionSeq_associator_source_step_from_triangle_in_Theory3 K s rest q r hTri

/-- Inverse-step analogue of
`reductionSeq_associator_source_step_from_wlwr_in_Theory3`.

As in the forward case, all source-side bookkeeping is generic once the
special `whiskerLeftWhiskerRight` comparison for the tail composition shell is
available. -/
noncomputable def reductionSeq_associator_source_stepInv_from_wlwr_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hWLWR :
      Theory3 K
        (Theory2.whiskerRight K
          (Theory2.whiskerLeft K (betaEtaStepInv_in_Theory1 K L M s)
            (reductionSeq_comp_in_Theory2 K rest q))
          (reductionSeq_in_Theory1 K r))
        (Theory2.trans K
          (Theory2.associator K
            (betaEtaStepInv_in_Theory1 K L M s)
            (Theory1.comp K
              (reductionSeq_in_Theory1 K rest)
              (reductionSeq_in_Theory1 K q))
            (reductionSeq_in_Theory1 K r))
          (Theory2.trans K
            (Theory2.whiskerLeft K
              (betaEtaStepInv_in_Theory1 K L M s)
              (Theory2.whiskerRight K
                (reductionSeq_comp_in_Theory2 K rest q)
                (reductionSeq_in_Theory1 K r)))
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStepInv_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q))
                (reductionSeq_in_Theory1 K r)))))) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.stepInv s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStepInv_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStepInv_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStepInv_in_Theory1 K L M s
  let β := reductionSeq_in_Theory1 K rest
  let γ := reductionSeq_in_Theory1 K q
  let δ := reductionSeq_in_Theory1 K r
  let βγs := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
  let c1 := reductionSeq_comp_in_Theory2 K rest q
  let c2 := reductionSeq_comp_in_Theory2 K (ReductionSeq.concat rest q) r
  let c1s := reductionSeq_comp_in_Theory2 K (ReductionSeq.stepInv s rest) q
  let c2s := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.stepInv s rest) q) r
  let A1 := Theory2.associator K α β γ
  let A2 := Theory2.associator K α βγs δ
  let A2c := Theory2.associator K α (Theory1.comp K β γ) δ
  let sourceRest := reductionSeq_associator_source_in_Theory2 K rest q r
  let wrsc1 := Theory2.whiskerRight K (Theory2.symm K c1) δ
  let αwrsc1 := Theory2.whiskerLeft K α wrsc1
  let wrsA1 := Theory2.whiskerRight K (Theory2.symm K A1) δ
  have hSymmC2s :
      Theory3 K
        (Theory2.symm K c2s)
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          (Theory2.symm K A2)) := by
    exact Theory3.trans K
      (by
        simpa [c2s, A2, c2, α, βγs, δ, reductionSeq_comp_in_Theory2,
          ReductionSeq.concat, reductionSeq_in_Theory1] using
          (Theory3.symmTrans K A2 (Theory2.whiskerLeft K α c2)))
      (Theory3.transCongrLeft K
        (Theory3.invWhiskerLeft K α c2)
        (Theory2.symm K A2))
  have hWLWR' :
      Theory3 K
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)
        (Theory2.trans K A2c
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
            (Theory2.symm K A2))) := by
    simpa [A2c, A2, α, β, γ, δ, c1, reductionSeq_in_Theory1] using hWLWR
  have hWrsC1_left :
      Theory3 K
        (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
        (Theory2.trans K A2
          (Theory2.trans K αwrsc1 (Theory2.symm K A2c))) := by
    have hSymm0 :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
          (Theory2.symm K
            (Theory2.trans K A2c
              (Theory2.trans K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
                (Theory2.symm K A2)))) :=
      Theory3.symmCongr K hWLWR'
    have hSymm1 :
        Theory3 K
          (Theory2.symm K
            (Theory2.trans K A2c
              (Theory2.trans K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
                (Theory2.symm K A2))))
          (Theory2.trans K
            (Theory2.symm K
              (Theory2.trans K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
                (Theory2.symm K A2)))
            (Theory2.symm K A2c)) :=
      Theory3.symmTrans K A2c
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
          (Theory2.symm K A2))
    have hSymm2 :
        Theory3 K
          (Theory2.symm K
            (Theory2.trans K
              (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
              (Theory2.symm K A2)))
          (Theory2.trans K
            (Theory2.symm K (Theory2.symm K A2))
            (Theory2.symm K
              (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))) :=
      Theory3.symmTrans K
        (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ))
        (Theory2.symm K A2)
    have hA2ss :
        Theory3 K
          (Theory2.symm K (Theory2.symm K A2))
          A2 :=
      Theory3.symmSymm K A2
    have hLeftSymm :
        Theory3 K
          (Theory2.symm K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
          (Theory2.whiskerLeft K α
            (Theory2.symm K (Theory2.whiskerRight K c1 δ))) :=
      Theory3.invWhiskerLeft K α (Theory2.whiskerRight K c1 δ)
    have hRightSymm :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K c1 δ))
          wrsc1 :=
      Theory3.invWhiskerRight K c1 δ
    have hInner :
        Theory3 K
          (Theory2.trans K
            (Theory2.symm K
              (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
            (Theory2.symm K A2c))
          (Theory2.trans K αwrsc1 (Theory2.symm K A2c)) := by
      exact Theory3.trans K
        (Theory3.transCongrLeft K hLeftSymm (Theory2.symm K A2c))
        (Theory3.transCongrLeft K
          (Theory3.whiskerLeftCongr K α hRightSymm)
          (Theory2.symm K A2c))
    exact Theory3.trans K hSymm0
      (Theory3.trans K hSymm1
        (Theory3.trans K
          (Theory3.transCongrLeft K hSymm2 (Theory2.symm K A2c))
          (Theory3.trans K
            (Theory3.transAssoc K
              (Theory2.symm K (Theory2.symm K A2))
              (Theory2.symm K
                (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
              (Theory2.symm K A2c))
            (Theory3.trans K
              (Theory3.transCongrLeft K hA2ss
                (Theory2.trans K
                  (Theory2.symm K
                    (Theory2.whiskerLeft K α (Theory2.whiskerRight K c1 δ)))
                  (Theory2.symm K A2c)))
              (Theory3.transCongrRight K A2 hInner)))))
  have hWrsC1 :
      Theory3 K
        (Theory2.whiskerRight K (Theory2.symm K c1s) δ)
        (Theory2.trans K A2
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))) := by
    have h0 :
        Theory3 K
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ)
          (Theory2.symm K (Theory2.whiskerRight K c1s δ)) :=
      Theory3.whiskerRightSymm K c1s δ
    have h1 :
        Theory3 K
          (Theory2.whiskerRight K c1s δ)
          (Theory2.trans K
            (Theory2.whiskerRight K A1 δ)
            (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)) := by
      simpa [c1s, A1, c1, α, β, γ, reductionSeq_comp_in_Theory2,
        reductionSeq_in_Theory1] using!
        (Theory3.whiskerRightTrans K A1 (Theory2.whiskerLeft K α c1) δ)
    have h2 :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K c1s δ))
          (Theory2.symm K
            (Theory2.trans K
              (Theory2.whiskerRight K A1 δ)
              (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))) :=
      Theory3.symmCongr K h1
    have h3 :
        Theory3 K
          (Theory2.symm K
            (Theory2.trans K
              (Theory2.whiskerRight K A1 δ)
              (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)))
          (Theory2.trans K
            (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ))) :=
      Theory3.symmTrans K
        (Theory2.whiskerRight K A1 δ)
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ)
    have h4 :
        Theory3 K
          (Theory2.trans K
            (Theory2.symm K (Theory2.whiskerRight K (Theory2.whiskerLeft K α c1) δ))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ)))
          (Theory2.trans K
            (Theory2.trans K A2
              (Theory2.trans K αwrsc1 (Theory2.symm K A2c)))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ))) :=
      Theory3.transCongrLeft K hWrsC1_left
        (Theory2.symm K (Theory2.whiskerRight K A1 δ))
    have h5 :
        Theory3 K
          (Theory2.trans K
            (Theory2.trans K A2
              (Theory2.trans K αwrsc1 (Theory2.symm K A2c)))
            (Theory2.symm K (Theory2.whiskerRight K A1 δ)))
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c)
                (Theory2.symm K (Theory2.whiskerRight K A1 δ))))) := by
      exact Theory3.trans K
        (Theory3.transAssoc K A2
          (Theory2.trans K αwrsc1 (Theory2.symm K A2c))
          (Theory2.symm K (Theory2.whiskerRight K A1 δ)))
        (Theory3.transCongrRight K A2
          (Theory3.transAssoc K αwrsc1 (Theory2.symm K A2c)
            (Theory2.symm K (Theory2.whiskerRight K A1 δ))))
    have h6 :
        Theory3 K
          (Theory2.symm K (Theory2.whiskerRight K A1 δ))
          wrsA1 :=
      Theory3.invWhiskerRight K A1 δ
    exact Theory3.trans K h0
      (Theory3.trans K h2
        (Theory3.trans K h3
          (Theory3.trans K h4
            (Theory3.trans K h5
              (Theory3.transCongrRight K A2
                (Theory3.transCongrRight K αwrsc1
                  (Theory3.transCongrRight K (Theory2.symm K A2c) h6)))))))
  have hS0 :
      Theory3 K
        (Theory2.trans K (Theory2.symm K c2s)
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ))
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ)) :=
    Theory3.transCongrLeft K hSymmC2s
      (Theory2.whiskerRight K (Theory2.symm K c1s) δ)
  have hS1 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.whiskerRight K (Theory2.symm K c1s) δ))
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c) wrsA1)))) :=
    Theory3.transCongrRight K
      (Theory2.trans K
        (Theory2.whiskerLeft K α (Theory2.symm K c2))
        (Theory2.symm K A2))
      hWrsC1
  have hCancelA2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.symm K A2)
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
        (Theory2.trans K αwrsc1
          (Theory2.trans K (Theory2.symm K A2c) wrsA1)) := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K (Theory2.symm K A2) A2
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
      (Theory3.trans K
        (Theory3.transCongrLeft K (Theory3.transLeftCancel K A2)
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1)))
        (Theory3.transReflLeft K
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
  have hS2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.symm K c2))
            (Theory2.symm K A2))
          (Theory2.trans K A2
            (Theory2.trans K αwrsc1
              (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))) := by
    exact Theory3.trans K
      (Theory3.transAssoc K
        (Theory2.whiskerLeft K α (Theory2.symm K c2))
        (Theory2.symm K A2)
        (Theory2.trans K A2
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1))))
      (Theory3.transCongrRight K
        (Theory2.whiskerLeft K α (Theory2.symm K c2))
        hCancelA2)
  have hCombineSrc :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          αwrsc1)
        (Theory2.whiskerLeft K α sourceRest) := by
    simpa [sourceRest, reductionSeq_associator_source_in_Theory2, wrsc1, c2, c1]
      using
        (Theory3.symm K
          (Theory3.whiskerLeftTrans K α (Theory2.symm K c2) wrsc1))
  have hS3 :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          (Theory2.trans K αwrsc1
            (Theory2.trans K (Theory2.symm K A2c) wrsA1)))
        (Theory2.trans K
          (Theory2.whiskerLeft K α sourceRest)
          (Theory2.trans K (Theory2.symm K A2c) wrsA1)) := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K
          (Theory2.whiskerLeft K α (Theory2.symm K c2))
          αwrsc1
          (Theory2.trans K (Theory2.symm K A2c) wrsA1)))
      (Theory3.transCongrLeft K hCombineSrc
        (Theory2.trans K (Theory2.symm K A2c) wrsA1))
  simpa [reductionSeq_associator_source_in_Theory2, c1s, c2s, sourceRest, wrsc1,
    αwrsc1, wrsA1, A1, A2, A2c, α, β, γ, δ, βγs, c1, c2,
    reductionSeq_comp_in_Theory2, reductionSeq_in_Theory1, ReductionSeq.concat]
    using
      (Theory3.trans K hS0
        (Theory3.trans K hS1 (Theory3.trans K hS2 hS3)))

/-- Inverse-step analogue of
`reductionSeq_associator_source_step_from_pentagonWhiskerFront_in_Theory3`. -/
noncomputable def reductionSeq_associator_source_stepInv_from_pentagonWhiskerFront_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hMidFront :
      let α := betaEtaStepInv_in_Theory1 K L M s
      let η := reductionSeq_comp_in_Theory2 K rest q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
            (α ρ) (γ ρ) (δ ρ))) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.stepInv s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStepInv_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStepInv_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStepInv_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  have hWLWR :
      Theory3 K
        (Theory2.whiskerRight K
          (Theory2.whiskerLeft K α η)
          δ)
        (Theory2.trans K
          (Theory2.associator K
            α
            (Theory1.comp K
              (reductionSeq_in_Theory1 K rest)
              (reductionSeq_in_Theory1 K q))
            δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K
              (Theory2.associator K
                α
                (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q))
                δ)))) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightFromTriangleComparison K α η δ
        (Theory3.whiskerLeftWhiskerRightFromPentagonWhiskerFrontComparison
          K α η δ hMidFront))
  exact reductionSeq_associator_source_stepInv_from_wlwr_in_Theory3 K s rest q r hWLWR

/-- Inverse-step reduced triangle witness for the tail composition shell,
assuming the midpoint/front comparison against the direct pentagon
whisker-front path. -/
noncomputable def reductionSeq_comp_triangle_target_stepInv_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hMidFront :
      let α := betaEtaStepInv_in_Theory1 K L M s
      let η := reductionSeq_comp_in_Theory2 K rest q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
            (α ρ) (γ ρ) (δ ρ))) :
    let α := betaEtaStepInv_in_Theory1 K L M s
    let β := Theory1.comp K
      (reductionSeq_in_Theory1 K rest)
      (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
    let η := reductionSeq_comp_in_Theory2 K rest q
    let δ := reductionSeq_in_Theory1 K r
    Theory3 K
      (fun ρ =>
        K.toReflexiveKanComplex.toKanComplex.trianglePath2
          (K.toReflexiveKanComplex.toKanComplex.associatorPath2
            (α ρ) (β ρ) (δ ρ)).toTriangle
          (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ) (η ρ))
            (δ ρ)).toTriangle)
      (fun ρ =>
        K.toReflexiveKanComplex.toKanComplex.transPath2
          (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
            (α ρ)
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (η ρ) (δ ρ)))
          (K.toReflexiveKanComplex.toKanComplex.symmPath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (γ ρ) (δ ρ)))) := by
  let α := betaEtaStepInv_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  simpa [α, η, δ] using
    (Theory3.whiskerLeftWhiskerRightFromPentagonWhiskerFrontComparison K α η δ
      hMidFront)

/-- Inverse-step analogue of
`reductionSeq_associator_source_step_from_triangle_in_Theory3`. -/
noncomputable def reductionSeq_associator_source_stepInv_from_triangle_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hTri :
      let α := betaEtaStepInv_in_Theory1 K L M s
      let β := Theory1.comp K
        (reductionSeq_in_Theory1 K rest)
        (reductionSeq_in_Theory1 K q)
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let η := reductionSeq_comp_in_Theory2 K rest q
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ)
              (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η ρ) (δ ρ)))
            (K.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ)))) ) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.stepInv s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStepInv_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStepInv_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStepInv_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  have hWLWR :
      Theory3 K
        (Theory2.whiskerRight K
          (Theory2.whiskerLeft K α η)
          δ)
        (Theory2.trans K
          (Theory2.associator K
            α
            (Theory1.comp K
              (reductionSeq_in_Theory1 K rest)
              (reductionSeq_in_Theory1 K q))
            δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K
              (Theory2.associator K
                α
                (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q))
                δ)))) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightFromTriangleComparison K α η δ hTri)
  simpa [α, η, δ] using
    reductionSeq_associator_source_stepInv_from_wlwr_in_Theory3 K s rest q r hWLWR

/-- Once the reduced WLWR right-half comparison is available for the tail
composition shell, the inverse source-step head bridge follows immediately. -/
noncomputable def reductionSeq_associator_source_stepInv_from_rightComparison_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hRight :
      let α := betaEtaStepInv_in_Theory1 K L M s
      let η := reductionSeq_comp_in_Theory2 K rest q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.symmPath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (γ ρ) (δ ρ)))) :
    Theory3 K
      (reductionSeq_associator_source_in_Theory2 K
        (ReductionSeq.stepInv s rest) q r)
      (Theory2.trans K
        (Theory2.whiskerLeft K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_associator_source_in_Theory2 K rest q r))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.associator K
              (betaEtaStepInv_in_Theory1 K L M s)
              (Theory1.comp K
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q))
              (reductionSeq_in_Theory1 K r)))
          (Theory2.whiskerRight K
            (Theory2.symm K
              (Theory2.associator K
                (betaEtaStepInv_in_Theory1 K L M s)
                (reductionSeq_in_Theory1 K rest)
                (reductionSeq_in_Theory1 K q)))
            (reductionSeq_in_Theory1 K r)))) := by
  let α := betaEtaStepInv_in_Theory1 K L M s
  let η := reductionSeq_comp_in_Theory2 K rest q
  let δ := reductionSeq_in_Theory1 K r
  have hMidFront :
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
            (α ρ)
            (reductionSeq_in_Theory1 K (ReductionSeq.concat rest q) ρ)
            (δ ρ)) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightPentagonWhiskerFrontComparisonFromTriangleComparison
        K α η δ hRight)
  have hTri :
      let β := Theory1.comp K
        (reductionSeq_in_Theory1 K rest)
        (reductionSeq_in_Theory1 K q)
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat rest q)
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ)
              (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η ρ) (δ ρ)))
            (K.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ)))) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightFromPentagonWhiskerFrontComparison
        K α η δ hMidFront)
  simpa [α, η, δ] using
    reductionSeq_associator_source_stepInv_from_triangle_in_Theory3 K s rest q r hTri

/-- Target-side normalization for the structural associator shell when the left
explicit path begins with a forward βη step. This isolates the right half of
the step-head bridge: the stepped target leg already reduces to the semantic
associator followed by the left whisker of the tail target leg. -/
noncomputable def reductionSeq_associator_target_step_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q) :
    Theory3 K
      (reductionSeq_associator_target_in_Theory2 K
        (ReductionSeq.step s rest) q r)
      (Theory2.trans K
        (Theory2.associator K
          (betaEtaStep_in_Theory1 K L M s)
          (reductionSeq_in_Theory1 K rest)
          (Theory1.comp K
            (reductionSeq_in_Theory1 K q)
            (reductionSeq_in_Theory1 K r)))
        (Theory2.whiskerLeft K
          (betaEtaStep_in_Theory1 K L M s)
          (reductionSeq_associator_target_in_Theory2 K rest q r))) := by
  let α := betaEtaStep_in_Theory1 K L M s
  let β := reductionSeq_in_Theory1 K rest
  let γ := reductionSeq_in_Theory1 K q
  let δ := reductionSeq_in_Theory1 K r
  let d := reductionSeq_comp_in_Theory2 K q r
  let e := reductionSeq_comp_in_Theory2 K rest (ReductionSeq.concat q r)
  let A3 := Theory2.associator K α β (Theory1.comp K γ δ)
  let A4 := Theory2.associator K α β (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))
  let W := Theory2.whiskerLeft K α (Theory2.whiskerLeft K β d)
  let αe := Theory2.whiskerLeft K α e
  let targetRest := reductionSeq_associator_target_in_Theory2 K rest q r
  let X := Theory2.whiskerLeft K (Theory1.comp K α β) d
  let eStep := reductionSeq_comp_in_Theory2 K (ReductionSeq.step s rest) (ReductionSeq.concat q r)
  have hWhisk :
      Theory3 K X
        (Theory2.trans K A3
          (Theory2.trans K W (Theory2.symm K A4))) := by
    simpa [X, A3, A4, W, α, β, γ, δ, d] using
      (Theory3.whiskerLeftComp K α β d)
  have hE :
      Theory3 K eStep
        (Theory2.trans K A4 αe) := by
    simpa [eStep, A4, α, β, e, αe, reductionSeq_comp_in_Theory2, ReductionSeq.concat,
      reductionSeq_in_Theory1] using
      (Theory3.refl K eStep)
  have h0 :
      Theory3 K
        (Theory2.trans K X eStep)
        (Theory2.trans K X (Theory2.trans K A4 αe)) :=
    Theory3.transCongrRight K X hE
  have h1 :
      Theory3 K
        (Theory2.trans K X (Theory2.trans K A4 αe))
        (Theory2.trans K
          (Theory2.trans K A3 (Theory2.trans K W (Theory2.symm K A4)))
          (Theory2.trans K A4 αe)) :=
    Theory3.transCongrLeft K hWhisk (Theory2.trans K A4 αe)
  have hCancelA4 :
      Theory3 K
        (Theory2.trans K (Theory2.symm K A4) (Theory2.trans K A4 αe))
        αe := by
    exact Theory3.trans K
      (Theory3.symm K (Theory3.transAssoc K (Theory2.symm K A4) A4 αe))
      (Theory3.trans K
        (Theory3.transCongrLeft K (Theory3.transLeftCancel K A4) αe)
        (Theory3.transReflLeft K αe))
  have h2_inner :
      Theory3 K
        (Theory2.trans K (Theory2.trans K W (Theory2.symm K A4)) (Theory2.trans K A4 αe))
        (Theory2.trans K W αe) := by
    exact Theory3.trans K
      (Theory3.transAssoc K W (Theory2.symm K A4) (Theory2.trans K A4 αe))
      (Theory3.transCongrRight K W hCancelA4)
  have h2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K A3 (Theory2.trans K W (Theory2.symm K A4)))
          (Theory2.trans K A4 αe))
        (Theory2.trans K A3 (Theory2.trans K W αe)) := by
    exact Theory3.trans K
      (Theory3.transAssoc K A3 (Theory2.trans K W (Theory2.symm K A4)) (Theory2.trans K A4 αe))
      (Theory3.transCongrRight K A3 h2_inner)
  have hRestWhisk :
      Theory3 K
        (Theory2.trans K W αe)
        (Theory2.whiskerLeft K α targetRest) := by
    simpa [W, αe, targetRest, reductionSeq_associator_target_in_Theory2, d, e] using
      (Theory3.symm K (Theory3.whiskerLeftTrans K α (Theory2.whiskerLeft K β d) e))
  have h3 :
      Theory3 K
        (Theory2.trans K A3 (Theory2.trans K W αe))
        (Theory2.trans K A3 (Theory2.whiskerLeft K α targetRest)) :=
    Theory3.transCongrRight K A3 hRestWhisk
  simpa [reductionSeq_associator_target_in_Theory2, X, targetRest, eStep, d, e, A3, A4, W, αe,
    α, β, γ, δ, reductionSeq_comp_in_Theory2, ReductionSeq.concat, reductionSeq_in_Theory1] using
    (Theory3.trans K h0 (Theory3.trans K h1 (Theory3.trans K h2 h3)))

noncomputable def reductionSeq_associator_target_stepInv_aux_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q) :
    Theory3 K
      (reductionSeq_associator_target_in_Theory2 K
        (ReductionSeq.stepInv s rest) q r)
      (Theory2.trans K
        (Theory2.associator K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_in_Theory1 K rest)
          (Theory1.comp K
            (reductionSeq_in_Theory1 K q)
            (reductionSeq_in_Theory1 K r)))
        (Theory2.whiskerLeft K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_associator_target_in_Theory2 K rest q r))) := by
  let α := betaEtaStepInv_in_Theory1 K L M s
  let β := reductionSeq_in_Theory1 K rest
  let γ := reductionSeq_in_Theory1 K q
  let δ := reductionSeq_in_Theory1 K r
  let d := reductionSeq_comp_in_Theory2 K q r
  let e := reductionSeq_comp_in_Theory2 K rest (ReductionSeq.concat q r)
  let A3 := Theory2.associator K α β (Theory1.comp K γ δ)
  let A4 := Theory2.associator K α β (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))
  let W := Theory2.whiskerLeft K α (Theory2.whiskerLeft K β d)
  let αe := Theory2.whiskerLeft K α e
  let targetRest := reductionSeq_associator_target_in_Theory2 K rest q r
  let X := Theory2.whiskerLeft K (Theory1.comp K α β) d
  let eStep := reductionSeq_comp_in_Theory2 K (ReductionSeq.stepInv s rest) (ReductionSeq.concat q r)
  have hWhisk :
      Theory3 K X
        (Theory2.trans K A3
          (Theory2.trans K W (Theory2.symm K A4))) := by
    simpa [X, A3, A4, W, α, β, γ, δ, d] using
      (Theory3.whiskerLeftComp K α β d)
  have hE :
      Theory3 K eStep
        (Theory2.trans K A4 αe) := by
    simpa [eStep, A4, α, β, e, αe, reductionSeq_comp_in_Theory2, ReductionSeq.concat,
      reductionSeq_in_Theory1] using
      (Theory3.refl K eStep)
  have h0 :
      Theory3 K
        (Theory2.trans K X eStep)
        (Theory2.trans K X (Theory2.trans K A4 αe)) :=
    Theory3.transCongrRight K X hE
  have h1 :
      Theory3 K
        (Theory2.trans K X (Theory2.trans K A4 αe))
        (Theory2.trans K
          (Theory2.trans K A3 (Theory2.trans K W (Theory2.symm K A4)))
          (Theory2.trans K A4 αe)) :=
    Theory3.transCongrLeft K hWhisk (Theory2.trans K A4 αe)
  have hCancelA4 :
      Theory3 K
        (Theory2.trans K (Theory2.symm K A4) (Theory2.trans K A4 αe))
        αe := by
    exact Theory3.trans K
      (Theory3.symm K (Theory3.transAssoc K (Theory2.symm K A4) A4 αe))
      (Theory3.trans K
        (Theory3.transCongrLeft K (Theory3.transLeftCancel K A4) αe)
        (Theory3.transReflLeft K αe))
  have h2_inner :
      Theory3 K
        (Theory2.trans K (Theory2.trans K W (Theory2.symm K A4)) (Theory2.trans K A4 αe))
        (Theory2.trans K W αe) := by
    exact Theory3.trans K
      (Theory3.transAssoc K W (Theory2.symm K A4) (Theory2.trans K A4 αe))
      (Theory3.transCongrRight K W hCancelA4)
  have h2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K A3 (Theory2.trans K W (Theory2.symm K A4)))
          (Theory2.trans K A4 αe))
        (Theory2.trans K A3 (Theory2.trans K W αe)) := by
    exact Theory3.trans K
      (Theory3.transAssoc K A3 (Theory2.trans K W (Theory2.symm K A4)) (Theory2.trans K A4 αe))
      (Theory3.transCongrRight K A3 h2_inner)
  have hRestWhisk :
      Theory3 K
        (Theory2.trans K W αe)
        (Theory2.whiskerLeft K α targetRest) := by
    simpa [W, αe, targetRest, reductionSeq_associator_target_in_Theory2, d, e] using
      (Theory3.symm K (Theory3.whiskerLeftTrans K α (Theory2.whiskerLeft K β d) e))
  have h3 :
      Theory3 K
        (Theory2.trans K A3 (Theory2.trans K W αe))
        (Theory2.trans K A3 (Theory2.whiskerLeft K α targetRest)) :=
    Theory3.transCongrRight K A3 hRestWhisk
  simpa [reductionSeq_associator_target_in_Theory2, X, targetRest, eStep, d, e, A3, A4, W, αe,
    α, β, γ, δ, reductionSeq_comp_in_Theory2, ReductionSeq.concat, reductionSeq_in_Theory1] using
    (Theory3.trans K h0 (Theory3.trans K h1 (Theory3.trans K h2 h3)))

/-- Coherent-model middle contraction for the inverse associator step-head
bridge. -/
noncomputable def reductionSeq_associator_middle_stepInv_in_Theory3
    (K : CoherentExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q) :
    Theory3 K.toExtensionalKanComplex
      (Theory2.trans K.toExtensionalKanComplex
        (Theory2.trans K.toExtensionalKanComplex
          (Theory2.symm K.toExtensionalKanComplex
            (Theory2.associator K.toExtensionalKanComplex
              (betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s)
              (Theory1.comp K.toExtensionalKanComplex
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex q))
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)))
          (Theory2.whiskerRight K.toExtensionalKanComplex
            (Theory2.symm K.toExtensionalKanComplex
              (Theory2.associator K.toExtensionalKanComplex
                (betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s)
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)))
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)))
        (Theory2.trans K.toExtensionalKanComplex
          (reductionSeq_associator_in_Theory2 K.toExtensionalKanComplex
            (ReductionSeq.stepInv s rest) q r)
          (Theory2.associator K.toExtensionalKanComplex
            (betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s)
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
            (Theory1.comp K.toExtensionalKanComplex
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)))))
      (Theory2.whiskerLeft K.toExtensionalKanComplex
        (betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s)
        (reductionSeq_associator_in_Theory2 K.toExtensionalKanComplex
          rest q r)) := by
  let K0 := K.toExtensionalKanComplex
  let α := betaEtaStepInv_in_Theory1 K0 L M s
  let β := reductionSeq_in_Theory1 K0 rest
  let γ := reductionSeq_in_Theory1 K0 q
  let δ := reductionSeq_in_Theory1 K0 r
  let A1 := Theory2.associator K0 α β γ
  let A2c := Theory2.associator K0 α (Theory1.comp K0 β γ) δ
  let A3 := Theory2.associator K0 α β (Theory1.comp K0 γ δ)
  let assocStep := reductionSeq_associator_in_Theory2 K0 (ReductionSeq.stepInv s rest) q r
  let assocRest := reductionSeq_associator_in_Theory2 K0 rest q r
  let wrA1 := Theory2.whiskerRight K0 A1 δ
  let αassocRest := Theory2.whiskerLeft K0 α assocRest
  have hPent :
      Theory3 K0
        (Theory2.trans K0 assocStep A3)
        (Theory2.trans K0
          (Theory2.trans K0 wrA1 A2c)
          αassocRest) := by
    simpa [assocStep, assocRest, A1, A2c, A3, wrA1, α, β, γ, δ, αassocRest,
      reductionSeq_associator_in_Theory2, reductionSeq_in_Theory1] using!
      (fun ρ => K.pentagonPath3 (α ρ) (β ρ) (γ ρ) (δ ρ))
  have hSymmWr :
      Theory3 K0
        (Theory2.whiskerRight K0 (Theory2.symm K0 A1) δ)
        (Theory2.symm K0 wrA1) :=
    Theory3.whiskerRightSymm K0 A1 δ
  have h0 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.whiskerRight K0 (Theory2.symm K0 A1) δ))
          (Theory2.trans K0 assocStep A3))
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.symm K0 wrA1))
          (Theory2.trans K0 assocStep A3)) :=
    Theory3.transCongrLeft K0
      (Theory3.transCongrRight K0 (Theory2.symm K0 A2c) hSymmWr)
      (Theory2.trans K0 assocStep A3)
  have h1 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.symm K0 wrA1))
          (Theory2.trans K0 assocStep A3))
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.symm K0 wrA1))
          (Theory2.trans K0
            (Theory2.trans K0 wrA1 A2c)
            αassocRest)) :=
    Theory3.transCongrRight K0
      (Theory2.trans K0 (Theory2.symm K0 A2c)
        (Theory2.symm K0 wrA1))
      hPent
  have h2a :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c) (Theory2.symm K0 wrA1))
          (Theory2.trans K0
            (Theory2.trans K0 wrA1 A2c)
            αassocRest))
        (Theory2.trans K0
          (Theory2.symm K0 A2c)
          (Theory2.trans K0
            (Theory2.symm K0 wrA1)
            (Theory2.trans K0
              (Theory2.trans K0 wrA1 A2c)
              αassocRest))) :=
    Theory3.transAssoc K0 (Theory2.symm K0 A2c) (Theory2.symm K0 wrA1)
      (Theory2.trans K0 (Theory2.trans K0 wrA1 A2c) αassocRest)
  have h2b_inner :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.symm K0 wrA1)
          (Theory2.trans K0
            (Theory2.trans K0 wrA1 A2c)
            αassocRest))
        (Theory2.trans K0 A2c αassocRest) := by
    exact Theory3.trans K0
      (Theory3.transCongrRight K0 (Theory2.symm K0 wrA1)
        (Theory3.transAssoc K0 wrA1 A2c αassocRest))
      (Theory3.trans K0
        (Theory3.symm K0
          (Theory3.transAssoc K0 (Theory2.symm K0 wrA1) wrA1
            (Theory2.trans K0 A2c αassocRest)))
        (Theory3.trans K0
          (Theory3.transCongrLeft K0 (Theory3.transLeftCancel K0 wrA1)
            (Theory2.trans K0 A2c αassocRest))
          (Theory3.transReflLeft K0 (Theory2.trans K0 A2c αassocRest))))
  have h2b :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.symm K0 A2c)
          (Theory2.trans K0
            (Theory2.symm K0 wrA1)
            (Theory2.trans K0
              (Theory2.trans K0 wrA1 A2c)
              αassocRest)))
        (Theory2.trans K0 (Theory2.symm K0 A2c)
          (Theory2.trans K0 A2c αassocRest)) :=
    Theory3.transCongrRight K0 (Theory2.symm K0 A2c) h2b_inner
  have h2c :
      Theory3 K0
        (Theory2.trans K0 (Theory2.symm K0 A2c)
          (Theory2.trans K0 A2c αassocRest))
        αassocRest := by
    exact Theory3.trans K0
      (Theory3.symm K0
        (Theory3.transAssoc K0 (Theory2.symm K0 A2c) A2c αassocRest))
      (Theory3.trans K0
        (Theory3.transCongrLeft K0 (Theory3.transLeftCancel K0 A2c)
          αassocRest)
        (Theory3.transReflLeft K0 αassocRest))
  exact Theory3.trans K0 h0
    (Theory3.trans K0 h1
      (Theory3.trans K0 h2a
        (Theory3.trans K0 h2b h2c)))

/-- Coherent-model inverse step-head bridge, assuming the specialized reduced
triangle comparison for the tail composition shell. -/
noncomputable def reductionSeq_comp_associator_stepInvHead_from_triangle_in_Theory3
    (K : CoherentExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hTri :
      let α := betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s
      let β := Theory1.comp K.toExtensionalKanComplex
        (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
        (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
      let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex
        (ReductionSeq.concat rest q)
      let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
      let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
      Theory3 K.toExtensionalKanComplex
        (fun ρ =>
          K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ)
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η ρ) (δ ρ)))
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ))))) :
    Theory3 K.toExtensionalKanComplex
      (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex
        (ReductionSeq.stepInv s rest) q r)
      (Theory2.whiskerLeft K.toExtensionalKanComplex
        (betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s)
        (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex
          rest q r)) := by
  let K0 := K.toExtensionalKanComplex
  let α := betaEtaStepInv_in_Theory1 K0 L M s
  let sourceRest := reductionSeq_associator_source_in_Theory2 K0 rest q r
  let assocRest := reductionSeq_associator_in_Theory2 K0 rest q r
  let targetRest := reductionSeq_associator_target_in_Theory2 K0 rest q r
  let shellRest := reductionSeq_associator_shell_in_Theory2 K0 rest q r
  let αsource := Theory2.whiskerLeft K0 α sourceRest
  let αassoc := Theory2.whiskerLeft K0 α assocRest
  let αtarget := Theory2.whiskerLeft K0 α targetRest
  let assocStep := reductionSeq_associator_in_Theory2 K0 (ReductionSeq.stepInv s rest) q r
  let targetStep := reductionSeq_associator_target_in_Theory2 K0 (ReductionSeq.stepInv s rest) q r
  let A2c := Theory2.associator K0 α
    (Theory1.comp K0 (reductionSeq_in_Theory1 K0 rest) (reductionSeq_in_Theory1 K0 q))
    (reductionSeq_in_Theory1 K0 r)
  let wrsA1 := Theory2.whiskerRight K0
    (Theory2.symm K0
      (Theory2.associator K0 α
        (reductionSeq_in_Theory1 K0 rest)
        (reductionSeq_in_Theory1 K0 q)))
    (reductionSeq_in_Theory1 K0 r)
  let middlePrefix := Theory2.trans K0 (Theory2.symm K0 A2c) wrsA1
  let A3 := Theory2.associator K0 α
    (reductionSeq_in_Theory1 K0 rest)
    (Theory1.comp K0 (reductionSeq_in_Theory1 K0 q) (reductionSeq_in_Theory1 K0 r))
  have hMid0 :
      Theory3 K0
        (Theory2.trans K0 assocStep targetStep)
        (Theory2.trans K0 assocStep (Theory2.trans K0 A3 αtarget)) :=
    Theory3.transCongrRight K0 assocStep
      (reductionSeq_associator_target_stepInv_aux_in_Theory3 K0 s rest q r)
  have hMid1 :
      Theory3 K0
        (Theory2.trans K0 assocStep (Theory2.trans K0 A3 αtarget))
        (Theory2.trans K0 (Theory2.trans K0 assocStep A3) αtarget) :=
    Theory3.symm K0 (Theory3.transAssoc K0 assocStep A3 αtarget)
  have hMid2 :
      Theory3 K0
        (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep))
        (Theory2.trans K0 middlePrefix
          (Theory2.trans K0 (Theory2.trans K0 assocStep A3) αtarget)) :=
    Theory3.transCongrRight K0 middlePrefix (Theory3.trans K0 hMid0 hMid1)
  have hMid3 :
      Theory3 K0
        (Theory2.trans K0 middlePrefix
          (Theory2.trans K0 (Theory2.trans K0 assocStep A3) αtarget))
        (Theory2.trans K0
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep A3))
          αtarget) :=
    Theory3.symm K0
      (Theory3.transAssoc K0 middlePrefix (Theory2.trans K0 assocStep A3) αtarget)
  have hMid4 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep A3))
          αtarget)
        (Theory2.trans K0 αassoc αtarget) :=
    Theory3.transCongrLeft K0
      (reductionSeq_associator_middle_stepInv_in_Theory3 K s rest q r)
      αtarget
  have hMid :
      Theory3 K0
        (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep))
        (Theory2.trans K0 αassoc αtarget) :=
    Theory3.trans K0 hMid2 (Theory3.trans K0 hMid3 hMid4)
  have h0 :
      Theory3 K0
        (reductionSeq_associator_shell_in_Theory2 K0 (ReductionSeq.stepInv s rest) q r)
        (Theory2.trans K0
          (Theory2.trans K0 αsource middlePrefix)
          (Theory2.trans K0 assocStep targetStep)) :=
    Theory3.transCongrLeft K0
      (reductionSeq_associator_source_stepInv_from_triangle_in_Theory3 K0 s rest q r hTri)
      (Theory2.trans K0 assocStep targetStep)
  have h1 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 αsource middlePrefix)
          (Theory2.trans K0 assocStep targetStep))
        (Theory2.trans K0 αsource
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep))) :=
    Theory3.transAssoc K0 αsource middlePrefix (Theory2.trans K0 assocStep targetStep)
  have h2 :
      Theory3 K0
        (Theory2.trans K0 αsource
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep)))
        (Theory2.trans K0 αsource (Theory2.trans K0 αassoc αtarget)) :=
    Theory3.transCongrRight K0 αsource hMid
  have h3 :
      Theory3 K0
        (Theory2.trans K0 αsource (Theory2.trans K0 αassoc αtarget))
        (Theory2.trans K0 αsource
          (Theory2.whiskerLeft K0 α (Theory2.trans K0 assocRest targetRest))) :=
    Theory3.transCongrRight K0 αsource
      (Theory3.symm K0 (Theory3.whiskerLeftTrans K0 α assocRest targetRest))
  have h4 :
      Theory3 K0
        (Theory2.trans K0 αsource
          (Theory2.whiskerLeft K0 α (Theory2.trans K0 assocRest targetRest)))
        (Theory2.whiskerLeft K0 α shellRest) :=
    Theory3.symm K0
      (Theory3.whiskerLeftTrans K0 α sourceRest
        (Theory2.trans K0 assocRest targetRest))
  exact Theory3.trans K0 h0
    (Theory3.trans K0 h1
      (Theory3.trans K0 h2
        (Theory3.trans K0 h3 h4)))

/-- Coherent-model middle contraction for the forward associator step-head
bridge. -/
noncomputable def reductionSeq_associator_middle_step_in_Theory3
    (K : CoherentExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q) :
    Theory3 K.toExtensionalKanComplex
      (Theory2.trans K.toExtensionalKanComplex
        (Theory2.trans K.toExtensionalKanComplex
          (Theory2.symm K.toExtensionalKanComplex
            (Theory2.associator K.toExtensionalKanComplex
              (betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s)
              (Theory1.comp K.toExtensionalKanComplex
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex q))
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)))
          (Theory2.whiskerRight K.toExtensionalKanComplex
            (Theory2.symm K.toExtensionalKanComplex
              (Theory2.associator K.toExtensionalKanComplex
                (betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s)
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
                (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)))
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)))
        (Theory2.trans K.toExtensionalKanComplex
          (reductionSeq_associator_in_Theory2 K.toExtensionalKanComplex
            (ReductionSeq.step s rest) q r)
          (Theory2.associator K.toExtensionalKanComplex
            (betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s)
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
            (Theory1.comp K.toExtensionalKanComplex
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)))))
      (Theory2.whiskerLeft K.toExtensionalKanComplex
        (betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s)
        (reductionSeq_associator_in_Theory2 K.toExtensionalKanComplex
          rest q r)) := by
  let K0 := K.toExtensionalKanComplex
  let α := betaEtaStep_in_Theory1 K0 L M s
  let β := reductionSeq_in_Theory1 K0 rest
  let γ := reductionSeq_in_Theory1 K0 q
  let δ := reductionSeq_in_Theory1 K0 r
  let A1 := Theory2.associator K0 α β γ
  let A2c := Theory2.associator K0 α (Theory1.comp K0 β γ) δ
  let A3 := Theory2.associator K0 α β (Theory1.comp K0 γ δ)
  let assocStep := reductionSeq_associator_in_Theory2 K0 (ReductionSeq.step s rest) q r
  let assocRest := reductionSeq_associator_in_Theory2 K0 rest q r
  let wrA1 := Theory2.whiskerRight K0 A1 δ
  let αassocRest := Theory2.whiskerLeft K0 α assocRest
  have hPent :
      Theory3 K0
        (Theory2.trans K0 assocStep A3)
        (Theory2.trans K0
          (Theory2.trans K0 wrA1 A2c)
          αassocRest) := by
    simpa [assocStep, assocRest, A1, A2c, A3, wrA1, α, β, γ, δ, αassocRest,
      reductionSeq_associator_in_Theory2, reductionSeq_in_Theory1] using!
      (fun ρ => K.pentagonPath3 (α ρ) (β ρ) (γ ρ) (δ ρ))
  have hSymmWr :
      Theory3 K0
        (Theory2.whiskerRight K0 (Theory2.symm K0 A1) δ)
        (Theory2.symm K0 wrA1) :=
    Theory3.whiskerRightSymm K0 A1 δ
  have h0 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.whiskerRight K0 (Theory2.symm K0 A1) δ))
          (Theory2.trans K0 assocStep A3))
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.symm K0 wrA1))
          (Theory2.trans K0 assocStep A3)) :=
    Theory3.transCongrLeft K0
      (Theory3.transCongrRight K0 (Theory2.symm K0 A2c) hSymmWr)
      (Theory2.trans K0 assocStep A3)
  have h1 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.symm K0 wrA1))
          (Theory2.trans K0 assocStep A3))
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c)
            (Theory2.symm K0 wrA1))
          (Theory2.trans K0
            (Theory2.trans K0 wrA1 A2c)
            αassocRest)) :=
    Theory3.transCongrRight K0
      (Theory2.trans K0 (Theory2.symm K0 A2c)
        (Theory2.symm K0 wrA1))
      hPent
  have h2a :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 (Theory2.symm K0 A2c) (Theory2.symm K0 wrA1))
          (Theory2.trans K0
            (Theory2.trans K0 wrA1 A2c)
            αassocRest))
        (Theory2.trans K0
          (Theory2.symm K0 A2c)
          (Theory2.trans K0
            (Theory2.symm K0 wrA1)
            (Theory2.trans K0
              (Theory2.trans K0 wrA1 A2c)
              αassocRest))) :=
    Theory3.transAssoc K0 (Theory2.symm K0 A2c) (Theory2.symm K0 wrA1)
      (Theory2.trans K0 (Theory2.trans K0 wrA1 A2c) αassocRest)
  have h2b_inner :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.symm K0 wrA1)
          (Theory2.trans K0
            (Theory2.trans K0 wrA1 A2c)
            αassocRest))
        (Theory2.trans K0 A2c αassocRest) := by
    exact Theory3.trans K0
      (Theory3.transCongrRight K0 (Theory2.symm K0 wrA1)
        (Theory3.transAssoc K0 wrA1 A2c αassocRest))
      (Theory3.trans K0
        (Theory3.symm K0
          (Theory3.transAssoc K0 (Theory2.symm K0 wrA1) wrA1
            (Theory2.trans K0 A2c αassocRest)))
        (Theory3.trans K0
          (Theory3.transCongrLeft K0 (Theory3.transLeftCancel K0 wrA1)
            (Theory2.trans K0 A2c αassocRest))
          (Theory3.transReflLeft K0 (Theory2.trans K0 A2c αassocRest))))
  have h2b :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.symm K0 A2c)
          (Theory2.trans K0
            (Theory2.symm K0 wrA1)
            (Theory2.trans K0
              (Theory2.trans K0 wrA1 A2c)
              αassocRest)))
        (Theory2.trans K0 (Theory2.symm K0 A2c)
          (Theory2.trans K0 A2c αassocRest)) :=
    Theory3.transCongrRight K0 (Theory2.symm K0 A2c) h2b_inner
  have h2c :
      Theory3 K0
        (Theory2.trans K0 (Theory2.symm K0 A2c)
          (Theory2.trans K0 A2c αassocRest))
        αassocRest := by
    exact Theory3.trans K0
      (Theory3.symm K0
        (Theory3.transAssoc K0 (Theory2.symm K0 A2c) A2c αassocRest))
      (Theory3.trans K0
        (Theory3.transCongrLeft K0 (Theory3.transLeftCancel K0 A2c)
          αassocRest)
        (Theory3.transReflLeft K0 αassocRest))
  exact Theory3.trans K0 h0
    (Theory3.trans K0 h1
      (Theory3.trans K0 h2a
        (Theory3.trans K0 h2b h2c)))

/-- Coherent-model forward step-head bridge, assuming the specialized reduced
triangle comparison for the tail composition shell. -/
noncomputable def reductionSeq_comp_associator_stepHead_from_triangle_in_Theory3
    (K : CoherentExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (hTri :
      let α := betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s
      let β := Theory1.comp K.toExtensionalKanComplex
        (reductionSeq_in_Theory1 K.toExtensionalKanComplex rest)
        (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
      let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex
        (ReductionSeq.concat rest q)
      let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
      let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
      Theory3 K.toExtensionalKanComplex
        (fun ρ =>
          K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.transPath2
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ)
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η ρ) (δ ρ)))
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ))))) :
    Theory3 K.toExtensionalKanComplex
      (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex
        (ReductionSeq.step s rest) q r)
      (Theory2.whiskerLeft K.toExtensionalKanComplex
        (betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s)
        (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex
          rest q r)) := by
  let K0 := K.toExtensionalKanComplex
  let α := betaEtaStep_in_Theory1 K0 L M s
  let sourceRest := reductionSeq_associator_source_in_Theory2 K0 rest q r
  let assocRest := reductionSeq_associator_in_Theory2 K0 rest q r
  let targetRest := reductionSeq_associator_target_in_Theory2 K0 rest q r
  let shellRest := reductionSeq_associator_shell_in_Theory2 K0 rest q r
  let αsource := Theory2.whiskerLeft K0 α sourceRest
  let αassoc := Theory2.whiskerLeft K0 α assocRest
  let αtarget := Theory2.whiskerLeft K0 α targetRest
  let assocStep := reductionSeq_associator_in_Theory2 K0 (ReductionSeq.step s rest) q r
  let targetStep := reductionSeq_associator_target_in_Theory2 K0 (ReductionSeq.step s rest) q r
  let A2c := Theory2.associator K0 α
    (Theory1.comp K0 (reductionSeq_in_Theory1 K0 rest) (reductionSeq_in_Theory1 K0 q))
    (reductionSeq_in_Theory1 K0 r)
  let wrsA1 := Theory2.whiskerRight K0
    (Theory2.symm K0
      (Theory2.associator K0 α
        (reductionSeq_in_Theory1 K0 rest)
        (reductionSeq_in_Theory1 K0 q)))
    (reductionSeq_in_Theory1 K0 r)
  let middlePrefix := Theory2.trans K0 (Theory2.symm K0 A2c) wrsA1
  let A3 := Theory2.associator K0 α
    (reductionSeq_in_Theory1 K0 rest)
    (Theory1.comp K0 (reductionSeq_in_Theory1 K0 q) (reductionSeq_in_Theory1 K0 r))
  have hMid0 :
      Theory3 K0
        (Theory2.trans K0 assocStep targetStep)
        (Theory2.trans K0 assocStep (Theory2.trans K0 A3 αtarget)) :=
    Theory3.transCongrRight K0 assocStep
      (reductionSeq_associator_target_step_in_Theory3 K0 s rest q r)
  have hMid1 :
      Theory3 K0
        (Theory2.trans K0 assocStep (Theory2.trans K0 A3 αtarget))
        (Theory2.trans K0 (Theory2.trans K0 assocStep A3) αtarget) :=
    Theory3.symm K0 (Theory3.transAssoc K0 assocStep A3 αtarget)
  have hMid2 :
      Theory3 K0
        (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep))
        (Theory2.trans K0 middlePrefix
          (Theory2.trans K0 (Theory2.trans K0 assocStep A3) αtarget)) :=
    Theory3.transCongrRight K0 middlePrefix (Theory3.trans K0 hMid0 hMid1)
  have hMid3 :
      Theory3 K0
        (Theory2.trans K0 middlePrefix
          (Theory2.trans K0 (Theory2.trans K0 assocStep A3) αtarget))
        (Theory2.trans K0
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep A3))
          αtarget) :=
    Theory3.symm K0
      (Theory3.transAssoc K0 middlePrefix (Theory2.trans K0 assocStep A3) αtarget)
  have hMid4 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep A3))
          αtarget)
        (Theory2.trans K0 αassoc αtarget) :=
    Theory3.transCongrLeft K0
      (reductionSeq_associator_middle_step_in_Theory3 K s rest q r)
      αtarget
  have hMid :
      Theory3 K0
        (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep))
        (Theory2.trans K0 αassoc αtarget) :=
    Theory3.trans K0 hMid2 (Theory3.trans K0 hMid3 hMid4)
  have h0 :
      Theory3 K0
        (reductionSeq_associator_shell_in_Theory2 K0 (ReductionSeq.step s rest) q r)
        (Theory2.trans K0
          (Theory2.trans K0 αsource middlePrefix)
          (Theory2.trans K0 assocStep targetStep)) :=
    Theory3.transCongrLeft K0
      (reductionSeq_associator_source_step_from_triangle_in_Theory3 K0 s rest q r hTri)
      (Theory2.trans K0 assocStep targetStep)
  have h1 :
      Theory3 K0
        (Theory2.trans K0
          (Theory2.trans K0 αsource middlePrefix)
          (Theory2.trans K0 assocStep targetStep))
        (Theory2.trans K0 αsource
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep))) :=
    Theory3.transAssoc K0 αsource middlePrefix (Theory2.trans K0 assocStep targetStep)
  have h2 :
      Theory3 K0
        (Theory2.trans K0 αsource
          (Theory2.trans K0 middlePrefix (Theory2.trans K0 assocStep targetStep)))
        (Theory2.trans K0 αsource (Theory2.trans K0 αassoc αtarget)) :=
    Theory3.transCongrRight K0 αsource hMid
  have h3 :
      Theory3 K0
        (Theory2.trans K0 αsource (Theory2.trans K0 αassoc αtarget))
        (Theory2.trans K0 αsource
          (Theory2.whiskerLeft K0 α (Theory2.trans K0 assocRest targetRest))) :=
    Theory3.transCongrRight K0 αsource
      (Theory3.symm K0 (Theory3.whiskerLeftTrans K0 α assocRest targetRest))
  have h4 :
      Theory3 K0
        (Theory2.trans K0 αsource
          (Theory2.whiskerLeft K0 α (Theory2.trans K0 assocRest targetRest)))
        (Theory2.whiskerLeft K0 α shellRest) :=
    Theory3.symm K0
      (Theory3.whiskerLeftTrans K0 α sourceRest
        (Theory2.trans K0 assocRest targetRest))
  exact Theory3.trans K0 h0
    (Theory3.trans K0 h1
      (Theory3.trans K0 h2
        (Theory3.trans K0 h3 h4)))

/-- Inverse-step analogue of `reductionSeq_associator_target_step_in_Theory3`. -/
noncomputable def reductionSeq_associator_target_stepInv_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q) :
    Theory3 K
      (reductionSeq_associator_target_in_Theory2 K
        (ReductionSeq.stepInv s rest) q r)
      (Theory2.trans K
        (Theory2.associator K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_in_Theory1 K rest)
          (Theory1.comp K
            (reductionSeq_in_Theory1 K q)
            (reductionSeq_in_Theory1 K r)))
        (Theory2.whiskerLeft K
          (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_associator_target_in_Theory2 K rest q r))) := by
  let α := betaEtaStepInv_in_Theory1 K L M s
  let β := reductionSeq_in_Theory1 K rest
  let γ := reductionSeq_in_Theory1 K q
  let δ := reductionSeq_in_Theory1 K r
  let d := reductionSeq_comp_in_Theory2 K q r
  let e := reductionSeq_comp_in_Theory2 K rest (ReductionSeq.concat q r)
  let A3 := Theory2.associator K α β (Theory1.comp K γ δ)
  let A4 := Theory2.associator K α β (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))
  let W := Theory2.whiskerLeft K α (Theory2.whiskerLeft K β d)
  let αe := Theory2.whiskerLeft K α e
  let targetRest := reductionSeq_associator_target_in_Theory2 K rest q r
  let X := Theory2.whiskerLeft K (Theory1.comp K α β) d
  let eStep := reductionSeq_comp_in_Theory2 K (ReductionSeq.stepInv s rest) (ReductionSeq.concat q r)
  have hWhisk :
      Theory3 K X
        (Theory2.trans K A3
          (Theory2.trans K W (Theory2.symm K A4))) := by
    simpa [X, A3, A4, W, α, β, γ, δ, d] using
      (Theory3.whiskerLeftComp K α β d)
  have hE :
      Theory3 K eStep
        (Theory2.trans K A4 αe) := by
    simpa [eStep, A4, α, β, e, αe, reductionSeq_comp_in_Theory2, ReductionSeq.concat,
      reductionSeq_in_Theory1] using
      (Theory3.refl K eStep)
  have h0 :
      Theory3 K
        (Theory2.trans K X eStep)
        (Theory2.trans K X (Theory2.trans K A4 αe)) :=
    Theory3.transCongrRight K X hE
  have h1 :
      Theory3 K
        (Theory2.trans K X (Theory2.trans K A4 αe))
        (Theory2.trans K
          (Theory2.trans K A3 (Theory2.trans K W (Theory2.symm K A4)))
          (Theory2.trans K A4 αe)) :=
    Theory3.transCongrLeft K hWhisk (Theory2.trans K A4 αe)
  have hCancelA4 :
      Theory3 K
        (Theory2.trans K (Theory2.symm K A4) (Theory2.trans K A4 αe))
        αe := by
    exact Theory3.trans K
      (Theory3.symm K (Theory3.transAssoc K (Theory2.symm K A4) A4 αe))
      (Theory3.trans K
        (Theory3.transCongrLeft K (Theory3.transLeftCancel K A4) αe)
        (Theory3.transReflLeft K αe))
  have h2_inner :
      Theory3 K
        (Theory2.trans K (Theory2.trans K W (Theory2.symm K A4)) (Theory2.trans K A4 αe))
        (Theory2.trans K W αe) := by
    exact Theory3.trans K
      (Theory3.transAssoc K W (Theory2.symm K A4) (Theory2.trans K A4 αe))
      (Theory3.transCongrRight K W hCancelA4)
  have h2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K A3 (Theory2.trans K W (Theory2.symm K A4)))
          (Theory2.trans K A4 αe))
        (Theory2.trans K A3 (Theory2.trans K W αe)) := by
    exact Theory3.trans K
      (Theory3.transAssoc K A3 (Theory2.trans K W (Theory2.symm K A4)) (Theory2.trans K A4 αe))
      (Theory3.transCongrRight K A3 h2_inner)
  have hRestWhisk :
      Theory3 K
        (Theory2.trans K W αe)
        (Theory2.whiskerLeft K α targetRest) := by
    simpa [W, αe, targetRest, reductionSeq_associator_target_in_Theory2, d, e] using
      (Theory3.symm K (Theory3.whiskerLeftTrans K α (Theory2.whiskerLeft K β d) e))
  have h3 :
      Theory3 K
        (Theory2.trans K A3 (Theory2.trans K W αe))
        (Theory2.trans K A3 (Theory2.whiskerLeft K α targetRest)) :=
    Theory3.transCongrRight K A3 hRestWhisk
  simpa [reductionSeq_associator_target_in_Theory2, X, targetRest, eStep, d, e, A3, A4, W, αe,
    α, β, γ, δ, reductionSeq_comp_in_Theory2, ReductionSeq.concat, reductionSeq_in_Theory1] using
    (Theory3.trans K h0 (Theory3.trans K h1 (Theory3.trans K h2 h3)))

/-- Base case of the associator comparison: when the left explicit path is
reflexive, the structural associator shell collapses to the equality-generated
semantic associator via left-unitor naturality and left-unitor-on-composites. -/
noncomputable def reductionSeq_comp_associator_refl_in_Theory3
    (K : ExtensionalKanComplex) {M N P : Term}
    (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory3 K
      (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.refl M) q r)
      (Theory2.ofEq K
        (congrArg (fun t => reductionSeq_in_Theory1 K t)
          (ReductionSeq.concat_assoc (ReductionSeq.refl M) q r))) := by
  change Theory3 K
    (Theory2.trans K
      (Theory2.trans K
        (Theory2.symm K
          (reductionSeq_comp_in_Theory2 K ((ReductionSeq.refl M).concat q) r))
        (Theory2.whiskerRight K
          (Theory2.symm K
            (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)))
          (reductionSeq_in_Theory1 K r)))
      (Theory2.trans K
        (Theory2.associator K (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
          (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
        (Theory2.trans K
          (Theory2.whiskerLeft K
            (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
            (reductionSeq_comp_in_Theory2 K q r))
          (Theory2.leftUnitor K
            (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))))))
    (Theory2.refl K (reductionSeq_in_Theory1 K (ReductionSeq.concat q r)))
  let c := reductionSeq_comp_in_Theory2 K q r
  let lu := Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)
  have hNat :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K (Theory1.refl K M) c)
          (Theory2.leftUnitor K (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))))
        (Theory2.trans K
          (Theory2.leftUnitor K
            (Theory1.comp K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r)))
          c) :=
    reductionSeq_leftUnitorNaturality_in_Theory3 K q r
  have hComp :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K (Theory1.refl K M)
            (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
          (Theory2.leftUnitor K
            (Theory1.comp K (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))))
        (Theory2.whiskerRight K
          (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))
          (reductionSeq_in_Theory1 K r)) :=
    reductionSeq_leftUnitorComp_in_Theory3 K q r
  have hInnerCore :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K (Theory1.refl K M)
            (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
          (Theory2.trans K
            (Theory2.whiskerLeft K (Theory1.refl K M) c)
            (Theory2.leftUnitor K
              (reductionSeq_in_Theory1 K (ReductionSeq.concat q r)))))
        (Theory2.trans K
          (Theory2.whiskerRight K lu (reductionSeq_in_Theory1 K r))
          c) := by
    exact Theory3.trans K
      (Theory3.transCongrRight K
        (Theory2.associator K (Theory1.refl K M)
          (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
        hNat)
      (Theory3.trans K
        (Theory3.symm K
          (Theory3.transAssoc K
            (Theory2.associator K (Theory1.refl K M)
              (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
            (Theory2.leftUnitor K
              (Theory1.comp K (reductionSeq_in_Theory1 K q)
                (reductionSeq_in_Theory1 K r)))
            c))
        (Theory3.transCongrLeft K hComp c))
  have hCancelLu :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerRight K (Theory2.symm K lu) (reductionSeq_in_Theory1 K r))
          (Theory2.trans K
            (Theory2.whiskerRight K lu (reductionSeq_in_Theory1 K r))
            c))
        c := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K
          (Theory2.whiskerRight K (Theory2.symm K lu) (reductionSeq_in_Theory1 K r))
          (Theory2.whiskerRight K lu (reductionSeq_in_Theory1 K r))
          c))
      (Theory3.trans K
        (Theory3.transCongrLeft K
          (Theory3.whiskerRightLeftCancel K lu (reductionSeq_in_Theory1 K r))
          c)
        (Theory3.transReflLeft K c))
  have hInner :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerRight K (Theory2.symm K lu) (reductionSeq_in_Theory1 K r))
          (Theory2.trans K
            (Theory2.associator K (Theory1.refl K M)
              (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
            (Theory2.trans K
              (Theory2.whiskerLeft K (Theory1.refl K M) c)
              (Theory2.leftUnitor K
                (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))))))
        c := by
    exact Theory3.trans K
      (Theory3.transCongrRight K
        (Theory2.whiskerRight K (Theory2.symm K lu) (reductionSeq_in_Theory1 K r))
        hInnerCore)
      hCancelLu
  let c0 := reductionSeq_comp_in_Theory2 K ((ReductionSeq.refl M).concat q) r
  have hCancel :
      Theory3 K
        (Theory2.trans K (Theory2.symm K c0) c)
        (Theory2.refl K (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))) := by
    simpa [ReductionSeq.concat, c0, c] using
      (Theory3.transLeftCancel K c)
  have hOuterAssoc :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K (Theory2.symm K c0)
            (Theory2.whiskerRight K (Theory2.symm K lu) (reductionSeq_in_Theory1 K r)))
          (Theory2.trans K
            (Theory2.associator K (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
              (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
            (Theory2.trans K
              (Theory2.whiskerLeft K
                (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
                c)
              (Theory2.leftUnitor K
                (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))))))
        (Theory2.trans K (Theory2.symm K c0)
          (Theory2.trans K
            (Theory2.whiskerRight K (Theory2.symm K lu) (reductionSeq_in_Theory1 K r))
            (Theory2.trans K
              (Theory2.associator K (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
                (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
              (Theory2.trans K
                (Theory2.whiskerLeft K
                  (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
                  c)
                (Theory2.leftUnitor K
                  (reductionSeq_in_Theory1 K (ReductionSeq.concat q r))))))) :=
    Theory3.transAssoc K
      (Theory2.symm K c0)
      (Theory2.whiskerRight K (Theory2.symm K lu) (reductionSeq_in_Theory1 K r))
      (Theory2.trans K
        (Theory2.associator K (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
          (reductionSeq_in_Theory1 K q) (reductionSeq_in_Theory1 K r))
        (Theory2.trans K
          (Theory2.whiskerLeft K
            (reductionSeq_in_Theory1 K (ReductionSeq.refl M))
            c)
          (Theory2.leftUnitor K
            (reductionSeq_in_Theory1 K (ReductionSeq.concat q r)))))
  exact Theory3.trans K
    hOuterAssoc
    (Theory3.trans K
      (Theory3.transCongrRight K (Theory2.symm K c0) hInner)
      hCancel)

/-- Final bookkeeping step for the recursive associator comparison when the
left explicit path begins with a forward βη step.

The only remaining input is a `head` bridge that contracts the full structural
associator shell for `step s rest` to the left whisker of the tail shell. Once
that geometric normalization is available, the inductive hypothesis closes the
step by `Theory3.whiskerLeftCongrOfEq`. -/
noncomputable def reductionSeq_comp_associator_step_finish_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep L M) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (ih :
      Theory3 K
        (reductionSeq_associator_shell_in_Theory2 K rest q r)
        (Theory2.ofEq K
          (congrArg (fun u => reductionSeq_in_Theory1 K u)
            (ReductionSeq.concat_assoc rest q r))))
    (head :
      Theory3 K
        (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.step s rest) q r)
        (Theory2.whiskerLeft K (betaEtaStep_in_Theory1 K L M s)
          (reductionSeq_associator_shell_in_Theory2 K rest q r))) :
    Theory3 K
      (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.step s rest) q r)
      (Theory2.ofEq K
        (congrArg (fun u => reductionSeq_in_Theory1 K u)
          (ReductionSeq.concat_assoc (ReductionSeq.step s rest) q r))) := by
  let hRest :=
    congrArg (fun u => reductionSeq_in_Theory1 K u)
      (ReductionSeq.concat_assoc rest q r)
  exact Theory3.trans K head
    (Theory3.whiskerLeftCongrOfEq K (betaEtaStep_in_Theory1 K L M s) hRest ih)

/-- Final bookkeeping step for the recursive associator comparison when the
left explicit path begins with an inverse βη step. This is the inverse-step
analogue of `reductionSeq_comp_associator_step_finish_in_Theory3`. -/
noncomputable def reductionSeq_comp_associator_stepInv_finish_in_Theory3
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (s : BetaEtaStep M L) (rest : ReductionSeq M N)
    (q : ReductionSeq N P) (r : ReductionSeq P Q)
    (ih :
      Theory3 K
        (reductionSeq_associator_shell_in_Theory2 K rest q r)
        (Theory2.ofEq K
          (congrArg (fun u => reductionSeq_in_Theory1 K u)
            (ReductionSeq.concat_assoc rest q r))))
    (head :
      Theory3 K
        (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.stepInv s rest) q r)
        (Theory2.whiskerLeft K (betaEtaStepInv_in_Theory1 K L M s)
          (reductionSeq_associator_shell_in_Theory2 K rest q r))) :
    Theory3 K
      (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.stepInv s rest) q r)
      (Theory2.ofEq K
        (congrArg (fun u => reductionSeq_in_Theory1 K u)
          (ReductionSeq.concat_assoc (ReductionSeq.stepInv s rest) q r))) := by
  let hRest :=
    congrArg (fun u => reductionSeq_in_Theory1 K u)
      (ReductionSeq.concat_assoc rest q r)
  exact Theory3.trans K head
    (Theory3.whiskerLeftCongrOfEq K (betaEtaStepInv_in_Theory1 K L M s) hRest ih)

/-- Recursive associator comparison, parameterized by the still-missing head
bridges for forward and inverse leading βη steps.

This packages the entire recursion and bookkeeping layer now, so the remaining
geometric frontier is exactly the local step-head normalization. -/
noncomputable def reductionSeq_comp_associator_in_Theory3_of_heads
    (K : ExtensionalKanComplex)
    (stepHead :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        Theory3 K
          (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.step s rest) q r)
          (Theory2.whiskerLeft K (betaEtaStep_in_Theory1 K L M s)
            (reductionSeq_associator_shell_in_Theory2 K rest q r)))
    (stepInvHead :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        Theory3 K
          (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.stepInv s rest) q r)
          (Theory2.whiskerLeft K (betaEtaStepInv_in_Theory1 K L M s)
            (reductionSeq_associator_shell_in_Theory2 K rest q r))) :
    {L M N P : Term} → (p : ReductionSeq L M) → (q : ReductionSeq M N) →
      (r : ReductionSeq N P) →
      Theory3 K
        (reductionSeq_associator_shell_in_Theory2 K p q r)
        (Theory2.ofEq K
          (congrArg (fun u => reductionSeq_in_Theory1 K u)
            (ReductionSeq.concat_assoc p q r)))
  | _, _, _, _, .refl M, q, r =>
      reductionSeq_comp_associator_refl_in_Theory3 K q r
  | _, _, _, _, .step s rest, q, r =>
      reductionSeq_comp_associator_step_finish_in_Theory3 K s rest q r
        (reductionSeq_comp_associator_in_Theory3_of_heads K stepHead stepInvHead rest q r)
        (stepHead s rest q r)
  | _, _, _, _, .stepInv s rest, q, r =>
      reductionSeq_comp_associator_stepInv_finish_in_Theory3 K s rest q r
        (reductionSeq_comp_associator_in_Theory3_of_heads K stepHead stepInvHead rest q r)
        (stepInvHead s rest q r)

/-- Recursive associator comparison, parameterized by the exact remaining
midpoint/front seed witnesses on forward and inverse leading steps.

Once the source-side `hMidFront` witnesses are supplied, the exact reduced
triangle witnesses, local head bridges, and the full recursive associator
comparison all follow automatically on the bare `ExtensionalKanComplex`
interface. -/
noncomputable def reductionSeq_comp_associator_in_Theory3_of_midFronts
    (K : CoherentExtensionalKanComplex)
    (stepMidFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
              (α ρ) (γ ρ) (δ ρ)))
    (stepInvMidFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
              (α ρ) (γ ρ) (δ ρ))) :
    {L M N P : Term} → (p : ReductionSeq L M) → (q : ReductionSeq M N) →
      (r : ReductionSeq N P) →
      Theory3 K.toExtensionalKanComplex
        (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex p q r)
        (Theory2.ofEq K.toExtensionalKanComplex
          (congrArg (fun u => reductionSeq_in_Theory1 K.toExtensionalKanComplex u)
            (ReductionSeq.concat_assoc p q r))) := by
  let K0 := K.toExtensionalKanComplex
  have stepHead :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        Theory3 K0
          (reductionSeq_associator_shell_in_Theory2 K0 (ReductionSeq.step s rest) q r)
          (Theory2.whiskerLeft K0 (betaEtaStep_in_Theory1 K0 L M s)
            (reductionSeq_associator_shell_in_Theory2 K0 rest q r)) := by
    intro L M N P Q s rest q r
    exact reductionSeq_comp_associator_stepHead_from_triangle_in_Theory3 K s rest q r
      (reductionSeq_comp_triangle_target_step_in_Theory3 K0 s rest q r
        (stepMidFront s rest q r))
  have stepInvHead :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        Theory3 K0
          (reductionSeq_associator_shell_in_Theory2 K0 (ReductionSeq.stepInv s rest) q r)
          (Theory2.whiskerLeft K0 (betaEtaStepInv_in_Theory1 K0 L M s)
            (reductionSeq_associator_shell_in_Theory2 K0 rest q r)) := by
    intro L M N P Q s rest q r
    exact reductionSeq_comp_associator_stepInvHead_from_triangle_in_Theory3 K s rest q r
      (reductionSeq_comp_triangle_target_stepInv_in_Theory3 K0 s rest q r
         (stepInvMidFront s rest q r))
  intro L M N P p q r
  exact reductionSeq_comp_associator_in_Theory3_of_heads K0 stepHead stepInvHead p q r

/-- Recursive associator comparison, parameterized by the smaller remaining
WLWR front-loop contractions on forward and inverse leading steps.

This sharpens `reductionSeq_comp_associator_in_Theory3_of_midFronts`: once the
direct WLWR front loops contract, the exact midpoint/front seed witnesses and
hence the full recursive associator comparison follow automatically. -/
noncomputable def reductionSeq_comp_associator_in_Theory3_of_frontContracts
    (K : CoherentExtensionalKanComplex)
    (stepFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidRightFrontPath2
              (α ρ) (η ρ) (δ ρ))
          (Theory2.refl K.toExtensionalKanComplex
            (Theory1.refl K.toExtensionalKanComplex Q)))
    (stepInvFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidRightFrontPath2
              (α ρ) (η ρ) (δ ρ))
          (Theory2.refl K.toExtensionalKanComplex
            (Theory1.refl K.toExtensionalKanComplex Q))) :
    {L M N P : Term} → (p : ReductionSeq L M) → (q : ReductionSeq M N) →
      (r : ReductionSeq N P) →
      Theory3 K.toExtensionalKanComplex
        (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex p q r)
        (Theory2.ofEq K.toExtensionalKanComplex
          (congrArg (fun u => reductionSeq_in_Theory1 K.toExtensionalKanComplex u)
            (ReductionSeq.concat_assoc p q r))) := by
  let K0 := K.toExtensionalKanComplex
  have stepMidFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let γ := reductionSeq_in_Theory1 K0 (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K0.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
              (α ρ) (γ ρ) (δ ρ)) := by
    intro L M N P Q s rest q r
    let α := betaEtaStep_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightPentagonWhiskerFrontComparisonOfFrontPath3
      K0 α η δ (stepFront s rest q r)
  have stepInvMidFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let γ := reductionSeq_in_Theory1 K0 (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K0.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
              (α ρ) (γ ρ) (δ ρ)) := by
    intro L M N P Q s rest q r
    let α := betaEtaStepInv_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightPentagonWhiskerFrontComparisonOfFrontPath3
      K0 α η δ (stepInvFront s rest q r)
  intro L M N P p q r
  exact reductionSeq_comp_associator_in_Theory3_of_midFronts K stepMidFront stepInvMidFront p q r

/-- Recursive associator comparison, parameterized by normalized WLWR
right-half comparisons on forward and inverse leading steps.

This sharpens `reductionSeq_comp_associator_in_Theory3_of_rightComparisons`:
once the normalized comparisons `mid ; symm assoc ~ right` are known, the
reduced right-half comparisons, the direct WLWR front loops, the exact
midpoint/front seed witnesses, and hence the full recursive associator
comparison follow automatically. -/
noncomputable def reductionSeq_comp_associator_in_Theory3_of_normalizedRightComparisons
    (K : CoherentExtensionalKanComplex)
    (stepNorm :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.transPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ))
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.symmPath2
                (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
                  (α ρ) (γ ρ) (δ ρ))))
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)))
    (stepInvNorm :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.transPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ))
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.symmPath2
                (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
                  (α ρ) (γ ρ) (δ ρ))))
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ))) :
    {L M N P : Term} → (p : ReductionSeq L M) → (q : ReductionSeq M N) →
      (r : ReductionSeq N P) →
      Theory3 K.toExtensionalKanComplex
        (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex p q r)
        (Theory2.ofEq K.toExtensionalKanComplex
          (congrArg (fun u => reductionSeq_in_Theory1 K.toExtensionalKanComplex u)
            (ReductionSeq.concat_assoc p q r))) := by
  let K0 := K.toExtensionalKanComplex
  have stepRight :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let γ := reductionSeq_in_Theory1 K0 (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K0.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.symmPath2
              (K0.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ))) := by
    intro L M N P Q s rest q r
    let α := betaEtaStep_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let γ := reductionSeq_in_Theory1 K0 (ReductionSeq.concat rest q)
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightMidRightPath3FromNormalizedComparison
      K0 α η δ (stepNorm s rest q r)
  have stepInvRight :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let γ := reductionSeq_in_Theory1 K0 (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K0.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.symmPath2
              (K0.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ))) := by
    intro L M N P Q s rest q r
    let α := betaEtaStepInv_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let γ := reductionSeq_in_Theory1 K0 (ReductionSeq.concat rest q)
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightMidRightPath3FromNormalizedComparison
      K0 α η δ (stepInvNorm s rest q r)
  have stepFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidRightFrontPath2
              (α ρ) (η ρ) (δ ρ))
          (Theory2.refl K0 (Theory1.refl K0 Q)) := by
    intro L M N P Q s rest q r
    let α := betaEtaStep_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightFrontContractOfRightPath3
      K0 α η δ (stepRight s rest q r)
  have stepInvFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidRightFrontPath2
              (α ρ) (η ρ) (δ ρ))
          (Theory2.refl K0 (Theory1.refl K0 Q)) := by
    intro L M N P Q s rest q r
    let α := betaEtaStepInv_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightFrontContractOfRightPath3
      K0 α η δ (stepInvRight s rest q r)
  intro L M N P p q r
  exact reductionSeq_comp_associator_in_Theory3_of_frontContracts K
    stepFront stepInvFront p q r

/-- Recursive associator comparison, parameterized by the smaller reduced
right-half WLWR comparisons on forward and inverse leading steps.

This sharpens `reductionSeq_comp_associator_in_Theory3_of_frontContracts`: once
the reduced right-half comparisons are known, the direct WLWR front loops, the
exact midpoint/front seed witnesses, and hence the full recursive associator
comparison follow automatically. -/
noncomputable def reductionSeq_comp_associator_in_Theory3_of_rightComparisons
    (K : CoherentExtensionalKanComplex)
    (stepRight :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ))))
    (stepInvRight :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s
        let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex rest q
        let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex (ReductionSeq.concat rest q)
        let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
        Theory3 K.toExtensionalKanComplex
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.trianglePath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
                (α ρ) (η ρ) (δ ρ)).toTriangle
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                  (α ρ) (η ρ))
                (δ ρ)).toTriangle)
          (fun ρ =>
            K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.symmPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ)))) :
    {L M N P : Term} → (p : ReductionSeq L M) → (q : ReductionSeq M N) →
      (r : ReductionSeq N P) →
      Theory3 K.toExtensionalKanComplex
        (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex p q r)
        (Theory2.ofEq K.toExtensionalKanComplex
          (congrArg (fun u => reductionSeq_in_Theory1 K.toExtensionalKanComplex u)
            (ReductionSeq.concat_assoc p q r))) := by
  let K0 := K.toExtensionalKanComplex
  have stepFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep L M) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStep_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidRightFrontPath2
              (α ρ) (η ρ) (δ ρ))
          (Theory2.refl K0 (Theory1.refl K0 Q)) := by
    intro L M N P Q s rest q r
    let α := betaEtaStep_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightFrontContractOfRightPath3
      K0 α η δ (stepRight s rest q r)
  have stepInvFront :
      ∀ {L M N P Q : Term} (s : BetaEtaStep M L) (rest : ReductionSeq M N)
          (q : ReductionSeq N P) (r : ReductionSeq P Q),
        let α := betaEtaStepInv_in_Theory1 K0 L M s
        let η := reductionSeq_comp_in_Theory2 K0 rest q
        let δ := reductionSeq_in_Theory1 K0 r
        Theory3 K0
          (fun ρ =>
            K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidRightFrontPath2
              (α ρ) (η ρ) (δ ρ))
          (Theory2.refl K0 (Theory1.refl K0 Q)) := by
    intro L M N P Q s rest q r
    let α := betaEtaStepInv_in_Theory1 K0 L M s
    let η := reductionSeq_comp_in_Theory2 K0 rest q
    let δ := reductionSeq_in_Theory1 K0 r
    exact Theory3.whiskerLeftWhiskerRightFrontContractOfRightPath3
      K0 α η δ (stepInvRight s rest q r)
  intro L M N P p q r
  exact reductionSeq_comp_associator_in_Theory3_of_frontContracts K
    stepFront stepInvFront p q r

/-- Any recursive associator-shell comparison `shell ~ ofEq concat_assoc`
immediately upgrades the interpreted equality-generated associator 2-cell to the
structural associator shell. -/
noncomputable def homotopy2_associator_bridge_in_Theory3_of_compAssociator
    (K : ExtensionalKanComplex)
    (hAssocComp :
      {L M N P : Term} → (p : ReductionSeq L M) → (q : ReductionSeq M N) →
        (r : ReductionSeq N P) →
        Theory3 K
          (reductionSeq_associator_shell_in_Theory2 K p q r)
          (Theory2.ofEq K
            (congrArg (fun u => reductionSeq_in_Theory1 K u)
              (ReductionSeq.concat_assoc p q r))))
    {L M N P : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    Theory3 K
      (homotopy2_in_Theory2 K (HigherTerms.associator p q r))
      (reductionSeq_associator_shell_in_Theory2 K p q r) := by
  have hInterp :
      homotopy2_in_Theory2 K (HigherTerms.associator p q r) =
        Theory2.ofEq K
          (congrArg (fun u => reductionSeq_in_Theory1 K u)
            (ReductionSeq.concat_assoc p q r)) :=
    homotopy2_in_Theory2_ofEq K (ReductionSeq.concat_assoc p q r)
  exact hInterp ▸ Theory3.symm K (hAssocComp p q r)

/-- The smaller nested-whisker comparison
`assoc ; whiskerLeft (whiskerRight η δ) ; symm assoc ~ right` already implies the
normalized WLWR comparison `mid ; symm assoc ~ right`. -/
noncomputable def
    reductionSeq_comp_associator_refl_normalizedRightComparison_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term} (α : Theory1 K L M)
    {β γ : Theory1 K M N} (η : Theory2 K β γ) (δ : Theory1 K N P)
    (hNested :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    Theory3 K
      (Theory2.trans K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
            (α ρ) (η ρ) (δ ρ))
        (Theory2.symm K (Theory2.associator K α γ δ)))
      (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ) := by
  have hMidLeft :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ)))
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
            (α ρ) (η ρ) (δ ρ)) := by
    simpa using
      (Theory3.whiskerLeftWhiskerRightMidLeftNormalizedComparison K α η δ)
  have hSourceToNorm :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.trans K
          (fun ρ =>
            K.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ))
          (Theory2.symm K (Theory2.associator K α γ δ))) := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K
          (Theory2.associator K α β δ)
          (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
          (Theory2.symm K (Theory2.associator K α γ δ))))
      (Theory3.transCongrLeft K hMidLeft
        (Theory2.symm K (Theory2.associator K α γ δ)))
  exact Theory3.trans K
    (Theory3.symm K hSourceToNorm)
    hNested

/-- The left-whiskered source leg of the reflexive associator shell splits into the
inverse whiskers of the outer composition comparison and the inner right whisker. -/
noncomputable def
    reductionSeq_comp_associator_refl_sourceWhiskerDecompose_in_Theory3
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
    let δ := reductionSeq_in_Theory1 K r
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    Theory3 K
      (Theory2.whiskerLeft K α
        (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
      (Theory2.trans K
        (Theory2.symm K (Theory2.whiskerLeft K α c₀))
        (Theory2.symm K
          (Theory2.whiskerLeft K α
            (Theory2.whiskerRight K η δ)))) := by
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let δ := reductionSeq_in_Theory1 K r
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  have hTrans :
      Theory3 K
        (Theory2.whiskerLeft K α
          (Theory2.trans K (Theory2.symm K c₀)
            (Theory2.whiskerRight K (Theory2.symm K η) δ)))
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c₀))
          (Theory2.whiskerLeft K α
            (Theory2.whiskerRight K (Theory2.symm K η) δ))) := by
    simpa [c₀, η, δ, reductionSeq_associator_source_in_Theory2] using
      (Theory3.whiskerLeftTrans K α
        (Theory2.symm K c₀)
        (Theory2.whiskerRight K (Theory2.symm K η) δ))
  have hFirst :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.symm K c₀))
          (Theory2.whiskerLeft K α
            (Theory2.whiskerRight K (Theory2.symm K η) δ)))
        (Theory2.trans K
          (Theory2.symm K (Theory2.whiskerLeft K α c₀))
          (Theory2.whiskerLeft K α
            (Theory2.whiskerRight K (Theory2.symm K η) δ))) := by
    exact Theory3.transCongrLeft K
      (Theory3.whiskerLeftSymm K α c₀)
      (Theory2.whiskerLeft K α
        (Theory2.whiskerRight K (Theory2.symm K η) δ))
  have hSecond0 :
      Theory3 K
        (Theory2.whiskerLeft K α
          (Theory2.whiskerRight K (Theory2.symm K η) δ))
        (Theory2.whiskerLeft K α
          (Theory2.symm K (Theory2.whiskerRight K η δ))) := by
    exact Theory3.whiskerLeftCongr K α
      (Theory3.whiskerRightSymm K η δ)
  have hSecond1 :
      Theory3 K
        (Theory2.whiskerLeft K α
          (Theory2.symm K (Theory2.whiskerRight K η δ)))
        (Theory2.symm K
          (Theory2.whiskerLeft K α
            (Theory2.whiskerRight K η δ))) := by
    exact Theory3.whiskerLeftSymm K α (Theory2.whiskerRight K η δ)
  have hSecond :
      Theory3 K
        (Theory2.whiskerLeft K α
          (Theory2.whiskerRight K (Theory2.symm K η) δ))
        (Theory2.symm K
          (Theory2.whiskerLeft K α
            (Theory2.whiskerRight K η δ))) := by
    exact Theory3.trans K hSecond0 hSecond1
  have hFinal :
      Theory3 K
        (Theory2.trans K
          (Theory2.symm K (Theory2.whiskerLeft K α c₀))
          (Theory2.whiskerLeft K α
            (Theory2.whiskerRight K (Theory2.symm K η) δ)))
        (Theory2.trans K
          (Theory2.symm K (Theory2.whiskerLeft K α c₀))
          (Theory2.symm K
            (Theory2.whiskerLeft K α
              (Theory2.whiskerRight K η δ)))) := by
    exact Theory3.transCongrRight K
      (Theory2.symm K (Theory2.whiskerLeft K α c₀))
        hSecond
  exact Theory3.trans K hTrans (Theory3.trans K hFirst hFinal)

/-- The nested-whisker comparison is equivalent to the cancellation step needed on
the decomposed source leg of the left-whiskered reflexive associator shell. -/
noncomputable def
    reductionSeq_comp_associator_refl_sourceWhiskerCancel_in_Theory3
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) {β γ : Theory1 K M N}
    (η : Theory2 K β γ) (δ : Theory1 K N P)
    (hNested :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    Theory3 K
      (Theory2.symm K
        (Theory2.whiskerLeft K α
          (Theory2.whiskerRight K η δ)))
      (Theory2.trans K
        (Theory2.symm K (Theory2.associator K α γ δ))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ))
          (Theory2.associator K α β δ))) := by
  let Aβ := Theory2.associator K α β δ
  let Aγ := Theory2.associator K α γ δ
  let left := Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ)
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  have hPre :
      Theory3 K
        (Theory2.trans K (Theory2.symm K Aβ)
          (Theory2.trans K Aβ
            (Theory2.trans K left (Theory2.symm K Aγ))))
        (Theory2.trans K (Theory2.symm K Aβ) right) := by
    simpa [Aβ, Aγ, left, right] using
      (Theory3.transCongrRight K (Theory2.symm K Aβ) hNested)
  have hPreSource :
      Theory3 K
        (Theory2.trans K (Theory2.symm K Aβ)
          (Theory2.trans K Aβ
            (Theory2.trans K left (Theory2.symm K Aγ))))
        (Theory2.trans K left (Theory2.symm K Aγ)) := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K (Theory2.symm K Aβ) Aβ
          (Theory2.trans K left (Theory2.symm K Aγ))))
      (Theory3.trans K
        (Theory3.transCongrLeft K
          (Theory3.transLeftCancel K Aβ)
          (Theory2.trans K left (Theory2.symm K Aγ)))
        (Theory3.transReflLeft K
          (Theory2.trans K left (Theory2.symm K Aγ))))
  have h1 :
      Theory3 K
        (Theory2.trans K left (Theory2.symm K Aγ))
        (Theory2.trans K (Theory2.symm K Aβ) right) := by
    exact Theory3.trans K
      (Theory3.symm K hPreSource)
      hPre
  have hPost :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K left (Theory2.symm K Aγ))
          Aγ)
        (Theory2.trans K
          (Theory2.trans K (Theory2.symm K Aβ) right)
          Aγ) := by
    exact Theory3.transCongrLeft K h1 Aγ
  have hPostSource :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K left (Theory2.symm K Aγ))
          Aγ)
        left := by
    exact Theory3.trans K
      (Theory3.transAssoc K left (Theory2.symm K Aγ) Aγ)
      (Theory3.trans K
        (Theory3.transCongrRight K left
          (Theory3.transLeftCancel K Aγ))
        (Theory3.transReflRight K left))
  have h2 :
      Theory3 K
        left
        (Theory2.trans K
          (Theory2.trans K (Theory2.symm K Aβ) right)
          Aγ) := by
    exact Theory3.trans K
      (Theory3.symm K hPostSource)
      hPost
  have h2symm :
      Theory3 K
        (Theory2.symm K
          (Theory2.trans K
            (Theory2.trans K (Theory2.symm K Aβ) right)
            Aγ))
        (Theory2.symm K left) := by
    exact Theory3.symm K (Theory3.symmCongr K h2)
  have hExpand :
      Theory3 K
        (Theory2.trans K
          (Theory2.symm K Aγ)
          (Theory2.trans K (Theory2.symm K right) Aβ))
        (Theory2.symm K
          (Theory2.trans K
            (Theory2.trans K (Theory2.symm K Aβ) right)
            Aγ)) := by
    have hInnerExpand :
        Theory3 K
          (Theory2.trans K (Theory2.symm K right) Aβ)
          (Theory2.symm K
            (Theory2.trans K (Theory2.symm K Aβ) right)) := by
      exact Theory3.trans K
        (Theory3.transCongrRight K (Theory2.symm K right)
          (Theory3.symm K (Theory3.symmSymm K Aβ)))
        (Theory3.symm K
          (Theory3.symmTrans K (Theory2.symm K Aβ) right))
    exact Theory3.trans K
      (Theory3.transCongrRight K (Theory2.symm K Aγ) hInnerExpand)
      (Theory3.symm K
        (Theory3.symmTrans K
          (Theory2.trans K (Theory2.symm K Aβ) right) Aγ))
  exact Theory3.symm K (Theory3.trans K hExpand h2symm)

/-- Public wrapper around the source-side cancellation form produced by a nested
whisker comparison
`assoc ; whiskerLeft (whiskerRight η δ) ; symm assoc ~ right`.

This packages the exact post-`simp` refl/source goal: once the smaller nested
comparison is available, the remaining conjugation step is purely algebraic. -/
noncomputable def
    reductionSeq_comp_associator_refl_sourceWhiskerCancel_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) {β γ : Theory1 K M N}
    (η : Theory2 K β γ) (δ : Theory1 K N P)
    (hNested :
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    Theory3 K
      (Theory2.symm K
        (Theory2.whiskerLeft K α
          (Theory2.whiskerRight K η δ)))
      (Theory2.trans K
        (Theory2.symm K (Theory2.associator K α γ δ))
        (Theory2.trans K
          (Theory2.symm K
            (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ))
          (Theory2.associator K α β δ))) := by
  simpa using
    (reductionSeq_comp_associator_refl_sourceWhiskerCancel_in_Theory3
      K α η δ hNested)

/-- Once the smaller nested-whisker comparison is known, the left-whiskered source
leg of the reflexive associator shell already splits into the conjugation form
used by the source-side bridge probes. -/
noncomputable def
    reductionSeq_comp_associator_refl_sourceWhiskerSplit_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.whiskerLeft K α
        (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
      (Theory2.trans K
        (Theory2.symm K T)
        (Theory2.trans K (Theory2.symm K right) Aβ)) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let Aβ := Theory2.associator K α β δ
  let left := Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ)
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let T := Theory2.trans K
    (Theory2.associator K α γ δ)
    (Theory2.whiskerLeft K α c₀)
  have hDecompose :
      Theory3 K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
        (Theory2.trans K
          (Theory2.symm K (Theory2.whiskerLeft K α c₀))
          (Theory2.symm K left)) := by
    simpa [η, δ, c₀, left] using
      (reductionSeq_comp_associator_refl_sourceWhiskerDecompose_in_Theory3 K α q r)
  have hCancel :
      Theory3 K
        (Theory2.symm K left)
        (Theory2.trans K
          (Theory2.symm K (Theory2.associator K α γ δ))
          (Theory2.trans K (Theory2.symm K right) Aβ)) := by
    simpa [Aβ, left, right, γ] using!
      (reductionSeq_comp_associator_refl_sourceWhiskerCancel_in_Theory3
        K α η δ hNested)
  have hTarget :
      Theory3 K
        (Theory2.trans K
          (Theory2.symm K (Theory2.whiskerLeft K α c₀))
          (Theory2.symm K left))
        (Theory2.trans K
          (Theory2.symm K T)
          (Theory2.trans K (Theory2.symm K right) Aβ)) := by
    exact Theory3.trans K
      (Theory3.transCongrRight K
        (Theory2.symm K (Theory2.whiskerLeft K α c₀))
        hCancel)
      (Theory3.trans K
        (Theory3.symm K
          (Theory3.transAssoc K
            (Theory2.symm K (Theory2.whiskerLeft K α c₀))
            (Theory2.symm K (Theory2.associator K α γ δ))
            (Theory2.trans K (Theory2.symm K right) Aβ)))
        (Theory3.transCongrLeft K
          (Theory3.symm K
            (Theory3.symmTrans K
              (Theory2.associator K α γ δ)
              (Theory2.whiskerLeft K α c₀)))
          (Theory2.trans K (Theory2.symm K right) Aβ)))
  exact Theory3.trans K hDecompose hTarget

/-- Public wrapper exposing the full refl/source split once the smaller nested
whisker comparison
`assoc ; whiskerLeft (whiskerRight leftUnitor δ) ; symm assoc ~ right`
has been established. -/
noncomputable def
    reductionSeq_comp_associator_refl_sourceWhiskerSplit_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.whiskerLeft K α
        (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
      (Theory2.trans K
        (Theory2.symm K T)
        (Theory2.trans K (Theory2.symm K right) Aβ)) := by
  simpa using
    (reductionSeq_comp_associator_refl_sourceWhiskerSplit_of_nestedWhiskerComparison
      K α q r hNested)

/-- Appending the structural left-unitor shell to the refl target leg factors the
entire target side through the right-whiskered semantic left unitor, before any
comparison between `comp_in refl q` and `leftUnitor q` is used. -/
noncomputable def reductionSeq_comp_associator_refl_targetWhiskerFactor_in_Theory3
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let luRight := Theory2.whiskerRight K
      (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ
    Theory3 K
      (Theory2.trans K Aβ
        (Theory2.whiskerLeft K α
          (Theory2.trans K
            (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
            (Theory2.trans K
              (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
              (Theory2.trans K e
                (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))))
      (Theory2.trans K
        (Theory2.trans K Aβ (Theory2.whiskerLeft K α luRight))
        (Theory2.whiskerLeft K α c₀)) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let δ := reductionSeq_in_Theory1 K r
  let Aβ := Theory2.associator K α β δ
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let luRight := Theory2.whiskerRight K
    (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ
  have hFactor :
      Theory3 K
        (Theory2.whiskerLeft K α
          (Theory2.trans K
            (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
            (Theory2.trans K
              (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
              (Theory2.trans K e
                (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r))))))
        (Theory2.whiskerLeft K α (Theory2.trans K luRight c₀)) := by
    simpa [δ, c₀, e, luRight] using!
      (Theory3.whiskerLeftCongr K α
        (reductionSeq_leftUnitorCompShell_in_Theory3 K q r))
  have hSplit :
      Theory3 K
        (Theory2.whiskerLeft K α (Theory2.trans K luRight c₀))
        (Theory2.trans K
          (Theory2.whiskerLeft K α luRight)
          (Theory2.whiskerLeft K α c₀)) := by
    exact Theory3.whiskerLeftTrans K α luRight c₀
  exact Theory3.trans K
    (Theory3.transCongrRight K Aβ hFactor)
    (Theory3.trans K
      (Theory3.transCongrRight K Aβ hSplit)
      (Theory3.symm K
        (Theory3.transAssoc K Aβ
          (Theory2.whiskerLeft K α luRight)
          (Theory2.whiskerLeft K α c₀))))

/-- If the reduced triangle comparison for the left-unitor specialization is
available, then the remaining left-unitor head comparison follows by pure
associativity/cancellation algebra. -/
noncomputable def
    reductionSeq_comp_associator_refl_leftUnitorHeadComparison_in_Theory3_of_triangleComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hTri :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      let η := Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
          (Theory2.symm K (Theory2.associator K α γ δ)))) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let η := Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)
    let luRight := Theory2.whiskerRight K η δ
    let head := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
    Theory3 K
      (Theory2.trans K
        (Theory2.associator K α β δ)
        (Theory2.whiskerLeft K α luRight))
      (Theory2.trans K head
        (Theory2.associator K α γ δ)) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let η := Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)
  let luRight := Theory2.whiskerRight K η δ
  let head := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  have hWLWR :
      Theory3 K
        head
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α luRight)
            (Theory2.symm K (Theory2.associator K α γ δ)))) := by
    simpa [η, luRight, head] using!
      (Theory3.whiskerLeftWhiskerRightFromTriangleComparison K α η δ hTri)
  have hAssocHead :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K
            (Theory2.associator K α β δ)
            (Theory2.whiskerLeft K α luRight))
          (Theory2.symm K (Theory2.associator K α γ δ)))
        head := by
    exact Theory3.trans K
      (Theory3.transAssoc K
        (Theory2.associator K α β δ)
        (Theory2.whiskerLeft K α luRight)
        (Theory2.symm K (Theory2.associator K α γ δ)))
      (Theory3.symm K hWLWR)
  have hHeadExpand :
      Theory3 K
        head
        (Theory2.trans K
          (Theory2.trans K head (Theory2.associator K α γ δ))
          (Theory2.symm K (Theory2.associator K α γ δ))) := by
    exact Theory3.symm K <| Theory3.trans K
      (Theory3.transAssoc K head
        (Theory2.associator K α γ δ)
        (Theory2.symm K (Theory2.associator K α γ δ)))
      (Theory3.trans K
        (Theory3.transCongrRight K head
          (Theory3.transRightCancel K (Theory2.associator K α γ δ)))
        (Theory3.transReflRight K head))
  exact Theory3.transRightCancelCongr K
    (Theory2.symm K (Theory2.associator K α γ δ)) <|
      Theory3.trans K hAssocHead hHeadExpand

/-- Public wrapper exposing the refl/target split once the remaining left-unitor
head comparison
`assoc ; whiskerLeft (whiskerRight leftUnitor δ)
 ~ whiskerRight (whiskerLeft leftUnitor) δ ; assoc`
has been established. -/
noncomputable def
    reductionSeq_comp_associator_refl_targetWhiskerSplit_in_Theory3_of_leftUnitorHeadComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hHead :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      let luRight := Theory2.whiskerRight K
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ
      let head := Theory2.whiskerRight K
        (Theory2.whiskerLeft K α
          (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.whiskerLeft K α luRight))
        (Theory2.trans K head
          (Theory2.associator K α γ δ))) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let head := Theory2.whiskerRight K
      (Theory2.whiskerLeft K α
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.trans K Aβ
        (Theory2.whiskerLeft K α
          (Theory2.trans K
            (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
            (Theory2.trans K
              (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
              (Theory2.trans K e
                (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))))
      (Theory2.trans K head T) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let Aβ := Theory2.associator K α β δ
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let luRight := Theory2.whiskerRight K
    (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ
  let head := Theory2.whiskerRight K
    (Theory2.whiskerLeft K α
      (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
  let T := Theory2.trans K
    (Theory2.associator K α γ δ)
    (Theory2.whiskerLeft K α c₀)
  have hFactor :
      Theory3 K
        (Theory2.trans K Aβ
          (Theory2.whiskerLeft K α
            (Theory2.trans K
              (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
              (Theory2.trans K
                (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
                (Theory2.trans K e
                  (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))))
        (Theory2.trans K
          (Theory2.trans K Aβ (Theory2.whiskerLeft K α luRight))
          (Theory2.whiskerLeft K α c₀)) := by
    simpa [β, δ, Aβ, c₀, e, luRight] using
      (reductionSeq_comp_associator_refl_targetWhiskerFactor_in_Theory3 K α q r)
  have hHead' :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K Aβ (Theory2.whiskerLeft K α luRight))
          (Theory2.whiskerLeft K α c₀))
        (Theory2.trans K
          (Theory2.trans K head (Theory2.associator K α γ δ))
          (Theory2.whiskerLeft K α c₀)) := by
    exact Theory3.transCongrLeft K hHead (Theory2.whiskerLeft K α c₀)
  exact Theory3.trans K hFactor
    (Theory3.trans K hHead'
      (Theory3.transAssoc K head
        (Theory2.associator K α γ δ)
        (Theory2.whiskerLeft K α c₀)))

/-- Public wrapper exposing the whole refl/target split once the remaining
left-unitor reduced triangle comparison has been established. -/
noncomputable def
    reductionSeq_comp_associator_refl_targetWhiskerSplit_in_Theory3_of_leftUnitorTriangleComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hTri :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      let η := Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (Theory2.trans K
          (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
          (Theory2.symm K (Theory2.associator K α γ δ)))) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let head := Theory2.whiskerRight K
      (Theory2.whiskerLeft K α
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.trans K Aβ
        (Theory2.whiskerLeft K α
          (Theory2.trans K
            (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
            (Theory2.trans K
              (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
              (Theory2.trans K e
                (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))))
      (Theory2.trans K head T) := by
  simpa using
    (reductionSeq_comp_associator_refl_targetWhiskerSplit_in_Theory3_of_leftUnitorHeadComparison
      K α q r
      (reductionSeq_comp_associator_refl_leftUnitorHeadComparison_in_Theory3_of_triangleComparison
        K α q r hTri))

/-- Replacing the raw comparison `comp_in refl q` by the semantic left unitor
commutes with both the outer left whisker by `α` and the right whisker by the
tail path `r`. This isolates the bare-interface middle bridge between the
source-side `right` filler and the target-side `head` filler in the refl-tail
associator step. -/
noncomputable def reductionSeq_comp_associator_refl_rightHeadComparison_in_Theory3
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P) :
    let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
    let δ := reductionSeq_in_Theory1 K r
    let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
    let head := Theory2.whiskerRight K
      (Theory2.whiskerLeft K α
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
    Theory3 K right head := by
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let lu := Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)
  let δ := reductionSeq_in_Theory1 K r
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  let head := Theory2.whiskerRight K (Theory2.whiskerLeft K α lu) δ
  have hη :
      Theory3 K η lu := by
    simpa [η, lu, reductionSeq_leftUnitor_in_Theory2] using
      (reductionSeq_comp_leftUnitor_direct_in_Theory3 K q)
  have hLeft :
      Theory3 K
        (Theory2.whiskerLeft K α η)
        (Theory2.whiskerLeft K α lu) := by
    exact Theory3.whiskerLeftCongr K α hη
  simpa [right, head] using!
    (Theory3.whiskerRightCongr K hLeft δ)

/-- The smaller nested-whisker comparison
`assoc ; whiskerLeft (whiskerRight η δ) ; symm assoc ~ right`
already implies the target-side left-unitor head comparison, once the raw
`comp_in refl q` filler is replaced by the semantic left unitor using the bare
right-whisker congruence bridge above. -/
noncomputable def
    reductionSeq_comp_associator_refl_leftUnitorHeadComparison_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let luRight := Theory2.whiskerRight K
      (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ
    let head := Theory2.whiskerRight K
      (Theory2.whiskerLeft K α
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
    Theory3 K
      (Theory2.trans K
        (Theory2.associator K α β δ)
        (Theory2.whiskerLeft K α luRight))
      (Theory2.trans K head
        (Theory2.associator K α γ δ)) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let Aβ := Theory2.associator K α β δ
  let Aγ := Theory2.associator K α γ δ
  let middle := Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ)
  let luRight := Theory2.whiskerRight K
    (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) δ
  let luMiddle := Theory2.whiskerLeft K α luRight
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  let head := Theory2.whiskerRight K
    (Theory2.whiskerLeft K α
      (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
  have hWhisk :
      Theory3 K middle luMiddle := by
    have hInner :
        Theory3 K
          (Theory2.whiskerRight K η δ)
          luRight := by
      have hη :
          Theory3 K η
            (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q)) := by
        simpa [η, reductionSeq_leftUnitor_in_Theory2] using
          (reductionSeq_comp_leftUnitor_direct_in_Theory3 K q)
      exact Theory3.whiskerRightCongr K hη δ
    exact Theory3.whiskerLeftCongr K α hInner
  have hRight :
      Theory3 K right head := by
    simpa [η, δ, right, head] using
      (reductionSeq_comp_associator_refl_rightHeadComparison_in_Theory3 K α q r)
  have hShell0 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K Aβ luMiddle)
          (Theory2.symm K Aγ))
        right := by
    exact Theory3.trans K
      (Theory3.transAssoc K Aβ luMiddle (Theory2.symm K Aγ))
      (Theory3.trans K
        (Theory3.transCongrRight K Aβ
          (Theory3.transCongrLeft K (Theory3.symm K hWhisk) (Theory2.symm K Aγ)))
        hNested)
  have hShell :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K Aβ luMiddle)
          (Theory2.symm K Aγ))
        head := by
    exact Theory3.trans K hShell0 hRight
  have hHeadExpand :
      Theory3 K
        head
        (Theory2.trans K
          (Theory2.trans K head Aγ)
          (Theory2.symm K Aγ)) := by
    exact Theory3.symm K <| Theory3.trans K
      (Theory3.transAssoc K head Aγ (Theory2.symm K Aγ))
      (Theory3.trans K
        (Theory3.transCongrRight K head
          (Theory3.transRightCancel K Aγ))
        (Theory3.transReflRight K head))
  exact Theory3.transRightCancelCongr K (Theory2.symm K Aγ) <|
    Theory3.trans K hShell hHeadExpand

/-- The whole refl/target split also follows from the smaller nested-whisker
comparison alone; the additional left-unitor triangle hypothesis is no longer
needed once the bare right/head bridge is available. -/
noncomputable def
    reductionSeq_comp_associator_refl_targetWhiskerSplit_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let head := Theory2.whiskerRight K
      (Theory2.whiskerLeft K α
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.trans K Aβ
        (Theory2.whiskerLeft K α
          (Theory2.trans K
            (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
            (Theory2.trans K
              (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
              (Theory2.trans K e
                (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))))
      (Theory2.trans K head T) := by
  simpa using
    (reductionSeq_comp_associator_refl_targetWhiskerSplit_in_Theory3_of_leftUnitorHeadComparison
      K α q r
      (reductionSeq_comp_associator_refl_leftUnitorHeadComparison_in_Theory3_of_nestedWhiskerComparison
        K α q r hNested))

/-- The raw refl target leg can be rewritten as the comparison shell
`symm Aβ ; head ; T` already from the smaller nested-whisker comparison. This is
the exact right-half shell needed to compose with the source-side split via
`comparisonShellCompose_in_Theory3`. -/
noncomputable def
    reductionSeq_comp_associator_refl_targetHeadShell_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let head := Theory2.whiskerRight K
      (Theory2.whiskerLeft K α
        (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.whiskerLeft K α
        (Theory2.trans K
          (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
            (Theory2.trans K e
              (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r))))))
      (Theory2.trans K (Theory2.symm K Aβ)
        (Theory2.trans K head T)) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let Aβ := Theory2.associator K α β δ
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let target := Theory2.whiskerLeft K α
    (Theory2.trans K
      (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
      (Theory2.trans K
        (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
        (Theory2.trans K e
          (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
  let head := Theory2.whiskerRight K
    (Theory2.whiskerLeft K α
      (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
  let T := Theory2.trans K
    (Theory2.associator K α γ δ)
    (Theory2.whiskerLeft K α c₀)
  have hTarget :
      Theory3 K
        (Theory2.trans K Aβ target)
        (Theory2.trans K head T) := by
    simpa [β, γ, δ, Aβ, c₀, e, head, T, target] using
      (reductionSeq_comp_associator_refl_targetWhiskerSplit_in_Theory3_of_nestedWhiskerComparison
        K α q r hNested)
  have hExpand :
      Theory3 K
        (Theory2.trans K Aβ
          (Theory2.trans K (Theory2.symm K Aβ)
            (Theory2.trans K head T)))
        (Theory2.trans K head T) := by
    exact Theory3.trans K
      (Theory3.symm K
        (Theory3.transAssoc K Aβ (Theory2.symm K Aβ)
          (Theory2.trans K head T)))
      (Theory3.trans K
        (Theory3.transCongrLeft K
          (Theory3.transRightCancel K Aβ)
          (Theory2.trans K head T))
        (Theory3.transReflLeft K (Theory2.trans K head T)))
  exact Theory3.transLeftCancelCongr K Aβ <|
    Theory3.trans K hTarget (Theory3.symm K hExpand)

/-- The refl target-side shell can also be packaged directly with the raw
right-whiskered comparison filler, not just the semantic left-unitor head.
This matches the source-side split from
`reductionSeq_comp_associator_refl_sourceWhiskerSplit_in_Theory3_of_nestedWhiskerComparison`
without needing an extra intermediate rewrite. -/
noncomputable def
    reductionSeq_comp_associator_refl_targetRightShell_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
    let Aβ := Theory2.associator K α β δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.trans K Aβ
        (Theory2.whiskerLeft K α
          (Theory2.trans K
            (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
            (Theory2.trans K
              (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
              (Theory2.trans K e
                (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))))
      (Theory2.trans K right T) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let Aβ := Theory2.associator K α β δ
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  let head := Theory2.whiskerRight K
    (Theory2.whiskerLeft K α
      (Theory2.leftUnitor K (reductionSeq_in_Theory1 K q))) δ
  let T := Theory2.trans K
    (Theory2.associator K α γ δ)
    (Theory2.whiskerLeft K α c₀)
  have hHeadShell :
      Theory3 K
        (Theory2.trans K Aβ
          (Theory2.whiskerLeft K α
            (Theory2.trans K
              (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
              (Theory2.trans K
                (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
                (Theory2.trans K e
                  (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))))
        (Theory2.trans K head T) := by
    simpa [β, γ, δ, Aβ, c₀, e, head, T] using
      (reductionSeq_comp_associator_refl_targetWhiskerSplit_in_Theory3_of_nestedWhiskerComparison
        K α q r hNested)
  exact Theory3.trans K hHeadShell
    (Theory3.transCongrLeft K
      (Theory3.symm K
        (reductionSeq_comp_associator_refl_rightHeadComparison_in_Theory3 K α q r))
      T)

/-- Splicing the source-side split directly to the matching raw right-half
target leg yields the explicit loop
`symm T ; symm right ; right ; T`. Unlike
`reductionSeq_comp_associator_refl_theoryWhiskerLeft_in_Theory3`, this keeps the
split composite visible, which is the exact form needed when comparing other
refl-specialized shells against the same loop. -/
noncomputable def
    reductionSeq_comp_associator_refl_splitLoop_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
    let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
    let δ := reductionSeq_in_Theory1 K r
    let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let T := Theory2.trans K
      (Theory2.associator K α γ δ)
      (Theory2.whiskerLeft K α c₀)
    let target := Theory2.whiskerLeft K α
      (Theory2.trans K
        (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
        (Theory2.trans K
          (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
          (Theory2.trans K e
            (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
    Theory3 K
      (Theory2.trans K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
        target)
      (Theory2.trans K (Theory2.symm K T)
        (Theory2.trans K (Theory2.symm K right)
          (Theory2.trans K right T))) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let Aβ := Theory2.associator K α β δ
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let T := Theory2.trans K
    (Theory2.associator K α γ δ)
    (Theory2.whiskerLeft K α c₀)
  let sourceShell := Theory2.trans K
    (Theory2.symm K T)
    (Theory2.trans K (Theory2.symm K right) Aβ)
  let target := Theory2.whiskerLeft K α
    (Theory2.trans K
      (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
      (Theory2.trans K
        (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
        (Theory2.trans K e
          (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
  have hSource :
      Theory3 K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
        sourceShell := by
    simpa [β, η, γ, δ, Aβ, right, c₀, T, sourceShell] using!
      (reductionSeq_comp_associator_refl_sourceWhiskerSplit_in_Theory3_of_nestedWhiskerComparison
        K α q r hNested)
  have hTarget :
      Theory3 K
        (Theory2.trans K Aβ target)
        (Theory2.trans K right T) := by
    simpa [β, η, γ, δ, Aβ, right, c₀, e, T, target] using
      (reductionSeq_comp_associator_refl_targetRightShell_in_Theory3_of_nestedWhiskerComparison
        K α q r hNested)
  have h0 :
      Theory3 K
        (Theory2.trans K
          (Theory2.whiskerLeft K α
            (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
          target)
        (Theory2.trans K sourceShell target) := by
    exact Theory3.transCongrLeft K hSource target
  have h1 :
      Theory3 K
        (Theory2.trans K sourceShell target)
        (Theory2.trans K
          (Theory2.symm K T)
          (Theory2.trans K
            (Theory2.trans K (Theory2.symm K right) Aβ)
            target)) := by
    exact Theory3.transAssoc K
      (Theory2.symm K T)
      (Theory2.trans K (Theory2.symm K right) Aβ)
      target
  have h2 :
      Theory3 K
        (Theory2.trans K
          (Theory2.symm K T)
          (Theory2.trans K
            (Theory2.trans K (Theory2.symm K right) Aβ)
            target))
        (Theory2.trans K
          (Theory2.symm K T)
          (Theory2.trans K
            (Theory2.symm K right)
            (Theory2.trans K Aβ target))) := by
    exact Theory3.transCongrRight K
      (Theory2.symm K T)
      (Theory3.transAssoc K (Theory2.symm K right) Aβ target)
  have h3 :
      Theory3 K
        (Theory2.trans K
          (Theory2.symm K T)
          (Theory2.trans K
            (Theory2.symm K right)
            (Theory2.trans K Aβ target)))
        (Theory2.trans K
          (Theory2.symm K T)
          (Theory2.trans K
            (Theory2.symm K right)
            (Theory2.trans K right T))) := by
    exact Theory3.transCongrRight K
      (Theory2.symm K T)
      (Theory3.transCongrRight K (Theory2.symm K right) hTarget)
  exact Theory3.trans K h0
    (Theory3.trans K h1
      (Theory3.trans K h2 h3))

/-- The canonical loop shape `symm T ; symm right ; right ; T` contracts by pure
associativity and cancellation. This is the final algebraic step behind the
refl-specialized split-loop frontier. -/
noncomputable def Theory3.transSymmDoubleLoopCancel
    (K : ExtensionalKanComplex) {L M : Term}
    {α β γ : Theory1 K L M}
    (T : Theory2 K α β) (right : Theory2 K γ α) :
    Theory3 K
      (Theory2.trans K (Theory2.symm K T)
        (Theory2.trans K (Theory2.symm K right)
          (Theory2.trans K right T)))
      (Theory2.refl K β) := by
  have hInner0 :
      Theory3 K
        (Theory2.trans K (Theory2.symm K right)
          (Theory2.trans K right T))
        (Theory2.trans K
          (Theory2.trans K (Theory2.symm K right) right)
          T) := by
    exact Theory3.symm K (Theory3.transAssoc K (Theory2.symm K right) right T)
  have hInner1 :
      Theory3 K
        (Theory2.trans K
          (Theory2.trans K (Theory2.symm K right) right)
          T)
        (Theory2.trans K (Theory2.refl K α) T) := by
    exact Theory3.transCongrLeft K (Theory3.transLeftCancel K right) T
  have hInner2 :
      Theory3 K
        (Theory2.trans K (Theory2.refl K α) T)
        T := by
    exact Theory3.transReflLeft K T
  have hInner :
      Theory3 K
        (Theory2.trans K (Theory2.symm K right)
          (Theory2.trans K right T))
        T := by
    exact Theory3.trans K hInner0 (Theory3.trans K hInner1 hInner2)
  exact Theory3.trans K
    (Theory3.transCongrRight K (Theory2.symm K T) hInner)
    (Theory3.transLeftCancel K T)

/-- After splicing the refl source and target halves, the remaining explicit loop
already contracts on the bare interface without any additional coherence
axioms. -/
noncomputable def
    reductionSeq_comp_associator_refl_splitLoopContract_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let δ := reductionSeq_in_Theory1 K r
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let target := Theory2.whiskerLeft K α
      (Theory2.trans K
        (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
        (Theory2.trans K
          (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
          (Theory2.trans K e
            (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
    Theory3 K
      (Theory2.trans K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
        target)
      (Theory2.refl K
        (Theory1.comp K α
          (reductionSeq_in_Theory1 K (ReductionSeq.concat q r)))) := by
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
  let δ := reductionSeq_in_Theory1 K r
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let T := Theory2.trans K
    (Theory2.associator K α γ δ)
    (Theory2.whiskerLeft K α c₀)
  let target := Theory2.whiskerLeft K α
    (Theory2.trans K
      (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
      (Theory2.trans K
        (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
        (Theory2.trans K e
          (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
  exact Theory3.trans K
    (reductionSeq_comp_associator_refl_splitLoop_in_Theory3_of_nestedWhiskerComparison
      K α q r hNested)
    (by
      simpa [η, γ, δ, right, c₀, e, T] using!
        (Theory3.transSymmDoubleLoopCancel K T right))

/-- The normalized refl split loop compares directly with the semantic left
whisker of the base refl associator shell. Both are loops at the same
right-associated endpoint, and both now contract on the bare interface. -/
noncomputable def
    reductionSeq_comp_associator_refl_splitLoop_to_theoryWhiskerLeft_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let δ := reductionSeq_in_Theory1 K r
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let target := Theory2.whiskerLeft K α
      (Theory2.trans K
        (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
        (Theory2.trans K
          (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
          (Theory2.trans K e
            (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
    Theory3 K
      (Theory2.trans K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r))
        target)
      (Theory2.whiskerLeft K α
        (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.refl M) q r)) := by
  have hWhisk :
      Theory3 K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.refl M) q r))
        (Theory2.refl K
          (Theory1.comp K α
            (reductionSeq_in_Theory1 K (ReductionSeq.concat q r)))) := by
    let hEq :
        congrArg (fun δ => Theory1.comp K α δ)
          (congrArg (fun t => reductionSeq_in_Theory1 K t)
            (ReductionSeq.concat_assoc (ReductionSeq.refl M) q r)) = rfl := by
      exact Subsingleton.elim _ _
    exact Theory3.trans K
      (Theory3.whiskerLeftCongrOfEq K α
        (congrArg (fun t => reductionSeq_in_Theory1 K t)
          (ReductionSeq.concat_assoc (ReductionSeq.refl M) q r))
        (reductionSeq_comp_associator_refl_in_Theory3 K q r))
      (Theory3.ofEq K (by
        cases hEq
        rfl))
  exact Theory3.trans K
    (reductionSeq_comp_associator_refl_splitLoopContract_in_Theory3_of_nestedWhiskerComparison
      K α q r hNested)
    (Theory3.symm K hWhisk)

/-- Canceling the common source-side whisker from the split-loop comparison
isolates the normalized target leg against the semantic middle-and-target tail
of the whiskered reflexive associator shell. -/
noncomputable def
    reductionSeq_comp_associator_refl_target_to_theoryWhiskerTail_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let δ := reductionSeq_in_Theory1 K r
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
    let target := Theory2.whiskerLeft K α
      (Theory2.trans K
        (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
        (Theory2.trans K
          (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
          (Theory2.trans K e
            (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
    Theory3 K
      target
      (Theory2.trans K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_in_Theory2 K (ReductionSeq.refl M) q r))
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_target_in_Theory2 K (ReductionSeq.refl M) q r))) := by
  let source := Theory2.whiskerLeft K α
    (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r)
  let middle := Theory2.whiskerLeft K α
    (reductionSeq_associator_in_Theory2 K (ReductionSeq.refl M) q r)
  let tail := Theory2.whiskerLeft K α
    (reductionSeq_associator_target_in_Theory2 K (ReductionSeq.refl M) q r)
  let shell := Theory2.whiskerLeft K α
    (reductionSeq_associator_shell_in_Theory2 K (ReductionSeq.refl M) q r)
  let δ := reductionSeq_in_Theory1 K r
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let target := Theory2.whiskerLeft K α
    (Theory2.trans K
      (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
      (Theory2.trans K
        (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
        (Theory2.trans K e
          (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
  have hWhiskExpand0 :
      Theory3 K shell
        (Theory2.trans K source
          (Theory2.whiskerLeft K α
            (Theory2.trans K
              (reductionSeq_associator_in_Theory2 K (ReductionSeq.refl M) q r)
              (reductionSeq_associator_target_in_Theory2 K (ReductionSeq.refl M) q r)))) := by
    simpa [shell, source, reductionSeq_associator_shell_in_Theory2] using
      (Theory3.whiskerLeftTrans K α
        (reductionSeq_associator_source_in_Theory2 K (ReductionSeq.refl M) q r)
        (Theory2.trans K
          (reductionSeq_associator_in_Theory2 K (ReductionSeq.refl M) q r)
          (reductionSeq_associator_target_in_Theory2 K (ReductionSeq.refl M) q r)))
  have hWhiskExpand1 :
      Theory3 K
        (Theory2.whiskerLeft K α
          (Theory2.trans K
            (reductionSeq_associator_in_Theory2 K (ReductionSeq.refl M) q r)
            (reductionSeq_associator_target_in_Theory2 K (ReductionSeq.refl M) q r)))
        (Theory2.trans K middle tail) := by
    simpa [middle, tail] using
      (Theory3.whiskerLeftTrans K α
        (reductionSeq_associator_in_Theory2 K (ReductionSeq.refl M) q r)
        (reductionSeq_associator_target_in_Theory2 K (ReductionSeq.refl M) q r))
  have hWhiskExpand :
      Theory3 K shell
        (Theory2.trans K source (Theory2.trans K middle tail)) := by
    exact Theory3.trans K hWhiskExpand0
      (Theory3.transCongrRight K source hWhiskExpand1)
  have hCompare :
      Theory3 K
        (Theory2.trans K source target)
        (Theory2.trans K source (Theory2.trans K middle tail)) := by
    exact Theory3.trans K
      (reductionSeq_comp_associator_refl_splitLoop_to_theoryWhiskerLeft_in_Theory3_of_nestedWhiskerComparison
        K α q r hNested)
      hWhiskExpand
  exact Theory3.transLeftCancelCongr K source hCompare

/-- The normalized right-hand refl shell can now be read directly as the
semantic whiskered tail `whiskerLeft α assocRest ; whiskerLeft α targetRest`,
without routing through the semantic left-unitor head. -/
noncomputable def
    reductionSeq_comp_associator_refl_rightShell_to_theoryWhiskerTail_in_Theory3_of_nestedWhiskerComparison
    (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hNested :
      let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
      let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K r
      Theory3 K
        (Theory2.trans K
          (Theory2.associator K α β δ)
          (Theory2.trans K
            (Theory2.whiskerLeft K α (Theory2.whiskerRight K η δ))
            (Theory2.symm K (Theory2.associator K α γ δ))))
        (Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ)) :
    let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
    let δ := reductionSeq_in_Theory1 K r
    let Aβ := Theory2.associator K α β δ
    let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
    let c₀ := reductionSeq_comp_in_Theory2 K
      (ReductionSeq.concat (ReductionSeq.refl M) q) r
    let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
    let T := Theory2.trans K
      (Theory2.associator K α
        (reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)) δ)
      (Theory2.whiskerLeft K α c₀)
    Theory3 K
      (Theory2.trans K (Theory2.symm K Aβ)
        (Theory2.trans K right T))
      (Theory2.trans K
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_in_Theory2 K (ReductionSeq.refl M) q r))
        (Theory2.whiskerLeft K α
          (reductionSeq_associator_target_in_Theory2 K (ReductionSeq.refl M) q r))) := by
  let β := Theory1.comp K (Theory1.refl K M) (reductionSeq_in_Theory1 K q)
  let δ := reductionSeq_in_Theory1 K r
  let Aβ := Theory2.associator K α β δ
  let η := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) q
  let c₀ := reductionSeq_comp_in_Theory2 K
    (ReductionSeq.concat (ReductionSeq.refl M) q) r
  let e := reductionSeq_comp_in_Theory2 K (ReductionSeq.refl M) (ReductionSeq.concat q r)
  let right := Theory2.whiskerRight K (Theory2.whiskerLeft K α η) δ
  let target := Theory2.whiskerLeft K α
    (Theory2.trans K
      (Theory2.associator K (Theory1.refl K M) (reductionSeq_in_Theory1 K q) δ)
      (Theory2.trans K
        (Theory2.whiskerLeft K (Theory1.refl K M) c₀)
        (Theory2.trans K e
          (reductionSeq_leftUnitor_shell_in_Theory2 K (ReductionSeq.concat q r)))))
  let T := Theory2.trans K
    (Theory2.associator K α
      (reductionSeq_in_Theory1 K (ReductionSeq.concat (ReductionSeq.refl M) q)) δ)
    (Theory2.whiskerLeft K α c₀)
  have hRightShell :
      Theory3 K
        (Theory2.trans K Aβ target)
        (Theory2.trans K right T) := by
    simpa [β, δ, Aβ, η, c₀, e, right, T, target] using
      (reductionSeq_comp_associator_refl_targetRightShell_in_Theory3_of_nestedWhiskerComparison
        K α q r hNested)
  have hExpand :
      Theory3 K
        target
        (Theory2.trans K (Theory2.symm K Aβ)
          (Theory2.trans K right T)) := by
    have hExpand0 :
        Theory3 K
          (Theory2.trans K Aβ
            (Theory2.trans K (Theory2.symm K Aβ)
              (Theory2.trans K right T)))
          (Theory2.trans K right T) := by
      exact Theory3.trans K
        (Theory3.symm K
          (Theory3.transAssoc K Aβ (Theory2.symm K Aβ)
            (Theory2.trans K right T)))
        (Theory3.trans K
          (Theory3.transCongrLeft K
            (Theory3.transRightCancel K Aβ)
            (Theory2.trans K right T))
          (Theory3.transReflLeft K (Theory2.trans K right T)))
    exact Theory3.transLeftCancelCongr K Aβ <|
      Theory3.trans K hRightShell (Theory3.symm K hExpand0)
  exact Theory3.trans K (Theory3.symm K hExpand)
    (reductionSeq_comp_associator_refl_target_to_theoryWhiskerTail_in_Theory3_of_nestedWhiskerComparison
      K α q r hNested)

/-- Refl-specialized inverse base theorem: a reduced WLWR right-half comparison
on a single leading inverse step already yields the full associator shell
comparison for that one-step path. -/
noncomputable def reductionSeq_comp_associator_stepInv_refl_in_Theory3_of_rightComparison
    (K : CoherentExtensionalKanComplex) {L M N P : Term}
    (s : BetaEtaStep M L) (q : ReductionSeq M N) (r : ReductionSeq N P)
    (hRight :
      let α := betaEtaStepInv_in_Theory1 K.toExtensionalKanComplex L M s
      let η := reductionSeq_comp_in_Theory2 K.toExtensionalKanComplex
        (ReductionSeq.refl M) q
      let γ := reductionSeq_in_Theory1 K.toExtensionalKanComplex
        (ReductionSeq.concat (ReductionSeq.refl M) q)
      let δ := reductionSeq_in_Theory1 K.toExtensionalKanComplex r
      Theory3 K.toExtensionalKanComplex
        (fun ρ =>
          K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.symmPath2
            (K.toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (γ ρ) (δ ρ)))) :
    Theory3 K.toExtensionalKanComplex
      (reductionSeq_associator_shell_in_Theory2 K.toExtensionalKanComplex
        (ReductionSeq.stepInv s (ReductionSeq.refl M)) q r)
      (Theory2.ofEq K.toExtensionalKanComplex
        (congrArg (fun u => reductionSeq_in_Theory1 K.toExtensionalKanComplex u)
          (ReductionSeq.concat_assoc (ReductionSeq.stepInv s (ReductionSeq.refl M)) q r))) := by
  let K0 := K.toExtensionalKanComplex
  let α := betaEtaStepInv_in_Theory1 K0 L M s
  let η := reductionSeq_comp_in_Theory2 K0 (ReductionSeq.refl M) q
  let δ := reductionSeq_in_Theory1 K0 r
  have hMidFront :
      let γ := reductionSeq_in_Theory1 K0
        (ReductionSeq.concat (ReductionSeq.refl M) q)
      Theory3 K0
        (fun ρ =>
          K0.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftWhiskerRightMidPath2
              (α ρ) (η ρ) (δ ρ)).toTriangle
            (K0.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K0.toReflexiveKanComplex.toKanComplex.pentagonWhiskerFrontPath2
            (α ρ) (γ ρ) (δ ρ)) := by
    simpa [α, η, δ] using
      (Theory3.whiskerLeftWhiskerRightPentagonWhiskerFrontComparisonFromTriangleComparison
        K0 α η δ hRight)
  have hTri :
      let β := Theory1.comp K0
        (reductionSeq_in_Theory1 K0 (ReductionSeq.refl M))
        (reductionSeq_in_Theory1 K0 q)
      let γ := reductionSeq_in_Theory1 K0
        (ReductionSeq.concat (ReductionSeq.refl M) q)
      Theory3 K0
        (fun ρ =>
          K0.toReflexiveKanComplex.toKanComplex.trianglePath2
            (K0.toReflexiveKanComplex.toKanComplex.associatorPath2
              (α ρ) (β ρ) (δ ρ)).toTriangle
            (K0.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
              (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
                (α ρ) (η ρ))
              (δ ρ)).toTriangle)
        (fun ρ =>
          K0.toReflexiveKanComplex.toKanComplex.transPath2
            (K0.toReflexiveKanComplex.toKanComplex.whiskerLeftPath2
              (α ρ)
              (K0.toReflexiveKanComplex.toKanComplex.whiskerRightPath2
                (η ρ) (δ ρ)))
            (K0.toReflexiveKanComplex.toKanComplex.symmPath2
              (K0.toReflexiveKanComplex.toKanComplex.associatorPath2
                (α ρ) (γ ρ) (δ ρ)))) := by
    simpa using
      (reductionSeq_comp_triangle_target_stepInv_in_Theory3 K0 s
        (ReductionSeq.refl M) q r hMidFront)
  have hHead :
      Theory3 K0
        (reductionSeq_associator_shell_in_Theory2 K0
          (ReductionSeq.stepInv s (ReductionSeq.refl M)) q r)
        (Theory2.whiskerLeft K0
          (betaEtaStepInv_in_Theory1 K0 L M s)
          (reductionSeq_associator_shell_in_Theory2 K0
            (ReductionSeq.refl M) q r)) :=
    reductionSeq_comp_associator_stepInvHead_from_triangle_in_Theory3 K s
      (ReductionSeq.refl M) q r hTri
  exact reductionSeq_comp_associator_stepInv_finish_in_Theory3 K0 s
    (ReductionSeq.refl M) q r
    (reductionSeq_comp_associator_refl_in_Theory3 K0 q r)
    hHead

end HigherLambdaModel.Lambda.ExtensionalKan
