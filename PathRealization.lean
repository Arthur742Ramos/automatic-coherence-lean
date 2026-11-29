module
public import Solution
@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

open HigherTerms

/-- A minimal proof-relevant rule tag. The tag survives proof irrelevance;
the payload still does not retain the redex position. -/
inductive TaggedStep : Term → Term → Type where
  | beta {M N : Term} : BetaStep M N → TaggedStep M N
  | eta {M N : Term} : EtaStep M N → TaggedStep M N

theorem TaggedStep.forget {M N : Term} : TaggedStep M N → BetaEtaStep M N
  | .beta h => .beta h
  | .eta h => .eta h

theorem TaggedStep.beta_ne_eta {M N : Term} (b : BetaStep M N) (e : EtaStep M N) :
    (TaggedStep.beta b : TaggedStep M N) ≠ TaggedStep.eta e := by
  intro h
  cases h

inductive TaggedReductionSeq : Term → Term → Type where
  | refl (M : Term) : TaggedReductionSeq M M
  | step {M N P : Term} : TaggedStep M N → TaggedReductionSeq N P → TaggedReductionSeq M P
  | stepInv {M N P : Term} : TaggedStep N M → TaggedReductionSeq N P → TaggedReductionSeq M P

def TaggedReductionSeq.forget {M N : Term} :
    TaggedReductionSeq M N → ReductionSeq M N
  | .refl M => .refl M
  | .step s rest => .step s.forget rest.forget
  | .stepInv s rest => .stepInv s.forget rest.forget

/-- Forward and inverse edge interpretations are supplied, not defined by
degeneracy. This interface assumes no law relating these choices. -/
structure TaggedEdgeRealization (K : ExtensionalKanComplex) where
  forward : ∀ {M N : Term}, TaggedStep M N → Theory1 K M N
  backward : ∀ {M N : Term}, TaggedStep M N → Theory1 K N M

noncomputable def TaggedEdgeRealization.sequence {K : ExtensionalKanComplex}
    (D : TaggedEdgeRealization K) {M N : Term} :
    TaggedReductionSeq M N → Theory1 K M N
  | .refl M => fun ρ => K.toKanComplex.reflPath (interpret K.toReflexiveKanComplex ρ M)
  | .step s rest => Theory1.comp K (D.forward s) (D.sequence rest)
  | .stepInv s rest => Theory1.comp K (D.backward s) (D.sequence rest)

/-- The pointwise pentagon uses the supplied tagged reduction paths,
including realizations that do not factor through object equality. -/
theorem TaggedEdgeRealization.pentagon {K : ExtensionalKanComplex}
    (D : TaggedEdgeRealization K) {A B C E F : Term}
    (p : TaggedReductionSeq A B) (q : TaggedReductionSeq B C)
    (r : TaggedReductionSeq C E) (s : TaggedReductionSeq E F) :
    Nonempty (∀ ρ : Valuation K.toReflexiveKanComplex,
      FixedRecipe.PentagonWitness K.toKanComplex
        (D.sequence p ρ) (D.sequence q ρ) (D.sequence r ρ) (D.sequence s ρ)) :=
  ⟨fun ρ => K.toKanComplex.pentagonWitness_native
      (D.sequence p ρ) (D.sequence q ρ) (D.sequence r ρ) (D.sequence s ρ)⟩

#print axioms TaggedStep.beta_ne_eta
#print axioms TaggedEdgeRealization.pentagon

end HigherLambdaModel.Lambda.ExtensionalKan
