# Automatic Coherence in Extensional Kan Lambda Models

The original front-seed sufficiency theorem assumed that an extensional Kan
lambda model carried two additional coherence witnesses. The first open
problem in [Section 9.3 of the earlier paper](https://arxiv.org/html/2604.12981v1)
asked whether these witnesses follow from the extensional Kan model itself.

This formalization verifies two statements:

1. **Model-preserving completion.** Every extensional Kan lambda model admits
   a front-seed coherent extension whose projection is exactly the input.
2. **Semantic pentagon without front seeds.** For any four composable
   βη reduction sequences interpreted in the input model, there is a semantic
   3-cell between the two structural pentagon composites of associators and
   whiskering. There is no additional coherence assumption.

The mixed and pentagon front contractions are ingredients of the proof, not
the statements selected for comparison. The second result retains the
predecessor's actual interpretation and pentagon boundaries. The underlying
model is not replaced by an equivalent model. The result assumes an already
extensional lambda model with chosen Kan horn fillers; it says neither that
fillers are unique nor that all higher coherence is automatic.

The [original Lean 4.24 development](https://github.com/Arthur742Ramos/automatic-coherence-lean/tree/f9ffc52e142e0e6c71976547ca2c4dac3c181cbe)
is the mathematical source. These standalone modules retain the declarations
needed for the two statements and their proofs under Lean 4.36.0, using no
external Lean package dependencies. The Challenge names both research theorems and one supporting lemma,
`betaEtaStep_sound`. That lemma states semantic soundness of the original
βη step interpretation; it is proved in Solution and is not claimed as a new
research result. Its proof auxiliaries are kept in Solution. No definitions
are exempted from comparison.

## Verification status

Both research theorems and their supporting lemma pass Lean 4.36.0 with only
the standard axioms. The protected Comparator and registry rendering checks are pending; this branch is a candidate, not a submission.
