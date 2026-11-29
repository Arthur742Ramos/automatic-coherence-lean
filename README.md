# Automatic Coherence in Extensional Kan Lambda Models

**Scope correction.** This branch preserves a mechanically verified submission, not a solution for arbitrary nontrivial extensional Kan lambda models. Its `ReflexiveKanComplex` field maps onto the full set of object endofunctions. The eta equation and a diagonal argument force the object type to be a singleton. The checked 3-cell statements still concern the specified higher-cell data, but the semantic equality on objects is automatic. A replacement using the admissible endomorphism space requires new statements and verification.

The original front-seed sufficiency theorem assumed that an extensional Kan
lambda model carried two additional coherence witnesses. The first open
problem in [Section 9.3 of the earlier paper](https://arxiv.org/html/2604.12981v1)
asked whether these witnesses follow from the extensional Kan model itself.

Under that restricted model definition, the formalization verifies two statements:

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

At the recorded submission revision [`15dd7de10de3e21eee61ffd33e03a04f9c67f3d8`](https://github.com/Arthur742Ramos/automatic-coherence-lean/commit/15dd7de10de3e21eee61ffd33e03a04f9c67f3d8), the [protected Comparator job](https://github.com/Arthur742Ramos/automatic-coherence-lean/actions/runs/46278553819/job/141395285792) passed. Lean 4.36.0 checks both principal statements and the supporting lemma with only the standard axioms. The protected job verifies the submitted formal statements, not the adequacy of their model definition, research interest, or final registry acceptance. The local rendering preflight passed; no registry rendering or final acceptance is asserted here. The documentation correction does not change the compared files.
