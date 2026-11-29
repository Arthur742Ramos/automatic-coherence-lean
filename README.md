# A Fixed-Filler Pentagon Comparison in Kan Complexes

The [submission account](PALOMAR.md) explains the two results selected in
`comparator.json`. The first discharges a specific missing comparison in a
prior pentagon criterion and compares the full original pentagon composites
for all four composable paths. The second proves
that the comparison can require a nondegenerate tetrahedron, even with
identity inputs, and gives two fillers for its indicated horn. Both
statements refer to the exact front chosen by the original operations.

## Separate λ-model integration

This research branch revises the object-level model used in the recorded
submission. The previous full function space forced the object type to be
a singleton. [The recorded submission branch](https://github.com/Arthur742Ramos/automatic-coherence-lean/tree/palomar-automatic-coherence-lean436)
keeps its original compared sources and records its completed protected check
and its mathematical limitation separately. This branch is not a resubmission.

## Verified revision

- Abstraction takes only endomaps satisfying the model's admissibility
  predicate. Application evaluates a coded admissible map, and the
  section and retract laws concern only those maps. The evaluator is
  specified by variable, application, and abstraction equations, not by
  pre-assumed βη soundness. The βη soundness proof is reconstructed.
- A constructor from jointly admissible valuation maps builds the evaluator
  by structural recursion. It preserves all underlying Kan data, including
  the selected fillers. Closed first and second projections separate on any
  instance with distinct objects. The original full-function assumption is
  independently proved to imply subsingleton objects.
- The two previous theorems are proved for the revised model. The underlying
  Kan theorem applies to arbitrary input paths. In particular the exact
  structural pentagon applies to arbitrary valuation-indexed semantic path
  families, not only to those produced by the canonical reduction interpreter.

## Research scope

The new admissibility interface is not an identification with the simplicial
internal hom. The [published K-infinity construction](https://doi.org/10.1093/jigpal/jzag021)
and [the Lean continuous-map inverse laws](https://github.com/Arthur742Ramos/HigherLambdaModel/blob/415ef023cfb40bceec920ede661e5f2fc68ae583/HigherLambdaModel/KInfinity/Properties.lean)
supply the concrete admissible object algebra used by the
[separate K∞ integration check](integration/kinfinity/README.md).
Lean 4.24 checks that the repaired evaluator agrees with the paper's
continuous evaluator on every finite context, that the two closed
projections denote distinct objects, and that front-seed completion leaves
this model unchanged.

On the paper's exact fixed span, the integration preserves the two original
β/η representative points and verifies the pentagon on four composable
tagged legs. The edge projections do not distinguish the two classes.
The formalized K∞ carrier is constant and its parallel paths are
subsingletons; a theorem rules out recovering the different original points
from those paths by any decoder. This is not an identification of the
representative points with actual simplicial 1-cells.

The existing syntax stores primitive steps in `Prop`, and its canonical path
interpreter uses degenerate edges. The arbitrary-path theorem does not impose
that choice. The separate tagged interface retains β vs. η and proves the
pentagon for any supplied forward and inverse edge realizations. It does not
retain redex positions or construct a concrete proof-sensitive model.
The mathematically relevant question is whether the two front seeds in
[Section 6 of the predecessor](https://arxiv.org/html/2604.12981v1#S6)
can be derived for its exact chosen operations even when fillers are
nonunique. The result is not new generic pentagon coherence or a claim of
all-dimensional coherence. The machine-checked Boolean-labelled Kan example shows the exact front
contraction is not a degeneracy, even for four identity paths. The front
triangle differs from the reflexive target; the constructed tetrahedron and
the zero tetrahedron both fill the same three-horn. This is a geometric
nondegeneracy result, not a nonzero homotopy class, a lambda model, or an
example of two distinct interpreted reductions. The revised branch is a
research artifact, not an editorially cleared research-note submission.

## Verification

Run `lake build` with the pinned Lean 4.36.0 toolchain. This builds the joint-admissibility, tagged-path and concrete Kan example audits.
The explicit axioms audits cover the selected results and the model repair.
The earlier standalone corrected λ-model proofs at
[`ea68343`](https://github.com/Arthur742Ramos/automatic-coherence-lean/commit/ea683439d24cf32c0ecb44bc8495100a4143a507)
passed their [hosted Comparator check](https://github.com/Arthur742Ramos/automatic-coherence-lean/actions/runs/46290996879/job/141434344538).
That receipt does not apply to the two newly selected geometric statements.
The opt-in K∞ build checks the integration at the original toolchain; it
is separate from the geometry-only Comparator. Registry rendering,
editorial screening and acceptance are not asserted.
