# Automatic Coherence for Fixed Kan Path Operations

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
give a concrete source for an admissible object algebra. The bridge from that
construction to the revised joint-admissibility interface is not included.
The upstream equality-path packaging is not evidence of distinct parallel
semantic edges.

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
The previous revision's protected Comparator receipt does not apply to this
branch. Registry rendering, editorial screening and acceptance are not asserted.
