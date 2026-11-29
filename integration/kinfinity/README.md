# K∞ integration check

The root comparator package is intentionally standalone on Lean 4.36.0. This
separate integration check uses Lean 4.24.0, the toolchain of the pinned
[HigherLambdaModel source](https://github.com/Arthur742Ramos/HigherLambdaModel/tree/415ef023cfb40bceec920ede661e5f2fc68ae583).
Run `bash integration/kinfinity/check.sh` from any directory with a Lean 4.24
toolchain (or elan), curl, tar and Python 3. The check works in a new scratch
directory and does not edit the checkout. It only fetches the pinned source
snapshot. It does not fetch Mathlib or interchange binary proof objects
between Lean versions.

The script isolates the upstream names and adjusts only specific documented
Lean syntax and elaboration differences in this repository's source. All
transformed source is rebuilt locally. The upstream K∞ construction, its
continuous interpreter, and its separation theorems are not replaced by an
axiom, surrogate domain, or precompiled proof.

## What is checked

`KInfinityBridge.lean` builds the repaired model from the actual upstream
continuous reflection and reification maps. The exact application equation
is checked, and the proof of `kInfinity_interpret_matches_paper` covers every
term in every finite de Bruijn context on every valuation. Its joint
continuity construction uses continuous parameter families and avoids
postulating a countable product. The two established upstream witness
points are distinct, the interpretations of the two closed projections
differ, and front-seed completion keeps this model unchanged.

The native simplicial interface in this integration uses the same constant
carrier as the pinned upstream Lean formalization, not a new geometric
realization of the paper's K∞. The distinct witness **points** are not
distinct parallel **edges** in this carrier. The witness check records that
distinction rather than turning the separation theorem into an unsupported
claim about one-cells.

`ArchivedModel.lean` checks the exact two de Bruijn endpoint terms of the
paper's fixed span. Every original forward witness on that span has a
native semantic edge paired with its exact upstream K∞ representative.
The pairs agree exactly when their original rule classes agree. The
β/η pairs are distinct, but their edge projections coincide. A no-go
theorem proves that no decoder can recover the upstream representatives
from parallel edges alone in this model. The exact structural pentagon
is instantiated on four composable forward/backward tagged legs of
this span; it acts on the native edges, not on the extra vertex labels.
