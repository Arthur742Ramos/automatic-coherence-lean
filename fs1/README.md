# Mixed-Whiskering Front Coherence for Kan Complexes

This Lean 4.36.0 submission candidate contains one exact result, **FS1**:
the chosen mixed front loop in a bare Kan complex with arbitrary chosen
horn fillers contracts. The proof constructs its actual simplicial witness.
There is no uniqueness, extra coherence assumption, or geometric-reflection
claim. The original and compact constructions agree on the exact front simplex
and permit witness conversion both ways under canonical model repackaging.

`Challenge.lean` declares the original chosen operations and imports only Lean.
Only its final theorem is a deliberate hole; `Solution.lean` has none.
Comparator lists no definition holes. This stands separately from the other
front contraction because rendering them together exceeds the HTML limit.

Reproduce the Lean check with `lake build` on the pinned release. Use Palomar's
protected Checker and bundled NanoDa/con-ron on a compatible Linux runner.
This source package has no external dependency.

The broader [Lean 4.24 archive](https://github.com/Arthur742Ramos/automatic-coherence-lean/tree/1c09a9276181ed86e3980f0e7deecf7d9691734b)
contains the original fixed-filler development and additional results.
