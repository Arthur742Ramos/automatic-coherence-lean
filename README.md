# Automatic Coherence in Higher λ-Models

Arthur Freitas Ramos, David Barros Hulak, and Ruy de Queiroz

## What the two theorems say

A Kan complex supplies a chosen filler for each horn. This does not make
the choices unique. Consequently, two composites with the same boundary
are not automatically the same simplex. The proofs establish higher cells
between specific composites formed using those choices.

* **Mixed front (FS1).** Start with a 2-cell between parallel paths. Whisker
  it on the left and right by composable paths. The chosen mixed front
  comparing the middle and right constructions forms a loop at the final
  vertex. That loop admits a 3-cell to the reflexive 2-cell.
* **Pentagon front (FS2).** Start with four composable paths. The chosen
  inner-right pentagon front is a 2-loop on the designated composite of
  the last three paths. It admits a 3-cell to the reflexive 2-cell there.

The Solution wraps each explicitly constructed 3-cell in Nonempty. Neither
statement takes a front contraction or a uniqueness principle as a
hypothesis. Challenge.lean is standalone and reconstructs the precise
chosen-filler operations; Solution.lean imports the underlying proofs
instead of importing the Challenge.

## Reproduce

Use the pinned Lean 4.36.0 toolchain and run lake build. The two intentional
holes are only in Challenge.lean. The Solution and its imported proof
modules require no external Lean packages. Comparator is configured to
match both theorem statements, including the exact definitions they depend
on. No definition bodies are left unspecified.

This snapshot covers the two fixed-filler results. The broader [Lean 4.24
development](https://github.com/Arthur742Ramos/automatic-coherence-lean/tree/1c09a9276181ed86e3980f0e7deecf7d9691734b)
also contains a separate ordinary realization–singular unit theorem; that
theorem is not part of this Comparator package.
