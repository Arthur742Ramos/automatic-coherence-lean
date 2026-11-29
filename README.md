# Fixed-Filler Front Coherence for Kan Complexes

This dependency-free Lean 4.36.0 project formalizes two exact statements:

- **FS1:** The selected front loop of the native mixed-whiskering construction contracts.
- **FS2:** The selected front loop of the native pentagon construction contracts.

Both statements quantify over the original Kan-complex interface with arbitrary
chosen horn fillers. No filler-uniqueness axiom, extensionality condition, or
additional coherence structure is assumed. Each result is the inhabitation of its
specified type of 3-simplex witnesses. This project does not claim geometric
realization, a whole-paper theorem, or higher coherence beyond these statements.

`Challenge.lean` imports only the Lean distribution. Its shared prefix with
`Solution.lean` includes the original operations and front definitions rather
than trusting a project-local import. Only the two final Challenge theorem
bodies are intentionally omitted. Solution builds with none omitted, and its two
witnesses use the checked native horn constructions. The Comparator has no
definition holes; it compares the definitions in both theorem statements
transitively. Standard Lean axioms only are permitted.

The original chosen-front source is the independently checked native v4 Lean
4.24.0 snapshot. This compact port uses Lean 4.36.0's documented proof
elaboration options and `simpa ... using!` compatibility syntax without changing
the mathematical operations. The native original model and the compact model
have independently verified identical front simplex values and mutually
convertible Path3 witnesses under their canonical fieldwise repackaging.

To reproduce the ordinary build with the declared Lean release:

```sh
lake build
```

For the protected verification on a compatible Linux runner, use the official
Palomar Template Comparator invocation with the toolchain's NanoDa and con-ron
kernels. No Mathlib cache retrieval is needed; the manifest has no packages.


This is the combined mathematical build. For registry rendering, use the
two smaller projects in [fs1](fs1) and [fs2](fs2), each with its own
Challenge, Solution, Comparator configuration, and metadata. They retain
both results across two entries; the earlier combined rendering exceeded
Palomar's per-file HTML limit.

The broader [Lean 4.24 archive](https://github.com/Arthur742Ramos/automatic-coherence-lean/tree/1c09a9276181ed86e3980f0e7deecf7d9691734b)
contains the original fixed-filler development and additional results.
