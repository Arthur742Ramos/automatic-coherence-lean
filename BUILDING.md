# Building

Requirements: Git and [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` (Lean 4.35.0) and Mathlib in `lake-manifest.json` (tag `v4.35.0`, commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`).

```bash
lake exe cache get      # download prebuilt Mathlib
lake build              # builds AutomaticCoherence, Challenge and Solution
```

Do not run `lake update`: the manifest is the pinned dependency record. `Challenge.lean`
deliberately contains the submission hole; the proof is in `Solution.lean`.

To check the statement match, permitted axioms and proof against the bundled Lean kernel
locally, run `lake comparator --config comparator.json` on Linux with working Bubblewrap
user and network namespaces. This does not submit anything to Palomar.

To check the submitted theorem the way Palomar does, run the GitHub Actions workflow
**Palomar preflight** (`.github/workflows/palomar-preflight.yml`) on the commit to be
submitted. It calls Palomar's own pinned reusable workflow, which builds the project, runs
Comparator on `comparator.json` (only `propext`, `Quot.sound` and `Classical.choice` are
permitted) and checks the source and metadata rules.
