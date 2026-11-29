# Reproduce the verified Lean build

Use Linux x86-64 with Git, Bash, GNU coreutils, and Elan. The source is pinned to Lean 4.24.0 and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Lean 4.36 and the Palomar renderer are separate validation targets.

From a directory outside this repository:

```bash
git clone https://github.com/leanprover-community/mathlib4.git
git -C mathlib4 checkout --detach f897ebcf72cd16f89ab4577d0c826cd14afaafc7
elan toolchain install leanprover/lean4:v4.24.0
(cd mathlib4 && lake exe cache get)
```

From the root of this repository, set the absolute path to that checkout:

```bash
sha256sum -c INVENTORY_SHA256SUMS
UPSTREAM_MATHLIB_PROJECT=/absolute/path/to/mathlib4 \
  REPLAY_OUT="$(mktemp -d)" bash replay.sh
```

The replay validates the upstream revision and lockfile, compiles all 459 source modules, and runs the 15 audit files. The verified cold run found no `sorryAx` or custom axioms in the audited declarations. See [README.md](README.md) for the theorem scope and alternative cache setup.
