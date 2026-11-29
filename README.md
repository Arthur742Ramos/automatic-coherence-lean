# Automatic coherence: exact Lean 4.24 mathematical sources

**Authors:** Arthur Freitas Ramos, David Barros Hulak, and Ruy de Queiroz. See [citation metadata](CITATION.cff).

Source-only reproducibility bundle. Not a Palomar Challenge package, not a
Lean 4.36 port, not a registry submission. Contains no private manuscript,
attachments, compiled proof objects, package caches, or renderer artifacts.

## What the named audits cover

Actual all-dimensional ordinary simplicial homotopy equivalence of the
realization–singular unit for any Kan complex, including two native inverse
homotopies, exact source/target boundary lifting in every degree, and a
concrete degree-three test. The ordinary left-pinched endpoint comparison for
the actual unit is in universe zero, the scope of the original native API.

Bare-Kan FS1 and FS2 for the literal fixed recipes, without front-seed
assumptions; the actual geometric route/filler laws, nonempty and unital
equal-duration comparisons, and the actual geometric biequivalence (local
categorical equivalences and adjoint-equivalence essential surjectivity).
See AUDIT_ORDER and the exact individual audit sources.

## Reproduce at the original pin

1. Verify the archive and then its INVENTORY_SHA256SUMS and SOURCE_SHA256SUMS.
   HigherLambdaModel project provenance begins at base
   415ef023cfb40bceec920ede661e5f2fc68ae583; the three original Core helper
   declarations' separate visibility-only patch is recorded and already
   reflected in the bundled source. No need to apply that patch twice.
2. Install official Lean 4.24.0 x86-64, exact commit
   797c613eb9b6d4ec95db23e3e00af9ac6657f24b. Check out actual Mathlib
   f897ebcf72cd16f89ab4577d0c826cd14afaafc7 and materialize its dependencies
   from its unchanged revision-locked lake-manifest.json. The exact old
   campaign lock and config are supplied for historical provenance.
   All 69 direct external imports of this archive are from Mathlib;
   no extra application repo is required as an external dependency.
3. Build or obtain supported cached artifacts from that exact Mathlib pin
   for the modules in DIRECT_EXTERNAL_IMPORTS. Do not use another pin
   or run lake update against this archival bundle.
4. Set UPSTREAM_MATHLIB_PROJECT to that prepared checkout and REPLAY_OUT
   to a fresh writable directory. Run bash replay.sh. By default use the
   exact checkout's lake env. When upstream builds are kept in a separately
   pinned store, PINNED_UPSTREAM_BUILD_PATH may explicitly supply ONLY the
   matching Mathlib, standard dependency, and Lean theorem artifact roots;
   never include application proof objects in that search path. Replay
   verifies source and pin, rebuilds 459 local modules serially from exact
   source, and runs 15 named audit files.
5. Inspect the printed dependencies. Expected kernel set is propext,
   Classical.choice, Quot.sound, or a subset. The tripwire for sorryAx
   is not a substitute for inspecting exact theorem statements and audits.

A separate exact-toolchain Lean 4.36 port, review of the Challenge trust
surface, the supported protected verifier, and actual Verso rendering
are still required for any registry-readiness statement or submission.
