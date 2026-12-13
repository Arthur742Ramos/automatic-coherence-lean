# Natural coherence tranche: status

Lean 4.35.0, Mathlib `v4.35.0` (pinned in `lake-manifest.json`). This library is not a default
target and is not part of the Comparator selection. Build and check it with:

```bash
lake build NaturalCoherence
lake env lean NaturalCoherence/Audit.lean   # every listed declaration: propext, Classical.choice, Quot.sound
lake env lean NaturalCoherence/Tests.lean   # concrete instances of the exported theorems
```

There is no `sorry`, `admit`, custom axiom or `native_decide` in the tranche.

## What was already in checkpoint `f76f8f0`

- `ChosenKan`: chosen horn fillers, strict (choice-preserving) maps, forgetful `U`.
- `free`, `lift`, `lift_unique`, `adjunction`: the free chosen Kan complex `F ⊣ U`.
- `unit_anodyne`, `mono_unit`: the unit `A ⟶ U F A` is an anodyne monomorphism.
- `NatOp.equiv`, `naturalFillersEquiv`, `fiberSimplexEquiv`: natural families are simplices
  of `U F A`; natural fillers of a uniform boundary `b` are the simplices of the Kan fiber
  `fiber b` of restriction `Fun(Δ[n], UFA) ⟶ Fun(∂Δ[n], UFA)` over `b`.
- `fiber_contractible`, `exists_naturalFiller`: these still **assume** `IsContractibleKan (free A).X`.

## What this branch adds

### 1. General natural-filler theorem from weak contractibility (`WeakContractible.lean`)

Mathlib at this pin has fibrations, cofibrations and anodyne extensions for simplicial sets,
but no weak equivalences (the Quillen model structure is still a TODO upstream). So
`WeaklyContractible A` is defined by the standard Kan-complex test. For every Kan complex `Z`,
precomposition with `A ⟶ Δ[0]` must be a bijection `π₀ Fun(Δ[0], Z) → π₀ Fun(A, Z)`, stated
with Mathlib's `π₀`, internal hom and `pre`. This is a hypothesis on `A` alone.

- `isContractibleKan_free_of_surjective`: only the surjectivity half, tested on the single Kan
  complex `U F A`, makes `U F A ⟶ *` have the right lifting property against all monomorphisms.
  The proof uses Mathlib's pushout-product lemma (`anodyneExtensions_pushoutObjObjι'`), its
  Kan-fibration instance for restriction maps of mapping spaces, and `rlp_monomorphisms`.
  It also uses path lifting of `π₀` along Kan fibrations and `π₀`-injectivity of trivial
  fibrations, both proved here.
- `isContractibleKan_free`: `WeaklyContractible A → IsContractibleKan (free A).X`.
- `fiber_isContractibleKan`: the exact parameterized fiber statement. For every `n` and every
  uniform boundary `b`, `fiber b ⟶ *` lifts against all monomorphisms.
- `fiber_extend`: every `∂Δ[m]`-family of natural fillers extends to a `Δ[m]`-family.
- `nonempty_naturalFillers_zero`, `exists_naturalFiller_of_weaklyContractible`: existence at
  degree zero, both as a `0`-simplex of natural fillers and as a natural operation `ω` with
  `∂Δ[n].ι ≫ ω.op K x = b.eval K x` for all `K`, `x`.
- `exists_naturalFillers_one`: any two natural fillers are joined by a `1`-simplex of natural
  fillers, i.e. a natural homotopy.

### 2. Obstruction (`Obstruction.lean`)

- `weaklyContractible_iff_isContractibleKan_free`: the bridge is an equivalence.
- `exists_naturalFiller_iff`, `exists_naturalFiller_iff_nonempty`: `b` has a strictly natural
  filler iff `b` extends along `∂Δ[n] ⟶ Δ[n]` in `U F A`, iff `fiber b` has a vertex.
- `forall_exists_naturalFiller_iff`: every uniform boundary of every dimension has a strictly
  natural filler iff `A` is weakly contractible.
- `exists_boundary_without_naturalFiller`: otherwise some uniform boundary has none.
- `discKan`: discrete simplicial sets as chosen Kan complexes (all horns are constant).
- `not_exists_naturalFiller_twoPointBoundary`, `not_weaklyContractible_boundaryOne`: for the
  input `∂Δ[1]` (two points) the unit boundary has no strictly natural filler, witnessed in
  `discKan Bool`.

### 3. Strict versus ordinary naturality (`Ordinary.lean`)

Explicit assumptions. `OrdNatOp A S` is an operation on chosen Kan complexes that commutes with
**every** simplicial map `K.X ⟶ L.X`. `NatOp A S` only asks this for strict maps. Both are taken
in one fixed universe.

- `OrdNatOp.exists_factor`, `OrdNatOp.equiv`: ordinarily natural operations are exactly the maps
  `x ↦ s ≫ x` for `s : S ⟶ A`. The proof doubles `U F A` along `A` and uses that `SSet` is
  adhesive (Mathlib's `Adhesive.isPullback_of_isPushout_of_mono_left`).
- `strictHornFiller`: the chosen filler is a strictly natural filler of every horn.
- `exists_ordinaryHornFiller_iff`: a horn has an ordinarily natural filler iff the horn
  inclusion has a retraction.
- `horn_two_one_not_retract`: `Λ[2, 1] ⟶ Δ[2]` has no retraction.
- `not_exists_ordinaryFiller_horn_two_one`, `strict_not_ordinary_horn_two_one`: the inner
  `2`-horn has a strictly natural filler and no ordinarily natural one.

### 4. Examples (`Examples.lean`)

- `weaklyContractible_of_contraction`, `edgeOfMap`: a zigzag of homotopies `A ⊗ Δ[1] ⟶ A`
  from the identity to a constant map proves weak contractibility.
- `weaklyContractible_stdSimplex`: every `Δ[n]` is weakly contractible, by an explicit
  contraction onto the last vertex.
- `weaklyContractible_horn_two_one`: `Λ[2, 1]` is weakly contractible, by an explicit zigzag
  of two homotopies onto the vertex `1`.
- `horn_two_one_strict_vs_ordinary`: over the input `Λ[2, 1]` every uniform boundary has a
  contractible Kan complex of strictly natural fillers, while the horn has no ordinarily
  natural filler.

## What remains

- **Mathlib weak equivalences.** `WeaklyContractible` is the Kan-test definition. Once Mathlib
  has the Kan–Quillen weak equivalences, show they agree with it (e.g. `A ⟶ Δ[0]` is a weak
  equivalence iff `WeaklyContractible A`). Comparisons with homotopy groups or with
  contractibility of `|A|` are not formalized.
- **Correspondence with the manuscript.** The manuscript is private and is not in this
  repository, so this branch does not map its numbered statements to Lean names. The
  "nonretracting inner 2-horn" example is formalized as above: no retraction
  `Δ[2] ⟶ Λ[2, 1]`, so no ordinarily natural filler. Strict natural fillers exist for every
  boundary over `Λ[2, 1]`. If the manuscript means a different formulation, it still needs to
  be checked.
- **Other horns.** Non-retraction is proved only for `Λ[2, 1]`. The general criterion
  `exists_ordinaryHornFiller_iff` covers every horn; other horns' retractions are not decided.
- **Ordinary naturality over unstructured Kan complexes.** `OrdNatOp` ranges over chosen Kan
  complexes with all simplicial maps. Since every Kan complex admits a filler choice
  (`ChosenKan.ofKanComplex`), this is the natural reading, but no separate statement for bare
  Kan complexes is given.
- The default targets and the Comparator selection are unchanged. Only `lake build
  NaturalCoherence`, the audit and the tests were rerun for this branch.
