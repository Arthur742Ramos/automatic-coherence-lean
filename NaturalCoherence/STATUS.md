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

### 5. Fixed-dimension obstruction (follow-up branch `claude/fixed-dim-obstruction`)

Reusable infrastructure:

- `BoundaryDesc.lean`: `∂Δ[n]` as a multicoequalizer (`boundary.isColimit`), compatible face
  families `boundary.IsCompatible` and gluing `IsCompatible.desc`, with `ι_desc`.
- `Spheres.lean`, for a Kan complex `Z` (no geometric realization is used):
  - `FreelyNull b`: `b : ∂Δ[n] ⟶ Z` lies in the component of a constant map in
    `π₀ Fun(∂Δ[n], Z)`. `homotopy_extension` and `extends_iff_freelyNull`: `b` extends to
    `Δ[n]` iff `b` is freely null.
  - `HomotopyClasses Z n x`: pointed `n`-spheres `PtSimplex Z n x` modulo
    `PtSimplex.RelStruct₀` (equivalence closure). This is the set `π_n(Z, x)`. No group
    structure is defined. `subsingleton_homotopyClasses_iff`: it is trivial iff every pointed
    sphere is `RelStruct₀`-related to the constant one.
  - `extends_iff_pointed`: for `n ≥ 1`, a boundary extends iff the pointed sphere obtained by
    moving it along a horn filler is null. `forall_extends_iff_subsingleton`: every
    `b : ∂Δ[n+2] ⟶ Z` extends iff `π_(n+1)(Z, x)` is trivial at every vertex `x`.
  - `extends_zero_iff` (n = 0: `Z` has a vertex), `extends_one_iff` (n = 1: the two endpoints
    lie in one component of `Z`), `forall_extends_one_iff`.

Bridge with standard weak contractibility (`FixedDim.lean`):

- `KanHomotopicallyTrivial Z`: `Z` is nonempty, `π₀ Z` is a subsingleton and every
  `HomotopyClasses Z (n+1) x` is a subsingleton. `isContractibleKan_iff_homotopicallyTrivial`.
- `IsWeakEquivToPoint A`: some anodyne mono `A ⟶ Z` into a Kan complex has `Z`
  homotopically trivial. That is, `A ⟶ Δ[0]` induces isomorphisms on `π₀` and on all
  combinatorial homotopy sets of a fibrant replacement.
  `weaklyContractible_iff_isWeakEquivToPoint` proves that this is equivalent to the
  mapping-space test `WeaklyContractible A`. `IsWeakEquivToPoint.homotopicallyTrivial` shows the
  choice of replacement does not matter.
  This concerns the simplicial set `A` (combinatorial homotopy groups of a Kan replacement). It
  says nothing about contractibility of `|A|`.

Natural fillers in a fixed dimension `n`. Each statement concerns one `n` only:

- `exists_naturalFiller_iff_freelyNull`: a uniform `n`-boundary `b` has a strictly natural
  filler iff `b`, as a map `∂Δ[n] ⟶ U F A`, is freely null.
- `exists_naturalFiller_iff_pointed`: equivalently, for `n ≥ 1`, the associated pointed sphere
  is null.
- `forall_exists_naturalFiller_iff_homotopyClasses`: all uniform `(n+2)`-boundaries fill iff
  `π_(n+1)(U F A, x)` is trivial at every vertex `x`.
  `forall_exists_naturalFiller_iff_homotopyClasses_unit`: it suffices to check the vertices
  `η a` coming from the input.
- `exists_naturalFiller_zero_iff`, `nonempty_vertices_of_free`: in dimension `0`, a filler
  exists iff `A` is nonempty.
- `exists_naturalFiller_one_iff`, `forall_exists_naturalFiller_one_iff`: in dimension `1`,
  stated in `U F A`.
- `mapπ₀_unit_bijective`: the unit induces a bijection `π₀ A ≃ π₀ (U F A)`.
  `exists_naturalFiller_unit_one_iff`: the boundary `(η a₀, η a₁)` fills iff `a₀` and `a₁` lie
  in one component of `A`. `forall_exists_naturalFiller_one_iff_input`: all uniform
  `1`-boundaries fill iff `π₀ A` is a subsingleton (vacuously true for empty `A`, which has
  no uniform boundaries).

The circle (`Circle.lean`):

- `circle`: `Δ[1]` with its endpoints glued (a pushout). `BZ`: an explicit Kan complex of
  integer `1`-cocycles (`kanComplex_BZ`, horn filling by `Cocycle.glue`), with
  `circle.toBZ` sending the loop to `1`.
- `circleBoundary`: the uniform `2`-boundary with faces `(e, e, ℓ)` (constant edge twice,
  loop). `not_exists_naturalFiller_circleBoundary`: it has no strictly natural filler.
  `not_weaklyContractible_circle`.
- `forall_exists_naturalFiller_circle_three_iff`: all uniform `3`-boundaries over the circle
  fill **iff** `π₂(U F circle, x)` is trivial at every vertex. This only reduces the claim.
  The vanishing of `π₂` for the free Kan replacement of the circle is **not** proved, so
  "all uniform 3-boundaries over the circle extend" is still open here.

## What remains

- **Mathlib weak equivalences.** `WeaklyContractible` is the Kan-test definition. Once Mathlib
  has the Kan–Quillen weak equivalences, show they agree with it (e.g. `A ⟶ Δ[0]` is a weak
  equivalence iff `WeaklyContractible A`). The comparison with combinatorial homotopy sets of a
  Kan replacement is `weaklyContractible_iff_isWeakEquivToPoint`. No comparison with
  topological homotopy groups or with `|A|` is formalized.
- **Circle, dimension 3.** `π₂` of `U F circle` (equivalently of any Kan replacement of the
  circle) is not shown to vanish. A proof would need, e.g., the universal cover or a
  computation through `BZ`, i.e. that `circle ⟶ BZ` is a weak equivalence.
- **Group structure.** `HomotopyClasses` is only a set. The criteria use triviality, which
  needs no group law. Composition, abelianness for `n ≥ 2` and the action of `π₁` are absent.
- **Free nullity versus pointed nullity.** The equivalence used is per boundary (move along a
  horn filler, then test). There is no general statement about free homotopy classes of
  spheres as `π₁`-orbits.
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
