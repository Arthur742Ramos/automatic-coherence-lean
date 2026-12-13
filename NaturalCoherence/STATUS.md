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
  (Resolved in section 6 below.)

### 6. The circle in dimension `≥ 3` (follow-up branch `claude/circle-pi2-and-recipes`, `CircleCover.lean`)

The proof goes through a universal cover. It does **not** prove that `circle ⟶ BZ` is a weak
equivalence, and it does not use `π₂` or any group structure.

- `fibration_of_horn`: a relative horn-lifting criterion for Kan fibrations.
- For a Kan complex `B` and a map `φ : B ⟶ BZ` (an integer `1`-cocycle on `B`):
  `Cover.P φ` is the explicit pullback `B ×_BZ EZ` with fibre `ℤ` (a simplex is a simplex of `B`
  and the integer label of its vertex `0`). `fibration_pr`, `kanComplex_P`.
- `Cover.M`: a twisted mapping object of sections over the cover, `fibration_Mpr`. A section of it
  over a contractible input, together with a walk along `ℤ` (`walkV`, `walkE`) driven by a
  loop of cocycle value `1` at an anodyne base point, gives `isContractibleKan_P`: if `A ⟶ B` is
  anodyne and `A` carries a loop `ℓ` with `φ ℓ = 1`, then `P φ` is a contractible Kan complex.
- `extends_of_isContractibleKan_P`: then every `∂Δ[k+3] ⟶ B` extends to `Δ[k+3]`.
  The sphere lifts to `P φ` because the cocycle restricted to `∂Δ[k+3]` (`k + 3 ≥ 3`) is a
  coboundary (`exists_third`, `glue_boundary`). It is filled there and pushed down.
- `BZ_extends`, `subsingleton_homotopyClasses_BZ`: the same for `BZ` itself (its higher classes
  are trivial).
- `circleCoc`: the extension `U F circle ⟶ BZ` of `circle.toBZ`. `coc_loop`: the loop has
  value `1`. `isContractibleKan_circleCover`: the universal cover of `U F circle` is contractible.
- **`forall_exists_naturalFiller_circle_three`**: every uniform `3`-boundary over the simplicial
  circle has a strictly natural filler. `exists_naturalFiller_circle`: the same in every dimension
  `k + 3`. `subsingleton_homotopyClasses_circle`, `subsingleton_homotopyClasses_two_circle`:
  `π_(k+2)(U F circle, η a)` is trivial. This is the right-hand side of
  `forall_exists_naturalFiller_circle_three_iff`.

### 7. Native recipe bridge and natural fixed-recipe tetrahedra (`Recipes.lean`)

- `ChosenKan.toNKan`: every chosen Kan complex is a native
  `HigherLambdaModel.Lambda.ExtensionalKan.KanComplex`. Native horns are glued into Mathlib horns
  and filled by the chosen filler. `ChosenKan.Hom.toN`: strict maps commute with native faces,
  degeneracies and fillers (`NKan.Hom`).
- `NKan.Hom.*_map`: preservation of the repository's fixed recipes, as used in the two boundaries:
  `compSimplex/compPath/compTriangle`, `reflPath`, `reflPath2`, `symmPath2`,
  `sourceDegenerateTriangle`, `triangleComparisonSimplex`, `trianglePath2`, `assocTriangle`,
  `associatorPath2`, `whiskerRightTriangle`, `whiskerRightPath2`, `whiskerLeftSimplex`,
  `whiskerLeftPath2`, `whiskerLeftWhiskerRightMidPath2`, `whiskerLeftCompTriangle`,
  `pentagonRightBackTriangle`, `pentagonInnerBackTriangle`, `pentagonInnerRightReflSimplex`,
  `pentagonInnerRightFrontPath2`. Each is stated at the level of simplices, with arbitrary target
  arguments whose simplices are the images.
- `NKan.Hom.mixedTet`, `NKan.Hom.pentagonPath3`: transported tetrahedra keep the exact recipe
  faces, in order `d₀, d₁, d₂, d₃`.
- For data `α, η, δ` (resp. `p, q, r, s`) in `U F A`, for any `A`:
  `mixedFiller K x` is a `Tetrahedron` of `K` with faces
  `reflPath2 (reflPath d)`, `symmPath2 (associatorPath2 α γ δ)`,
  `whiskerRightPath2 (whiskerLeftPath2 α η) δ`, `whiskerLeftWhiskerRightMidPath2 α η δ` at the
  transported data. `mixedFiller_strict` proves strict naturality, and
  `mixedBoundary_naturalFiller` proves that the uniform boundary `mixedBoundary` has a strictly
  natural filler (`IsNaturalFiller`, via `NatOp.equiv`) whose value at `(K, x)` is that
  tetrahedron. `pentagonFiller`, `pentagonFiller_strict` and `pentagonBoundary_naturalFiller`
  do the same for the inner-right pentagon `Path3` from `pentagonInnerRightFrontPath2 p q r s`
  to `reflPath2 (compPath q (compPath r s))`.
  The chosen composite faces are the recipes of each `K` itself and are not changed. The
  fillers come from the repository's own native constructions in `U F A`
  (`mixedNormalizedBoundary_native`, and `frontSeedFS2_native`, which uses choice), transported
  along the strict extensions.

### 8. Closing gaps (follow-up branch `claude/close-gaps`)

- **Every horn decided** (`Ordinary.lean`). `horn_not_retract`: `Λ[n + 2, i] ⟶ Δ[n + 2]` never
  has a retraction (it would fix two faces of the top simplex, hence the top simplex).
  `horn_one_retract`: `Λ[1, i]` is a retract. `exists_horn_retract_iff`: `Λ[n + 1, i]` is a
  retract iff `n = 0`. `exists_ordinaryHornFiller_iff_eq_zero`: a horn has an ordinarily natural
  filler iff it has dimension `1`. `strict_not_ordinary_horn`: for every horn of dimension `≥ 2`,
  the chosen filler is strictly natural and no strictly natural filler is ordinarily natural.
- **Representing shapes** (`Shapes.lean`). `MixedData`, `PathData`, and their shapes built from
  pushouts of standard simplices. `MixedData.equiv` and `PathData.equiv` give
  `(shape ⟶ X) ≃ data in X`. `MixedData.filler α η δ` and `PathData.filler p q r s` give, for
  **every** chosen Kan complex `K` and **all** native data of `K`, a `Tetrahedron` / `Path3` of
  `K` with the exact recipe faces in order. `filler_strict` shows that a strict map `g` sends the
  filler on the data to the filler on the transported data. `NKan.Hom.mixedTetOf` and
  `pentagonPath3Of` transport tetrahedra onto any target data whose simplices are the images.
- **More recipes** (`Recipes.lean`): preservation of `transPath2`, `invSimplex`, `invPath`,
  `rightInverseTriangle`, `rightInversePath2`, `reflPath3`, `transPath3`, `symmPath3`.
- **`circleCoc` is a weak equivalence** (`CircleWeq.lean`), in the combinatorial sense.
  - `wind`, `windClass`: the winding number of a loop, invariant under the homotopy relation.
  - If the cover `P φ` is contractible: `windClass_bijective` (`π₁(B, x) ≃ ℤ` at every vertex)
    and `subsingleton_π₀`. The homotopy between loops with equal winding number is built in
    the cover and projected.
  - `mapπ₁`, `windClass_mapπ₁`: functoriality of `π₁`.
  - `windClass_bijective_BZ`, `windClass_bijective_circle`.
  - `circleCoc_weakEquiv`: `circleCoc : U F circle ⟶ BZ` is a bijection on `π₀`, a bijection on
    `π₁` at every vertex, and the higher homotopy classes of both sides vanish at every vertex.

### 9. Constructor equations, combined unital decorated routes, strict naturality (follow-up branch `claude/unital-decorated-routes`)

Exact equations for the fixed constructors (`AutomaticCoherence/NativeGeometricConstructorEquations.lean`,
namespace `ConstructorEquations`). Each is solved for the realized track class, oriented as
"inverse source comparison, geometric operation, target comparison":
`identity`, `vertical`, `inverse` (+ `inverse_cancel_left/right[_path3]`), `comparison`
(first track inverted, then the second; `comparison_self`, `comparison_trans`, `comparison_swap`),
`whiskerLeft` / `whiskerRight` (conjugated by the chosen source and target composition tracks),
`associator` (with `assocSource`, `assocTarget` and the geometric `transAssoc`), `leftUnitor`,
`rightUnitor`, plus `whisker*_identity`, `whisker*_vertical`, `interchange_path3`, and
`path3_iff_class`.

Combined unital decorated routes (`AutomaticCoherence/EqualDurationUnitalDecorated.lean`,
namespace `EqualDuration.Unital`). These are neither the unit-free `FillerTrees.Decorated` theorem
nor the undecorated unital theorem. Words carry indexed labelled leaves `Expr.leaf p` and formal
units `Expr.unit`. A formal unit takes zero time (`len .unit = 0`). It is not the labelled degenerate
edge (`unit_ne_degenerate_leaf`). `Decorated` interleaves invertible structural steps (`Route`,
with unitors) and arbitrary parallel leaf actions (`Action`) in any fixed vertical
parenthesization. `selectedDecorated` uses only the fixed chosen constructors.
- `decorated_transport`, `decorated_normal_form`: `J(D) = (u T)⁻¹ ≫ timedDecorated D ≫ u U` in
  the common equal-duration reference coordinates (`uniform T`), empty words included.
- `decorated_classification`: same labelled endpoints, then one native `Path3` exists iff the
  transported tracks agree.
- `moveAction`, `decorated_single_leaf_track`, `decorated_single_leaf_path3`: normal form
  "one parallel leaf action, then one structural route".
- `uniform_eq_of_len_zero`, `uniform_leaf_empty`, `timed_empty`, `empty_word_coherent`.
- Consequences: `structural_insensitive`, `decorated_pentagon`, `decorated_triangle`,
  `decorated_interchange`, `decorated_leaves_comp`, `decorated_leaves_id`.
- Tests (`EqualDurationUnitalDecoratedTests.lean`): `interleaved_path3`, where units are
  interleaved with two nontrivial leaf actions, scheduled two ways, with a unit round trip.
  `loop_comparison`: a loop `H` between formal units gives a `Path3` iff `H` is `Path3`-trivial.
  `loop_no_path3`: the negative case. Also formal unit vs degenerate edge, and empty words.
  Axioms: `AuditEqualDurationUnitalDecorated.lean` (40 declarations, at most `propext`,
  `Classical.choice`, `Quot.sound`).

Strict naturality (`NaturalCoherence/UnitalStructural.lean`): `leftUnitorPath2_map`,
`rightUnitorPath2_map`; transport `mapExpr`/`mapRoute`/`mapAction`/`mapDecorated`; `edge_map`,
`selected_map`, `selectedLeaf_map`, `selectedDecorated_map`, `ChosenKan.selectedDecorated_strict`.
Every structural witness, leaf action and combined decorated route is preserved as a simplex by
maps that commute with faces, degeneracies and the chosen fillers, at the transported
representing data.

Not done in section 9:
- The `Path3`s given by `decorated_classification` are obtained by choice. Their strict naturality
  would need representing shapes and natural fillers (as for the mixed and pentagon boundaries in
  `Shapes.lean`) for every decorated boundary. This is not formalized.
- The negative test is conditional on a loop with nontrivial track class. No concrete Kan complex
  with a nontrivial realized `π₂` class is formalized here.
- No torsor/zero-detection bridge was attempted.

## What remains

- **Mathlib weak equivalences.** Not available at this Mathlib pin: the Kan–Quillen model
  structure is still an upstream TODO (`AnodyneExtensions/Basic.lean`). `WeaklyContractible` is
  the Kan-test definition. `circleCoc_weakEquiv` is stated through `π₀`, `π₁` and the
  combinatorial homotopy classes. Once Mathlib has the weak equivalences, two things remain:
  showing they agree with these definitions, and restating `circleCoc_weakEquiv` with them.
- **Topological realization.** Nothing compares `circle`, `U F circle` or `BZ` with `|S¹|` or
  with topological homotopy groups. That needs the comparison between the combinatorial
  homotopy groups of a Kan complex and those of its geometric realization (Milnor's theorem). It
  is not in Mathlib at this pin, and it is theorem-sized well beyond this tranche.
- **Group structure.** `HomotopyClasses` is only a set. The winding number identifies `π₁` of the
  circle and of `BZ` with `ℤ` as sets. Composition of loops is not formalized, so this is not a
  group isomorphism. Mathlib at this pin has `PtSimplex.MulStruct` but no group law. Abelianness
  for `n ≥ 2` and the action of `π₁` are also absent.
- **Fixed-recipe boundaries.** Two boundaries are treated: the mixed-whiskering normalized
  boundary and the inner-right pentagon front 3-cell. Preservation is proved for the recipes
  listed in sections 7–8. Any other recipe of the native interface (e.g. the full pentagon, the
  coinverse recipes) follows the same pattern but is not done.
- **Free nullity versus pointed nullity.** The equivalence used is per boundary (move along a
  horn filler, then test). There is no general statement about free homotopy classes of
  spheres as `π₁`-orbits.
- **Correspondence with the manuscript.** The manuscript is private and is not in this
  repository, so the Lean names are not mapped to its numbered statements.
- **Ordinary naturality over unstructured Kan complexes.** `OrdNatOp` ranges over chosen Kan
  complexes with all simplicial maps. Since every Kan complex admits a filler choice
  (`ChosenKan.ofKanComplex`), this is the natural reading, but no separate statement for bare
  Kan complexes is given.
- The default targets and the Comparator selection are unchanged. Only `lake build
  NaturalCoherence`, the audit and the tests were rerun. `NaturalCoherence` imports
  `AutomaticCoherence.NativeMixedShells` and `AutomaticCoherence.NativePentagonShells` (through
  `Recipes.lean`), so building it also builds those modules.
