# Natural coherence tranche: status

Lean 4.35.0, Mathlib `v4.35.0` (pinned in `lake-manifest.json`). This library is not a default
target and is not part of the Comparator selection. Build and check it with:

```bash
lake build NaturalCoherence
lake env lean NaturalCoherence/Audit.lean   # every listed declaration: propext, Classical.choice, Quot.sound
lake env lean NaturalCoherence/Tests.lean   # concrete instances of the exported theorems
lake env lean NaturalCoherence/FixedShellsAudit.lean  # sections 17-27, 29, 30, 32, 33, 35 and 38, checked with #guard_msgs
lake env lean NaturalCoherence/FixedShellsTests.lean  # sections 17-19 regression tests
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
- The negative test was conditional on a loop with nontrivial track class. It is now discharged
  unconditionally in the explicit `K(ℤ, 2)` of section 13 (`KZ2Kan.loop_no_path3`).
- The torsor/zero-detection bridge is now done in section 12.
### 10. Representing shapes, natural tetrahedra at arbitrary data, tracks (integrated from `claude/representing-shapes-tracks`)

Representing shapes (`RepresentingShapes.lean`). Everything is at universe `0`, like `Recipes.lean`.

- `weaklyContractible_of_anodyne`: weak contractibility moves along anodyne monomorphisms.
  `isIso_horn_ι_one` (`Λ[1, i] ≅ Δ[0]`), `anodyne_δ_zero_one` (vertex inclusions
  `Δ[0] ⟶ Δ[1]`) and `anodyne_δ_zero_two` (`δ₀ : Δ[1] ⟶ Δ[2]`, through Mathlib's
  `horn₂₂.isPushout` and `Λ[2, 2] ⟶ Δ[2]`).
- `Shape.glueEdge v j`: an edge glued to `X` along one vertex (a pushout); `desc`, `hom_ext`,
  `incidence`, and `glueEdge.weaklyContractible` (the old part includes anodynely).
- `Shape.Pinched`: `Δ[2]` with `d₀` collapsed (pushout of `δ₀` along `Δ[1] ⟶ Δ[0]`). `desc`
  from `σ` with `d₀ σ = s₀ c`; `incidence`; `hom_ext`; `Pinched.weaklyContractible`.
- **`Shape.Mixed`**: a left edge glued by its target to the source of the pinched triangle, and a
  right edge glued by its source to its target. `Mixed.equiv : (Mixed ⟶ Z) ≃ Mixed.Simplices Z`
  (edge `α`, triangle `σ`, edge `δ`, with `d₀ α = d₁ d₂ σ` and `d₀ σ = s₀ (d₁ δ)`).
  `Mixed.weaklyContractible`.
- **`Shape.Spine`**: the `4`-edge spine, as an iterated edge gluing. `Spine.equiv`: maps out of it
  are four composable edges. `Spine.weaklyContractible`. `Spine.toStdSimplex`: the map to `Δ[4]`
  with the edges `{0,1}, {1,2}, {2,3}, {3,4}` (a monomorphism: section 26).
- `ChosenKan.MixedData K` (native `α, η : Path2 β γ, δ`) and `ChosenKan.PentagonData K` (native
  composable `p, q, r, s`), with `ext` from the simplices.
  **`mixedEquiv : (Mixed ⟶ U K) ≃ MixedData K`**, **`spineEquiv : (Spine ⟶ U K) ≃
  PentagonData K`**.
- `ChosenKan.tetBoundary`: four native triangles with the tetrahedron incidences glued into
  `∂Δ[3] ⟶ U K` (via `BoundaryDesc`), with `ι_tetBoundary` (exact faces) and
  `boundary_eq_tetBoundary_iff`, `tetOfBoundary`, `nonempty_tetrahedron_iff`: a native
  tetrahedron with prescribed faces is exactly an extension of the glued boundary.
  `tetBoundary_comp`: naturality.

Natural tetrahedra at arbitrary data (`ShapeTetrahedra.lean`).

- `MixedData.map`, `PentagonData.map` (transport along strict maps), `mixedUniv`, `spineUniv`
  (universal data in `U F Mixed`, `U F Spine`). Evaluation lemmas `mixedUniv_map`,
  `spineUniv_map`: the strict extension of `x` carries the universal data to the data classified
  by `x`, as an equality of native data.
- `MixedData.boundary`, `PentagonData.boundary`: the prescribed boundaries **glued from the four
  recipe triangles**, with `boundary_face0 … boundary_face3` (order `d₀..d₃`) and
  `boundary_map` (naturality). `mixedGlued`, `pentagonGlued`: the uniform boundaries over the
  shapes, i.e. the glued boundary at the universal data. `mixedGlued_eval`,
  `pentagonGlued_eval`. `mixedGlued_eq_mixedBoundary`, `pentagonGlued_eq_pentagonBoundary`
  prove that these agree with the witness boundaries of section 7; the witness is not used to
  define them.
- `exists_naturalFiller_mixedGlued`, `exists_naturalFiller_pentagonGlued`: the general
  natural-filler theorem applied to the contractible shapes. `mixedWitnessOp`,
  `pentagonWitnessOp` with `isNaturalFiller_*`: explicit natural fillers from the native
  witnesses.
- For **any** natural filler `ω` (no uniqueness of choices is used): `mixedTetOf hω K D :
  MixedTet D` and `pentagonCellOf hω K D : PentagonCell D` have exactly the prescribed recipe
  faces at arbitrary native data `D` of every `K`. `mixedTetOf_strict`, `pentagonCellOf_strict`
  give strict naturality with the data transported. `mixed_natural_tetrahedra`,
  `pentagon_natural_cells` are the packaged statements. `mixedTetOf_witness`,
  `pentagonCellOf_witness`: for the explicit witnesses these are the fillers of section 7.

Composition, inverse, transport of tracks and the track criterion (`Tracks.lean`).

- `NKan.Hom.transPath2_simplex_map`, `invPath_simplex_map`, `rightInverseTriangle_simplex_map`,
  `coinvPath_simplex_map`. Since section 8 also has `transPath2_map` and `invPath_map`, the two
  forms are related by checked bridges in `ShapeBridges.lean` (section 11).
- `NKan.Hom.path3` (transport of `3`-cells), `NKan.Hom.vmap` (transport of track classes in the
  repository's `VerticalClasses.Hom`) with `vmap_identity`, `vmap_compose`, `vmap_inverse`.
  `NKan.transportTrack`: transport of a class along equalities of its boundary paths.
- `TrackCriterion.transportTetrahedron`: a `4`-horn filler, the converse of the repository's
  `tetrahedronPath3`. **`TrackCriterion.nonempty_tetrahedron_iff_track`**: given one tetrahedron
  with faces `γ, α, τ₂, τ₃` (`γ`, `α` being `2`-cells), a tetrahedron with faces `γ, β, τ₂, τ₃`
  exists iff the tracks of `α` and `β` agree.
- **`TrackCriterion.nonempty_tetrahedron_iff_hornTrack`**, with no reference tetrahedron:
  `hornTrack γ τ₂ τ₃` is face `1` of the chosen filler of the outer `3`-horn of `d₀ = γ`,
  `d₂ = τ₂`, `d₃ = τ₃` (`hornTetrahedron` realises it), and a tetrahedron with faces
  `γ, β, τ₂, τ₃` exists iff the track of `β` equals the track of `hornTrack γ τ₂ τ₃`.
  `MixedData.hornTrack_eq`: for the mixed recipe faces the track read off from `d₀, d₂, d₃` is the
  recipe track `symmPath2 (associatorPath2 α γ δ)`; `PentagonData.hornTrack_eq`: for the pentagon
  front faces it is the identity track.
- `MixedData.track_criterion`: at arbitrary native data `D`, the mixed tetrahedron with `d₁ = θ`
  (other faces the recipe faces) exists iff the track of `θ` is the recipe track
  `symmPath2 (associatorPath2 α γ δ)`. `MixedData.vmap_track`: along a strict map, the recipe track at `D`,
  transported, is the recipe track at the transported data. `MixedData.track_criterion_map` is
  the criterion at the transported data restated through `vmap_track`.
- `PentagonData.front_track`: the front `2`-cell has the identity track at all data.
  `PentagonData.track_criterion`, `PentagonData.vmap_front_track`.

### 11. Integration of the two representing-shape tranches (`ShapeBridges.lean`)

Sections 8 and 10 were developed independently. Both are kept, with every declaration, test and
audit line. The canonical interface is that of section 10 (`Shape.Mixed`, `Shape.Spine`, the
glued boundaries, contractibility). The raw interface of section 8 is related to it by checked
bridges:

- `MixedData.equivMixedSimplices : MixedData X ≃ Shape.Mixed.Simplices X`,
  `PathData.equivSpineSimplices : PathData X ≃ Shape.Spine.Simplices X`, and `classify`,
  `classify_comp` (natural in `X`).
- `MixedData.shapeIso : MixedData.shape ≅ Shape.Mixed`, `PathData.shapeIso : PathData.shape ≅
  Shape.Spine`, with `equiv_eq_classify` (the two classifications agree along the isomorphism).
- `WeaklyContractible.of_iso`, hence `MixedData.shape_weaklyContractible` and
  `PathData.shape_weaklyContractible`.
- `ChosenKan.mixedFillerOp`, `ChosenKan.pentagonFillerOp`: the section 8 fillers at the data
  classified by each map are natural operations, and `isNaturalFiller_mixedFillerOp`,
  `isNaturalFiller_pentagonFillerOp` prove that they are natural fillers of `mixedGlued`,
  `pentagonGlued`. `mixedTetOf_fillerOp`, `pentagonCellOf_fillerOp`: `mixedTetOf` and
  `pentagonCellOf` at these fillers return the section 8 fillers.
- The recipe lemmas `NKan.Hom.transPath2_simplex_map`, `invPath_simplex_map`,
  `rightInverseTriangle_simplex_map` (section 10) are now proved by the canonical
  `transPath2_map`, `invPath_map`, `rightInverseTriangle_map` (section 8); the tests check by
  `rfl` that the two names are the same theorem.
- In `Tests.lean`, the section 10 tests name `ChosenKan.MixedData` / `ChosenKan.PentagonData`
  explicitly, since the top-level `MixedData` of section 8 now shadows them.

### 12. Parallel comparison classes are a torsor for `π₂` of the carrier (`AutomaticCoherence/NativeGeometricPi2Torsor.lean`)

Namespace `HigherLambdaModel.Lambda.ExtensionalKan`. The existing native/geometric fixed-edge
bijection `KanComplex.realizedTrackClassEquiv` is reused; the group and the action are defined
independently of the comparison sets.

Geometric part (`Pi2Torsor`, any topological space `X`, parallel `p q : Path a b`):
- The group: `LoopPi2 a = FundamentalGroup (Path a a) (Path.refl a)`, and
  `pi2MulEquiv a : π_ 2 X a ≃* LoopPi2 a`, an explicit group isomorphism with Mathlib's
  `HomotopyGroup.Pi 2` (through `homotopyGroupEquivFundamentalGroup` and the homeomorphism
  `genLoopHomeoPath : Ω^{j ≠ i} X a ≃ₜ Path a a`).
- The action: `act γ θ = θ ≫ whiskerEnd q γ`, with `whiskerEnd q γ = λ⁻¹ ≫ horizontal γ (𝟙 q) ≫ λ`
  (`act_def`). `act_one`, `act_mul`, `act_comp_left`, `act_eq_whisker_left` (same action at the
  source, by interchange: `whisker_natural`).
- The nontrivial input: `whiskerEnd_bijective`. Postcomposition with `q` is an equivalence of hom
  categories of `pathBicategory` (`postEquivalence`, inverse: postcomposition with `q.symm`), so
  right whiskering is bijective on classes (`horizontal_right_bijective`).
- `act_free`, `act_transitive`, `existsUnique_act`. `diff θ' θ` (the unique element carrying `θ`
  to `θ'`), `diff_eq_one_iff : diff θ' θ = 1 ↔ θ' = θ`, `diff_trans`, `diff_self`, `diff_symm`.
  `refEquiv θ : LoopPi2 a ≃ (PObj p ⟶ PObj q)` and the reference change `refEquiv_change`:
  `refEquiv θ' γ = refEquiv θ (γ * diff θ' θ)`; `refEquiv_symm_change`.
- With Mathlib's group: `actPi2`, `actPi2_one`, `actPi2_mul`, `existsUnique_actPi2`.

Native part (`KanComplex`, carrier = the realization of `K`, base point = realized vertex `a`):
- `carrierPi2 a`, the `MulAction` `trackMulAction` on `VerticalClasses.Hom K p q`,
  `trackGeomEquiv_smul`, `trackSmul_ofPath2_iff` (the action on representatives, in terms of
  realized track classes), `trackSmul_compose`.
- `trackSmul_free`, `trackSmul_pretransitive`, `existsUnique_trackSmul`; `trackDiff`,
  `trackDiff_smul`, `eq_trackDiff_iff`, `trackDiff_eq_one_iff`, `trackDiff_trans`;
  `trackRefEquiv`, `trackRefEquiv_change`.
- **`trackDiff_eq_one_iff_path3`**: for `η θ : Path2 p q`, the difference class of `[θ]` and `[η]`
  is trivial iff there is one native `Path3 η θ`.
- With Mathlib's `π_ 2 (realization) (realized vertex a)`: `trackPi2MulAction`,
  `existsUnique_trackPi2Smul`, `trackDiffPi2`, `trackDiffPi2_smul`, `trackDiffPi2_trans`,
  **`trackDiffPi2_eq_one_iff_path3`**.
- Tests: `NativeGeometricPi2TorsorTests.lean`. Axioms: `AuditNativeGeometricPi2Torsor.lean`
  (76 declarations, at most `propext`, `Classical.choice`, `Quot.sound`).

Scope: the torsor is over `π₂` of the geometric realization. Section 13 instantiates it at an
explicit Kan complex with `π₂ ≅ ℤ`.

### 13. An explicit `K(ℤ, 2)`: unequal tracks and `π₂` of the carrier (`KZ2.lean`, `KZ2Negative.lean`)

- `Cocycle2.C k`: normalized integer `2`-cocycles on `Fin k` (vanishing whenever two arguments
  coincide; cocycle identity on all quadruples). `KZ2`: the simplicial set
  of these, functorial by precomposition. Vertices and edges are unique.
- `kanComplex_KZ2` (Mathlib's `KanComplex`): horns in dimension `≤ 2` fill trivially; in dimension
  `≥ 3`, `Cocycle2.glue` builds the filler as the coboundary of the cone cochain at the missing
  vertex, read off from any face missing the relevant vertices (`indep`).
- `KZ2Kan = (ChosenKan.ofKanComplex KZ2).toNKan`, a native Kan complex. Its filler function is
  chosen by `Classical.choice`; no property of the chosen fillers is used except the horn
  equations.
- `nonempty_path3_iff`: `Path3 α β` exists iff `α` and `β` carry the same integer.
  `trackValEquiv : VerticalClasses.Hom KZ2Kan p q ≃ ℤ`. `val_transPath2`: vertical composition
  adds integers (cocycle identity on the chosen filler, whatever it is).
- **Explicit unequal pair**: `isEmpty_path3_reflPath2_one` (`reflPath2 p` against the cell
  carrying `1`), `ofPath2_reflPath2_ne_one`, `trackDiffPi2_ne_one` (nontrivial in Mathlib's
  `π_ 2`).
- **`pi2MulEquivInt a : π_ 2 |KZ2Kan| a ≃* Multiplicative ℤ`**, a group isomorphism. It is the
  torsor of section 12 read through `trackValEquiv`: `trackSmul_compose` gives
  `g • x = x ∘ (g • id)`, so the action is translation (`trackVal_smul`).
  `pi2EquivInt_trackDiffPi2`: the `π₂`-difference is the difference of integers.
  `nontrivial_pi2`.
- `KZ2Negative.lean`: `classOf_realizedPath2_ne` discharges the hypothesis of
  `EqualDuration.Unital.Tests.loop_no_path3` for the loop carrying `n ≠ 0`, so `loop_no_path3`
  (section 9's negative decorated-route test) holds unconditionally; `decorated_loop_path3_iff`:
  the decorated routes with the loop carrying `n` are joined iff `n = 0`.
- Tests: section `KZ2` of `Tests.lean`. Axioms: the 70 new lines of `Audit.lean` (at most
  `propext`, `Classical.choice`, `Quot.sound`).

Scope: this is a model of `K(ℤ, 2)` in the sense that its native track classes and the `π₂` of
its realization are computed. Its higher homotopy groups (`π_n`, `n ≥ 3`) and `π₁` of the
realization are not computed.

### 14. `K(A, 2)` for any additive commutative `A`, and `N(G) × K(A, 2)` with chosen composition labels (`KA2.lean`, `GNerveProduct.lean`)

Generalization of section 13 (`KA2.lean`), for any `A` with `[AddCommGroup A]`. No
torsion-freeness is assumed: `Cocycle2A.ofCochain` takes an alternating cochain (antisymmetric and
zero on the diagonal), since antisymmetry alone does not force `b p p = 0` when `A` has
`2`-torsion.
- `Cocycle2A.C A k`, `Cocycle2A.glue`, `KA2 A`, `kanComplex_KA2`, `KA2Kan A`.
- `KA2Kan.nonempty_path3_iff` (exact `Path3` labels), `trackValEquiv : VerticalClasses.Hom p q ≃ A`,
  `val_transPath2`, `trackVal_compose` (vertical composition adds), `isEmpty_path3_reflPath2`
  (any nonzero label), `pi2Equiv`, `trackVal_smul`, **`pi2MulEquiv : π_ 2 |KA2Kan A| a ≃*
  Multiplicative A`**, `pi2Equiv_trackDiffPi2`, `nontrivial_pi2` (for nontrivial `A`).
- Verified specialization: `KA2.int_eq : KA2 ℤ = KZ2` and `KA2Kan.int_eq : KA2Kan ℤ = KZ2Kan`
  (both `rfl`), `val_int`, `trackValEquiv_int`, `pi2MulEquiv_int` (the generic equivalences are
  the `KZ2Kan` ones). `KZ2.lean` and its interface are unchanged.
- Tests: `A = ZMod 2` (Kan, `π₂ ≃* Multiplicative (ZMod 2)`, an unequal pair with label `1`).

The product example (`GNerveProduct.lean`), for any group `G` and any `A`:
- `Cocycle1G.C G k` (nonabelian `1`-cocycles: the nerve of `G`), `Cocycle1G.glue` (horns of
  dimension `≥ 2`). `GA G A`: simplices are pairs (`G`-cocycle, normalized `A`-cocycle), i.e.
  `N(G) × K(A, 2)`. `kanComplex_GA`.
- `NKan.withInnerFill`: replaces the chosen filler of the inner `2`-horns `Λ[2, 1]` (those used by
  `compPath`) and keeps all other chosen fillers. `GAKan b`, for **an arbitrary
  `b : G → G → A`**: the chosen filler over edges `g, h` is the triangle with edges `g, g * h, h`
  and label `b g h` (`GAKan0.innerFill`, `innerFill_spec`). Every other horn uses the classical
  filler of `GAKan0`, and nothing about those fillers is used except the horn equations.
- Read off the native simplices: `gv` (group element of an edge), `lab` (label of a triangle).
  `gv_compPath` (`g * h`), **`lab_compTriangle`** (`b g h`), `gv_triangle`, `gv_path2` (a
  `2`-cell joins only paths with the same element).
- `lab_fill_face1`, `lab_fill_face2`: the missing face of *any* chosen `3`-horn filler carries the
  label forced by the cocycle identity. Hence `lab_trianglePath2` (difference), `lab_symmPath2`
  (negation), `lab_transPath2` (sum), `lab_whiskerRightTriangle`, **`lab_whiskerRightPath2`,
  `lab_whiskerLeftPath2`** (whiskering preserves labels), `lab_assocTriangle`,
  **`lab_associatorPath2`**: the native associator carries
  `coboundary b g h k = b h k - b (g * h) k + b g (h * k) - b g h`.
- `nonempty_path3_iff`, `path3OfLab`: exact `Path3` labels in the product (explicit `3`-simplex).
  `mkPath2`, `lab_mkPath2`, `lab_eqPath2`.
- `coboundary_coboundary` (`δ(δb) = 0`), `lab_pentagon` (the two pentagon composites,
  `pentagonLong` = whiskered associator, associator, whiskered associator, and `pentagonShort` =
  two associators, differ in label by `δ(δb)`), **`pentagon`**: a native `Path3` joins them for
  every `b`.
- `GAKan.Example`: `G = Multiplicative ℤ`, `A = ℤ`, `b g h = g * h²`. There are face checks of the
  chosen triangle over `(1, 2)`: its faces are `2, 3, 1` in order `d₀, d₁, d₂` and its label is
  `4`, while over `(2, 1)` the label is `2`. `lab_associator_one`: the associator at `(1, 1, 1)`
  carries `1 - 2 + 4 - 1 = 2`. `lab_symm_associator_one`: `-2`. `lab_associator_123`: `12`.
  `associator_not_trivial`: there is no `Path3` to the reflexive `2`-cell transported along the
  equality of the composite paths. `associator_trivial_zero`: with `b = 0` the same associator is
  trivial. The pentagon holds in the example.
- Audit: 164 new lines in `Audit.lean` (at most `propext`, `Classical.choice`, `Quot.sound`).
  Tests: sections `KA2` and `GNerveProduct` of `Tests.lean`.

Remaining gaps for section 14:
- Only `Λ[2, 1]` fillers are prescribed. The labels of all recipes above are forced, whatever the
  `3`-dimensional fillers are. `pentagon` is the existence of a `Path3` between the label-equal
  composites, obtained from the `Path3` criterion. (Section 20 adds the `Path3` *built* by the
  native pentagon recipes and identifies it with the label `3`-cell.)
- `π₂` of the carrier of `GAKan b` is not computed, and neither is `π₁` (that would be `G`). Only
  `KA2Kan A` has its `π₂` computed.
- (Section 20: the gauge `b ↦ b + δc`, the unitor labels and the canonical pentagon.)
- Normalization of `b` (`b 1 g = b g 1 = 0`) is not assumed.

### 15. Semantic λ-model tranche: full retracts collapse, Church–Rosser, restricted models (`LambdaChurchRosser.lean`, `LambdaFullRetract.lean`, `LambdaRestricted.lean`)

Namespace `NaturalCoherence.Lambda`. Everything is about the repository's own syntax
(`HigherLambdaModel.Lambda.Term`, `subst`, `shift`) and reduction relations (`BetaStep`,
`EtaStep`, `BetaEtaStep`, `BetaEtaClosure`, `BetaEtaConv` of `Reduction.lean`). None of them is
changed or replaced by a hypothesis.

Full-object-function retracts (`LambdaFullRetract.lean`):
- `FullRetract X`: `ev : X → X → X`, `ab : (X → X) → X`, `ev (ab f) = f` for **every** `f`.
  `FullRetract.subsingleton` (diagonal), `FullRetract.nonempty` (`ab id`), so
  **`FullRetract.unique`: the carrier is a singleton**. `nonempty_fullRetract_iff`,
  `nonempty_fullExtRetract_iff`: such a retract (also with `ab (ev x) = x`) exists iff the carrier
  is a singleton (`FullExtRetract.ofUnique` is the converse).
- The repository's `ReflexiveKanComplex` is such a retract on objects (`reflexiveFullRetract`,
  `reflexiveObjUnique`: one object, strengthening the existing `obj_subsingleton`).
  **`exists_reflexive_iff`, `exists_extensional_iff`**: a native Kan complex underlies a
  reflexive (extensional) Kan complex iff it has exactly one object. `pointKan`,
  `pointExtensional`: the interface is inhabited.
- `full_interpret_eq`, `full_theoryEq`: the repository's `interpret` gives every two terms the
  same value. `conv_sound` (through the repository's `betaEtaStep_sound`) holds, but
  **`full_not_separating`** (`tru`, `fls` identified though not βη-convertible) and
  `full_not_complete`.

Church–Rosser (`LambdaChurchRosser.lean`):
- A σ-calculus (`rename`, `inst`, `up`, `cons`, with `rename_rename`, `inst_rename`,
  `rename_inst`, `inst_inst`, `inst_beta`, ...) and the bridge to the repository's operations:
  `shift_one_eq_rename`, `subst_eq_inst`, **`subst0_eq_inst`** (`M[N] = inst (cons N var) M`),
  `rename_shift_neg`/`shift_neg_rename` (the η side condition and contractum).
- `Beta`, `Eta` (η-redex `λ. (↑P) 0 ⟶ P`) and **`betaStep_iff`, `etaStep_iff`,
  `betaEtaStep_iff`**: the repository's steps are exactly these.
- β: parallel reduction `Par`, complete development `cd`, triangle `par_cd`, `beta_confluent`.
  η: `Eta.inst_step`, `etaStar_inst`, `Eta.reflect_rename`, `Beta.reflect_rename`, local diamond
  `eta_diamond`, `eta_confluent`. β/η square `beta_eta_square`; abstract `commute_star`,
  `hindley_rosen`; `betaEta_confluent`.
- **`betaEtaClosure_confluent`**, **`church_rosser`** (`M =βη N → ∃ P, M →*βη P ∧ N →*βη P`) and
  `conv_iff_common_reduct`, for the repository's relations.
- **`eq_of_conv_of_normal`**: convertible βη-normal forms are equal. `appFree_normal`;
  `tru_not_conv_fls`, `I_not_conv_K`, `zero_not_conv_one` (Church `1` η-reduces to `I`).

Restricted (admissible-function) semantics (`LambdaFullRetract.lean`, `LambdaRestricted.lean`):
- `AdmRetract X`: `ab` only on an admissibility predicate. `AdmRetract.lawvere`: an admissible
  diagonal `x ↦ g (ev x x)` forces a fixed point of `g`; `subsingleton_of_diagonal_adm`,
  `subsingleton_of_forall_adm` (the full case). `constRetract` (constants on `Bool`) is a
  nontrivial restricted retract.
- **Conditional order obstruction** (`OrderedAdmRetract`): admissible ⊇ `le`-monotone maps and
  `ev` monotone in both arguments give `fixed_of_monotone`; if `le` is reflexive, symmetric and
  transitive, `subsingleton_of_symmetric`. For the path relation of a native Kan complex
  (`pathRel`, refl/symm/trans from `reflPath`, `invPath`, `compPath`): **`kan_pathRel_collapse`**.
- `AdmLambdaModel` (restricted retract + a class `Def` of definable valuation functionals closed
  under the term formers, with admissible sections), `ExtAdmLambdaModel` (+ `ab (ev a) = a`).
  `den`, `den_rename`, `den_inst` (substitution lemma), **`betaStep_sound`** (every model),
  **`etaStep_sound`, `betaEtaStep_sound`, `conv_sound`** (extensional models), for the
  repository's relations. `fullModel K`, `den_fullModel`: a reflexive Kan complex is the
  instance admitting everything, and `den` is then exactly the repository's `interpret`.
- The βη term model `termModel` (terms modulo `=βη`; admissible = represented by a term) is an
  extensional restricted model, using Church–Rosser and the syntactic extensionality lemma
  `conv_lam_of_forall` (fresh variable and renaming). `termModel_den`, `termModel_den_generic`,
  **`termModel_complete`** (`den M = den N` at the generic valuation iff `M =βη N`),
  `termModel_separates`, `termModel_not_forall_adm`.
- Tests: section `SemanticLambda` of `Tests.lean`. Audit: 175 new lines in `Audit.lean`.

Scope of section 15:
- The restricted model `AdmLambdaModel` is the minimal structure that makes the interpretation
  definable; it is not claimed to be the manuscript's definition (the manuscript is private).
- The order obstruction is conditional: it needs admissible ⊇ monotone, monotone evaluation and
  a symmetric order (e.g. the path relation). Nothing is claimed for an antisymmetric CHPO order
  with Scott-continuous admissibility (where Lawvere gives only fixed points, which such orders
  have), and nothing is claimed about a geometric `K∞` or its existence.
- The term model is a set-level model. No Kan/simplicial structure on it is constructed, and no
  higher (2-cell) soundness for restricted models is stated.
- Separation is proved through βη-normal forms; terms without normal forms (e.g. `Ω`) are not
  separated by this route.
- Not done (independent item from the brief, attempted only if blocked): unitor/gauge laws of the
  chosen product for `b ↦ b + δc` and a canonical identification of the pentagon `Path3`.

### 16. Actual reduction lists at single-object models; `K(A_d, 2)` over βη-classes (`LambdaKanBridge.lean`)

Namespace `NaturalCoherence.LambdaKan`. The objects are the repository's archived reduction
lists `HigherTerms.ReductionSeq` and their archived interpretation (`reductionSeq_in_Theory1`,
`reductionSeq_in_eq_in_Theory2`, `homotopy2_in_Theory2`, `ExtensionalKanHigher.lean`). Nothing is
redefined; the actual concrete lists are built from the repository's `BetaStep`/`BetaEtaStep`
constructors.

Single-object models (every `ExtensionalKanComplex`, which has one object `pt X` by section 15):
- `betaEtaStep_simplex_source`, `betaEtaStep_simplex`, `betaEtaStepInv_simplex`,
  `betaStep_root_simplex`, `etaStep_root_simplex`: a generating step (root β, root η, any
  congruence position, forward or inverse) is interpreted by the degenerate edge
  `e = reflPath (pt X)`.
- `E X`: `E 0 = e`, `E (k + 1) = compPath e (E k)`. **`reductionSeq_simplex`**: an actual list of
  `k` steps ending in the terminal `refl` is interpreted by `E X k` (step edge on the left,
  terminal reflexivity innermost; `reductionSeq_refl_simplex`, `reductionSeq_step_simplex`).
  `compPath_simplex_congr`: the chosen composite only depends on the simplices of its factors.
- Concrete actual lists. `Diamond.route₁`, `Diamond.route₂`: `(I x)(I y) ⟶ x y`, left redex
  first or right redex first (`route₁_ne_route₂`: they pass through different terms);
  `Diamond.cell` is the repository's `Homotopy2.ofDiamond` of the four actual single steps.
  `Unbalanced.route₁I/route₂I` (`(λ_. I)(I I) ⟶ I` in one or two steps) and
  `Unbalanced.route₁K/route₂K` (the same with body `K`), with `Unbalanced.cellI/cellK`.

Transported faces: `eqPath2 h := h ▸ reflPath2 m : Path2 m n` (the `d₁` face transported along
`h : m = n`) is the fixed trivial comparison; "trivial" means `Nonempty (Path3 ω (eqPath2 h))`.
`Hom.path2_eqPath2`: strict maps preserve it.

`K(A, 2)` with a constant composition choice:
- `KA2c A c`: `KA2Kan A` with the inner `2`-horn filler replaced by the triangle of label `c`.
  `withInnerFill_eq_self`, **`KA2Kan_eq_KA2c`**: the classically chosen `KA2Kan A` is
  `KA2c A (classicalChoice A)`, i.e. every filler choice for `Λ[2, 1]` in `K(A, 2)` is a constant
  (edges are unique, so there is one inner horn). `c = 0` is the normalized choice.
  `KA2E A c := extensionalOfUnique (KA2c A c)`.
- Forced labels: `val_compTriangle` (`c`), `val_trianglePath2`, `val_symmPath2`,
  `val_transPath2`, `val_whiskerLeftPath2`, `val_fill_face1/2`; `nonempty_path3_iff`,
  `path3OfVal`, `mkPath2`, `trivial_iff`.
- Archived interpretation: `val_ofEq` (`0`), `val_ofTheoryEqTrans` (`-c`),
  **`val_reductionSeq_in_eq`** (`-(p.length • c)`), **`val_diamond`**
  (`(concat p₂ q₂).length • c - (concat p₁ q₁).length • c`), `diamond_trivial_iff`,
  `reductionSeq_in_eq_trivial_iff`. `Diamond.cell_trivial` (balanced: trivial for all `A`, `c`),
  `Unbalanced.cellI_trivial_iff`, `Unbalanced.cellK_trivial_iff` (trivial iff `c = 0`).

Disjoint unions (any family `K : D → NKan`):
- `sigmaSSet`, **`sigmaKan`**: simplices are pairs; horns are filled in their component
  (`hornComp_facet`: all facets of a horn share the component, by the horn compatibility for
  `n ≥ 1` and trivially for the `1`-horns). `sigmaKan_fill_spec`, **`sigmaKan_oneHorn`**.
- `ι d`: strict inclusion (preserves the chosen fillers). `path2_of_iota` (comparison cells
  between included paths come from the fibre), **`nonempty_path3_iota_iff`** (`Path3` reflected).
  `vertexEquiv` (one vertex per component: vertices are `D`).

Over the βη term model `TM`, for any family `A : TM → Type` of additive commutative groups and
any constant choices `c`:
- `TKan A c := sigmaKan (fun d => KA2c (A d) (c d))`. `tVertexEquiv : (TKan A c).Obj ≃ TM`.
- `termVertex M`: the vertex of `termModel.den M generic`. **`vertexEquiv_termVertex`** (it is
  `[M]`), **`termVertex_eq_iff`** (`↔ M =βη N`), `vertexEquiv_den` (any valuation).
- `listPath`, `listPath_source`, `listPath_target`, `listPath_simplex`: an actual list included
  from the fibre over `[M]`, with endpoints the term vertices of `M` and `N`.
- `diamond_trivial_iff_total`, `unbalancedI_total_iff`, `unbalancedK_total_iff`,
  `diamond_total_trivial`; `termVertex_M_I`, `termVertex_M_K`, `termVertex_I_ne_K`.
- `IK`: `A = ZMod 0 = ℤ` over `[I]` (`IK.eI : A [I] ≃+* ℤ`), `ZMod 1` (zero) elsewhere
  (`IK.subsingleton_K`, using `I_not_conv_K`). With the constant choice `1`:
  **`IK.not_trivial_I`** (the unbalanced diamond over `[I]` is not trivial in the total space),
  **`IK.trivial_K`** (over `[K]` it is). With the normalized choice `0`:
  `IK.trivial_I_normalized`. `IK.label_surj_I`, `IK.path3_I_iff` (labels in the `[I]` fibre are
  the integers), `IK.path3_K`, `IK.path3_K_total` (all parallel `2`-cells joined in the `[K]`
  fibre), `IK.not_path3_I_total`.
- Tests: section `LambdaKanBridge` of `Tests.lean` (`ℤ`, `ZMod 2`, a concrete `1`-horn of
  `TKan`). Audit: 147 new lines in `Audit.lean` (at most `propext`, `Classical.choice`,
  `Quot.sound`).

Scope of section 16:
- The bridge to the term model is at the vertex level only: `TKan A c` is not a λ-model and no
  higher simplex of it is claimed to interpret a term or a reduction. The archived interpreter
  needs an `ExtensionalKanComplex`, which has one object; reduction lists are therefore
  interpreted in a single fibre and included.
- Because the archived interpreter sends every generating step to a degenerate edge, the only
  invariant of an actual list that survives in a `K(A, 2)` fibre is its length (times `c`). Two
  lists of equal length, such as the two routes of the balanced diamond, are never separated
  (`val_reductionSeq_in_eq`).
  (Section 21 interprets lists as edges of `N(G) × K(A, 2)` fibres with step weights and
  separates the two diamond routes.)
- Only the inner `2`-horn filler is prescribed. `KA2Kan_eq_KA2c` identifies the classical choice
  with a constant, but `classicalChoice A` itself is not computed. It cannot be computed:
  it is the label of the filler that `Classical.choice` returns from the set of all fillers of
  the inner horn, and every label in `A` labels such a filler. Lean's axioms do not determine
  which one it returns. For `A` with two or more elements, both `classicalChoice A = 0` and
  `classicalChoice A ≠ 0` are consistent. That is a metatheorem; it is not provable inside
  Lean. Only the trivial case is proved (`classicalChoice_eq_zero_of_subsingleton`, section 21).
  Every result that matters is stated for an arbitrary constant `c` (`KA2c A c`).
- (Done in section 20: unitor/gauge laws of the product `N(G) × K(A, 2)` under `b ↦ b + δc` and a
  canonical pentagon `Path3`.)

### 17. Compatible fixed shells (Appendix B) and the native fixed pentagon (`FixedShells.lean`, `FixedPentagon.lean`)

Everything is stated over the repository's native interface (`NKan`, `Nat`-indexed faces,
chosen fillers of all horns) and its choice-preserving maps `NKan.Hom` (maps commuting with
in-range faces, degeneracies and the chosen fillers).

**Appendix B, arbitrary compatible fixed shells** (`FixedShells.lean`):
- `NKan.Shell S m`: faces `D₀, …, D_{m+2} : S.Simplex (m + 1)` (a total family; indices
  `> m + 2` are unused) with the exact incidence constraints
  `S.face m i (D j) = S.face m (j - 1) (D i)` for `i < j ≤ m + 2`.
- `Shell.ofSimplex`, `Shell.isFiller_iff`: a simplex gives a shell, and fills a shell iff the two
  agree in range. `Shell.horn D k`: its faces are the prescribed ones by `rfl` (`horn_facet`).
- `Shell.facet_parallel`, `Shell.output_parallel`: the output face `Shell.output K D k` (the
  `k`-th face of the chosen filler of `D.horn k`) has exactly the boundary of `D_k`;
  `Shell.hornFiller_facet`: the filler has exactly the prescribed faces away from `k`.
- `IsTrack S src tgt T`: last face `src`, penultimate face `tgt`, other faces the last degeneracies
  of the boundary of `src`. `isTrack_zero_iff`, `Path2.isTrack`: in the lowest dimension this is
  the boundary of a native `Path2`.
- **Both directions**, `Shell.fillable_iff`: for every `k ≤ m + 1`, a compatible shell in a native
  Kan complex has a filler iff there is a track from `D_k` to `Shell.output K D k`. Forward:
  `exists_track_of_isFiller` (comparison of two fillers of the same horn). Backward: the explicit
  `Shell.fillerOfTrack`, the last face of the chosen filler of one further generic horn
  (`trackHorn`, whose faces are degeneracies of the prescribed faces, the track, and the first horn
  filler); `fillerOfTrack_isFiller` proves it has exactly the prescribed faces.
  `Shell.nonempty_track_iff`: the criterion is independent of `k`.
- **Strict naturality** under `F : NKan.Hom K L`: `Shell.map`, `map_ofSimplex`, `IsFiller.map`,
  `horn_map`, `output_map`, `IsTrack.map`, `isTrack_map`, `trackHorn_map` and
  `fillerOfTrack_map` (`F.map (fillerOfTrack D k T) = fillerOfTrack (D.map F) k (F.map T)`, an
  equation of simplices).

**The native fixed pentagon** (`FixedPentagon.lean`). `KanComplex.pentagonWitness_native` uses
`Classical.choice (K.pentagonReflexiveBackTetrahedron p q r s)` for its reflexive back
tetrahedron. This is the only explicit `Classical.choice` in `NativePentagonShells.lean` (and
`NativeMixedShells.lean` has none); the downstream recipe definitions were not audited for data-level
choice.
- `NKan.lastPrism`, `NKan.missingComparison` with `*_face_*`: the horn-filler comparison of
  `NativeHornFillerComparison.lean` as definitions. The horn's out-of-range facets are set to an
  in-range value so that the horn is transported exactly by `NKan.Hom`
  (`Hom.lastPrism_map`, `Hom.missingComparison_map`).
- `pentagonBackExplicit`: a tetrahedron with exactly the boundary of
  `pentagonReflexiveBackTetrahedron` (a plain computable `def`). `pentagonBackContractExplicit`,
  `pentagonWitnessExplicit`, `frontSeedFS2Explicit`, `fixedRecipe_explicitWitnesses`: the native
  pentagon witness, front-refl seed and source obligations with that input instead of a chosen one.
  `pentagonWitness_native_eq`: the repository's witness is the same construction applied to the
  chosen back tetrahedron.
- Strict naturality (equations of simplices at arbitrary target data whose simplices are the
  images): `Hom.symmTetrahedron_map`, `reflTriangleTetrahedron_map`,
  `triangleComparisonTetrahedron_map`, `triangleComparisonInverseExact_map`,
  `duplicatedMiddle_map`, `assocTriangleFillerTetrahedron_map`,
  `whiskerRightTriangleFillerTetrahedron_map`, `whiskerLeftCompTriangleExact_map`,
  `whiskerLeftCompTriangleFillerTetrahedronExact_map`, `pentagonRightBackFillerTetrahedronExact_map`,
  `pentagonInnerBackFillerTetrahedronExact_map`, `pentagonTransportFirst_map`,
  `pentagonTransportSecond_map`, `pentagonBackExplicit_map`,
  `pentagonInnerBackComparisonTetrahedron_map`, `tetrahedronPath3_map`,
  `pentagonBackContractExplicit_map`.
- Appendix B view: `fillFour_eq_fill_horn` (the native `fillFour` adapter is the chosen filler of
  the horn of a compatible shell, by `rfl`), `Shell.output_congr`,
  `pentagonTransportFirst_eq_output` (the first transport is `Shell.output` of every compatible
  shell with its four prescribed faces), `pentagonFirstShell` with `pentagonFirstShell_facet`
  (such a shell exists: the shell of an actual `4`-simplex), `pentagonTransportFirst_eq_face`,
  `pentagonFirst_fillable_iff`.

Not done in this section:
- (Done in section 18: the last index and shells of `1`-simplices.)
- (Done in section 19: strict naturality of the downstream route
  `pentagonPath3OfBackComparisonReflPath3`, hence of `pentagonWitnessExplicit` and
  `frontSeedFS2Explicit`.) `pentagonTransportSecond_eq_output` is not stated.
- Appendix A: faithful left (and right) whiskering is proved natively in section 22. The
  split-duration transport, the normalized defect cocycle and the two back tracks are treated
  geometrically in section 29; the gaps listed there remain.
- The axiom lists in `FixedShellsAudit.lean` include `Classical.choice` for most declarations;
  it comes from proof automation, so the audit does not certify the absence of data-level choice.
  That `pentagonBackExplicit` contains none is checked only by its being a computable `def`.

### 18. The last missing index and boundaries of `1`-simplices (`FixedShellsLast.lean`)

- `IsFirstTrack S src tgt T`: `d₀ T = src`, `d₁ T = tgt`, `d_i T = s₀ (d_{i-1} src)` for
  `2 ≤ i ≤ m + 2` (the first-vertex mirror of `IsTrack`).
- `Shell.fillerOfFirstTrack`: `d₀` of the chosen filler of an outer horn missing `0`, whose faces
  are the first horn filler, `s₀ D_{i-1}` and the track; `fillerOfFirstTrack_isFiller`.
  `Shell.firstTrackOfFiller`: an explicit track from a filler (one more generic horn, missing the
  last index); `firstTrackOfFiller_isFirstTrack`.
- `Shell.fillable_iff_last`: **both directions at `k = m + 2`**. `Shell.fillable_iff_any`: every
  `k ≤ m + 2`, with the track shape that fits `k`.
- Strict naturality: `Shell.IsFirstTrack.map`, `isFirstTrack_map`, `fillerOfFirstTrack_map`,
  `firstTrackOfFiller_map` (equations of simplices).
- `EdgeShell S`: boundaries of `1`-simplices (two vertices, no incidence constraint).
  `EdgeShell.fillable_iff` (missing `0`, explicit `fillerOfTrack`, forward direction through
  `NKan.lastPrism`), `EdgeShell.fillable_iff_last` (missing `1`), `EdgeShell.output_map`,
  `EdgeShell.fillerOfTrack_map`.
- Tests and audit: appended to `FixedShellsTests.lean` and `FixedShellsAudit.lean`.

### 19. Strict naturality of the full explicit pentagon witness (`FixedPentagonNaturality.lean`)

For every choice-preserving map `F : NKan.Hom K L` (fields `map_face`, `map_degen`, `map_fill`):

- `NKan.Hom.pentagonWitnessExplicit_map`: `(pentagonWitnessExplicit L (F p) (F q) (F r) (F s)).simplex
  = F.map 3 (pentagonWitnessExplicit K p q r s).simplex`. This is an equation of `3`-simplices for
  the actual pentagon 3-cell (`FixedRecipe.PentagonWitness`), with no hypothesis on `K`, `L` or
  the paths.
- `NKan.Hom.frontSeedFS2Explicit_map`: the same for the front-refl seed obtained from it through
  `FixedRecipe.frontOfPentagon`.
- The two adapters are natural at arbitrary corresponding inputs, not only at the explicit one:
  `pentagonPath3OfBackComparisonReflPath3_map` (any back contraction `β` and any `β'` over the
  image paths with `β'.simplex = F.map 3 β.simplex`) and
  `pentagonInnerRightFrontReflPath3OfPentagonPath3_map` (any pentagon cell). Intermediate steps:
  `pentagonBackComparisonReflPath3OfPentagonPath3_map`, `pentagonInnerRightFrontReflPath3OfBackPath3_map`,
  `pentagonBackComparisonFromLoopContraction_map`, `pentagonBoundaryTetrahedronFromMiddleComparison_map`,
  `pentagonBackNormalizationTetrahedronFromBackContract_map`, `pentagonRawAlternativePath3_map`,
  `pentagonRawLeftComparisonPath3_map`, `pentagonRawBigComparisonTetrahedron_map`.
- Every pentagon-specific tetrahedron of the route at the transported data: back/front comparison,
  front bridge, step-1, step-12, step-123 and right boundary cores, the raw RHS simplex, 2-cell and
  tetrahedron, the inner-right refl candidate, and the three non-exact filler tetrahedra.
- Generic map lemmas at arbitrary corresponding data: `transFillerTetrahedron`,
  `whiskerLeftTetrahedron`, `whiskerRightTetrahedron`, `associatorTetrahedron`,
  `tetrahedronReplaceFace1`, `tetrahedronComparisonTetrahedron`, `tetrahedronFace0Path3`,
  `tetrahedronFace2Path3`, `tetrahedronFace3Path3`.
- Side conditions are discharged by `map_tac`, a recursive tactic that only applies proved `_map`
  lemmas, the definitional `F.path`/`F.obj` equations and reducible `rfl`.
- Tests and audit: appended to `FixedShellsTests.lean` (including an instance along the map
  induced by a morphism of chosen Kan complexes) and `FixedShellsAudit.lean` (40 declarations).

Scope: naturality is strict and stated for the paths `F.path p, …`. It is about the explicit
witness of section 17. It says nothing about the repository's `pentagonWitness_native`, which uses
a chosen reflexive back tetrahedron; its naturality is not addressed.

### 20. Unitors, gauge invariance and the canonical pentagon in `N(G) × K(A, 2)` (`GNerveGauge.lean`)

For an arbitrary `b : G → G → A` (no normalization):

- **Unitors**: `lab_leftUnitorPath2` (`-b 1 g`), `lab_rightUnitorPath2` (`-b g 1`).
  `leftUnitor_trivial_iff`, `rightUnitor_trivial_iff`: a unitor is joined to the transported
  identity `2`-cell iff `b 1 g = 0` (resp. `b g 1 = 0`). **`triangle`**: the native triangle law
  `ρ_p ▷ q ⇛ α(p, 1, q) · (p ◁ λ_q)` holds for every `b`.
- **Rigidity**: `GA.eq_of_faces`: a simplex of `N(G) × K(A, 2)` of dimension `≥ 3` is determined
  by all of its faces but one. Hence `fill_eq_of_isFiller` (in `GAKan b` the chosen filler of a
  horn of dimension `≥ 3` is its only filler) and `path3_simplex_eq` (any two `Path3 α β` are
  the same simplex).
- **Canonical pentagon**: `canonicalPentagon b p q r s := NKan.pentagonWitnessExplicit (GAKan b) …`,
  the `3`-cell built by the native pentagon recipes from the explicit back contraction
  (section 17), with no use of the label criterion. `canonicalPentagon_eq_path3OfLab`: it is the
  label `3`-cell `path3OfLab`.
- **Gauge**: `GaugeCochain G A` (`c 1 = 0`, `c g⁻¹ = -c g`; both are needed so that the outer
  normalization `x p q p = 0` of the label cocycles is kept). `gaugeHom c : GA G A ⟶ GA G A`
  adds `c g₁₂ - c g₀₂ + c g₀₁` to every label; `gaugeIso c` (inverse `gaugeHom c.neg`).
  With `b' = gaugeCochain b c = b + δc`:
  - `coboundary_gaugeCochain`: `δ(b + δc) = δb`.
  - `gauge_compSimplex`, `gauge_fill_inner`: the gauge carries the chosen composition triangles
    of `b` to those of `b'`. `gauge_fill`: it commutes with the chosen fillers of every horn of
    dimension `≥ 3` (by rigidity).
  - `lab_gaugePath2`, `nonempty_path3_gauge_iff`: `2`-cell labels are invariant, so `Path3`
    existence is preserved and reflected.
  - `gauge_associatorPath2`, `gauge_leftUnitorPath2`, `gauge_rightUnitorPath2`,
    `gauge_pentagonLong`, `gauge_pentagonShort`, **`gauge_canonicalPentagon`**: the gauge carries
    each of these native cells of `b` to the corresponding cell of `b'`, as equations of
    simplices (the paths are moved by `tPath`, which is the identity on simplices).
- Tests: section `GNerveGauge` of `Tests.lean`. It includes a non-normalized `b` whose right
  unitor is not trivial, and the gauge `c(g) = g³` on `ℤ`, which changes `b 1 1 = 1` into `-5`
  but carries the associator and canonical pentagon. Audit: appended to `FixedShellsAudit.lean`
  (56 declarations).

Not done in this section:
- The chosen fillers of outer `2`-horns and of `1`-horns of `GAKan b` are classical in both
  models. The gauge is not shown to commute with them, so `gaugeIso` is not packaged as a
  choice-preserving `NKan.Hom`. The results above do not depend on those fillers (they go
  through labels and rigidity).
- The gauge (with `c 1 = 0`) leaves `b 1 g` and `b g 1` unchanged. So it cannot normalize `b`,
  and the unitor labels are gauge invariant rather than removable.
- `π₁`, `π₂` of the carrier of `GAKan b` are still not computed.

### 21. Reduction lists as edges over the term model; the classical constant (`LambdaRouteWeights.lean`)

For an arbitrary group `G`, coefficients `A`, composition labels `b` and **step weight**
`w : Term → Term → G` (steps are propositions, so a weight can only depend on the endpoints):

- `routeWeight w p`: the product of the step weights along an actual list, with inverse steps
  inverted. `routeWeight_concat`: it is multiplicative.
- `fibrePath b w p`: the edge of `GAKan b` (`N(G) × K(A, 2)`) carrying `routeWeight w p`.
  `fibrePath_refl` (the reflexive path), **`fibrePath_concat`** (concatenation is the chosen
  composite `compPath`).
- `WKan b = ⊔_{d ∈ TM} GAKan b` (`sigmaKan`), `wVertexEquiv : (WKan b).Obj ≃ TM` (vertices are
  the βη classes). `routePath b w p`: the fibre path included over `[M]`, with `wVertex_eq`
  (`[N] = [M]`).
- **`nonempty_path2_routePath_iff`**: two interpreted lists with the same endpoints are joined by
  a `2`-cell of the total space iff their weights are equal.
- `lengthWeight` (every step `1 ∈ ℤ`), `routeWeight_lengthWeight`: the signed length. This is the
  archived length invariant, and with it the two diamond routes are joined
  (`Diamond.path2_lengthWeight`).
- `redexWeight`: the word, in the free group on `Bool`, of the outermost position where the
  endpoints differ (`diffPos`). **`Diamond.routeWeight_ne`**: the two routes of the balanced
  diamond (same endpoints, same length `2`) have weights `L·R ≠ R·L`. **`Diamond.not_path2`**:
  their interpretations are parallel paths with no `2`-cell between them.
- `classicalChoice_eq_zero_of_subsingleton`, `KA2c_compSimplex_val` (each constant `c` is the
  composition label of `KA2c A c`).
- Tests: section `LambdaRouteWeights` of `Tests.lean`. Audit: appended to
  `FixedShellsAudit.lean` (31 declarations).

Scope: this interprets reduction lists, not terms, and `WKan b` is not a λ-model. The
interpretation does not respect the archived `Homotopy2` cells: `Diamond.not_path2` says the image
of `Diamond.cell` would be a `2`-cell that does not exist. A weight that is constant on diamonds
(e.g. `lengthWeight`) is compatible with the diamond cell, but it cannot separate the two routes.
So "same-length routes differ" and "diamond cells are interpreted" exclude each other in this
construction. As explained in section 16, `classicalChoice A` cannot be computed for nontrivial
`A`.

### 22. Faithful whiskering in the native bigroupoid (`FaithfulWhisker.lean`)

Part of Appendix A. The repository's `K.nativeBicategory` (`AutomaticCoherence/NativeBigroupoid.lean`)
has the native paths as `1`-morphisms and `Path3` classes of native `Path2`s as `2`-morphisms.

- `Bicategory.whiskerLeft_injective_of_iso`: in any Mathlib bicategory, if `g ≫ f ≅ 𝟙 b`, then
  `f ◁ -` is injective on `2`-morphisms `p ⟶ q`. `Bicategory.whiskerRight_injective_of_iso`: if
  `h ≫ h' ≅ 𝟙 b`, then `- ▷ h` is injective. Only `comp_whiskerLeft` / `whiskerRight_comp`,
  `whisker_exchange` and the unitors are used.
- `VerticalClasses.whiskerLeft_injective`, `VerticalClasses.whiskerRight_injective`: native
  whiskering by any path `r` is injective on classes (the left inverse is `invPath r` with
  `leftInversePath2 r`, the right inverse `invPath r` with `rightInversePath2 r`).
- **`nonempty_path3_whiskerLeft_iff`**, `nonempty_path3_whiskerRight_iff`:
  `Nonempty (Path3 (r ◁ α) (r ◁ β)) ↔ Nonempty (Path3 α β)`, for every Kan complex and its native
  recipes.
- `nonempty_path3_of_whiskerLeft_trans`: if `(r ◁ α) · γ` and `(r ◁ β) · γ` are joined by a
  `3`-cell, so are `α` and `β` (cancel `γ` in the local groupoid, then the whiskering).
- Tests: section `FaithfulWhisker` of `Tests.lean` (including `GAKan b` with arbitrary labels).
  Audit: appended to `FixedShellsAudit.lean` (7 declarations).

Not done: the rest of Appendix A. The manuscript is not in the repository, so the two back
tracks it compares, the split-duration transport and the defect cocycle cannot be stated
faithfully here. The repository's existing duration and cocycle results
(`EqualDurationContextSplit.lean`: `splitWarp`, `split_dyadic_clock`, `node_reference_class`;
`NativeGeometricFillerTrees.lean`: `kappa`, `kappa_transport`, `kappa_cocycle`) are about the
geometric realization; they were not checked against the manuscript's Appendix A and are not
restated natively.

### 23. Strict naturality of the coinverse and inverse recipes (`CoinverseNaturality.lean`)

For every `F : NKan.Hom K L` (a simplicial map preserving the chosen fillers) and arbitrary image
data `p'` with `p'.simplex = F.map 1 p.simplex` and matching endpoints:

- `coinvSimplex_map`, `coinvPath_map` (the `Λ²₂` inverse), `leftInverseTriangleCandidate_map`,
  `leftInverseCandidatePath2_map`.
- **`coinvToInvPath2_map`**: the comparison `coinv p ⇒ inv p` (unitors, whiskerings, associator,
  vertical composites). **`leftInversePath2_map`**: the left contraction `inv p · p ⇒ refl b`,
  which is the counit used by `K.nativePathEquivalence` and by section 22.
- `*_mapPath`: the same with image data `F.path p` (also for `invPath` and `rightInversePath2`,
  whose map lemmas were already in `Recipes.lean`).
- `map_tac` is extended with the unitor lemmas of `UnitalStructural.lean` and the inverse and
  coinverse lemmas.
- Tests: end of `FixedShellsTests.lean` (including the map induced by a morphism of chosen Kan
  complexes). Audit: appended to `FixedShellsAudit.lean` (12 declarations).

### 24. Ordinary naturality over bare Kan complexes (`BareOrdinary.lean`)

- `BareOrdNatOp A S`: for every `X : SSet` with Mathlib's `[KanComplex X]` (no chosen fillers),
  a map `(A ⟶ X) → (S ⟶ X)` natural for every simplicial map between Kan complexes.
- `BareOrdNatOp.equivOrd : BareOrdNatOp A S ≃ OrdNatOp A S` (restriction along `K ↦ K.X`, and
  extension through `ChosenKan.ofKanComplex`; an ordinarily natural operation does not see the
  filler choice, by naturality along `𝟙`).
- `BareOrdNatOp.exists_factor`, **`BareOrdNatOp.equiv : BareOrdNatOp A S ≃ (S ⟶ A)`**,
  `equiv_symm_apply`.
- **`BareOrdNatOp.exists_hornFiller_iff_eq_zero`**: `Λ[n + 1, i]` has a filler natural for all
  maps of bare Kan complexes iff `n = 0`.
- Tests: section `BareOrdinary` of `Tests.lean`. Audit: appended to `FixedShellsAudit.lean`
  (9 declarations).

### 25. Composition of loops; the winding number as a group isomorphism (`CircleGroup.lean`)

- Composition of loops uses Mathlib's `PtSimplex.MulStruct f g fg 0` (a `2`-simplex with
  `d₂ = f`, `d₀ = g`, `d₁ = fg`); `MulStruct.nonempty` gives one in any Kan complex.
- `Cover.wind_mul`: for any cocycle `φ : B ⟶ BZ`, `wind fg = wind f + wind g` along such a
  `2`-simplex. `wind_const`, `windClass_one`: the constant loop has winding number `0`.
- For `B` Kan with `windClass φ` injective at `x`: `Cover.mulClass` (class of a composite of
  representatives), **`mulClass_mk`** (any `MulStruct` composite gives that class, so the
  composite is well defined), **`windClass_mulClass`** (`windClass (a * b) = windClass a +
  windClass b`).
- For `windClass φ` bijective at `x`: `Cover.π₁Group` (transported from `Multiplicative ℤ`),
  with `π₁Group_mul` (its multiplication is `mulClass`) and `π₁Group_one` (its unit is the
  constant loop). **`Cover.windMulEquiv`**: the winding number as a `MulEquiv` onto
  `Multiplicative ℤ`.
- **`windMulEquiv_circle`**, **`windMulEquiv_BZ`**: `π₁(U F circle, x) ≅ ℤ` and `π₁(BZ, *) ≅ ℤ`
  as groups, at every vertex. `windClass_circle_mulStruct`.
- Tests: section `CircleGroup` of `Tests.lean`. Audit: appended to `FixedShellsAudit.lean`
  (16 declarations).

Scope: well-definedness of `mulClass` uses injectivity of the winding number, so it is proved
for these spaces, not for an arbitrary Kan complex. The group is defined by transport along the
winding number, and `π₁Group_mul` / `π₁Group_one` are the statements that its operations are the
loop operations.

### 26. The spine embeds in `Δ[4]` (`SpineMono.lean`)

- `glueEdge.desc_mono`: a map out of `glueEdge v 1` is a monomorphism if its restriction to the
  old part is one and some `r : Z ⟶ Δ[1]` retracts the new edge and collapses the old part to the
  vertex `0`. The gluing square is checked to be a pullback degreewise (`Types.isPullback_iff`),
  and Mathlib's adhesive lemma `IsPushout.desc_mono_of_isPullback` concludes.
  `glueEdge.desc_comp_eq`: the collapsing condition passes to a glued edge.
- `Spine.retr k : Δ[4] ⟶ Δ[1]` (`{0, …, k} ↦ 0`, the rest `↦ 1`); `edge_retr₀ … edge_retr₃`.
- **`Spine.toStdSimplex_mono`**: the spine embeds in `Δ[4]`. `Spine.isoRange`: `Spine` is
  isomorphic to `Subcomplex.range Spine.toStdSimplex` (`isoRange_hom_ι`).
- Tests: section `SpineMono` of `Tests.lean`. Audit: appended to `FixedShellsAudit.lean`
  (10 declarations). The finite checks use the kernel `decide`, not `native_decide`.

### 27. Native choices depending on extra face arguments: countably decorated horns (`DecoratedHorn.lean`, `NativeDecorated.lean`, `NativeDecoratedExample.lean`, `DecoratedSmallObject.lean`)

The native horn `ExtensionalKan.Horn S n missing` has a facet field defined on every natural
number `i ≠ missing`. Only the facets with `i ≤ n + 1` are constrained and checked by
`fill_spec`; the facets at `n + 2 + j` are unconstrained extra arguments that a native chosen
filler may read. So the right horn shape for native choices is the ordinary horn coproduct
countably many extra `n`-simplices.

Local theory (any index type `E`, in particular `E = ℕ`; `DecoratedHorn.lean`):

- `Decorated.hornι n i E : Λ[n+1,i] ⨿ ∐_E Δ[n] ⟶ Δ[n+1] ⨿ ∐_E Δ[n]` is `Λ[n+1,i].ι ⨿ 𝟙`.
  `isPushout_hornι`: it is the cobase change of the ordinary horn inclusion along `coprod.inl`.
  `mono_hornι`, **`anodyne_hornι`**, `anodyne_of_isPushout_hornι` (every cell attachment along it
  is anodyne).
- `domEquiv`: decorated horns are pairs (ordinary horn, `E`-family of simplices).
  **`extensionEquiv`**: extensions along `hornι` are exactly fillers of the ordinary horn part,
  with the extras unchanged (`extensionEquiv_symm_inr`).
- **Smallness.** `exists_factor_dom`: for `κ` regular, `ℵ₀ < κ`, `J` `κ`-filtered and `E` of size
  `< κ`, every decorated horn into a `J`-indexed colimit factors through one stage.
  `exists_factor_dom_aleph_one`: countable `E` and chains of length `ω₁`
  (`(ℵ₁).ord.ToType`). Nothing assumes the extras are finitely supported.

Native interface (`NativeDecorated.lean`, for every native simplicial set `S` and its exact
ordinary simplicial set `S.ordinary`):

- **`nativeHornEquiv`**: `Horn S n k ≃ (Λ[n+1,k] ⟶ S.ordinary) × (ℕ → S.Simplex n)` (facet
  `n + 2 + j` is the `j`-th extra). `nativeHornDomEquiv`: native horns are decorated horns
  `dom n k ℕ ⟶ S.ordinary`.
- `isNativeFiller_iff`, **`nativeFillerEquiv`**: native fillers of `H` are in bijection with
  extensions of the decorated horn of `H` along `hornι n k ℕ`.
- **`fillEquiv`** (strict data bridge): `NativeFill S ≃ DecoratedFill S.ordinary`, where
  `NativeFill` is exactly the filler data of `ExtensionalKan.KanComplex`
  (`KanComplex.nativeFill`, `NativeFill.kan`, inverse by `rfl`) and `DecoratedFill X` chooses a
  filler `(Λ[n+1,i] ⟶ X) → (ℕ → X _⦋n⦌) → (Δ[n+1] ⟶ X)`.
- **`strict_iff`**: a native simplicial map preserves native chosen fillers (`NativeStrict`,
  via `hornMap`) iff its ordinary map preserves the decorated ones (`DecoratedStrict`).

Test (`NativeDecoratedExample.lean`): `twist F E` refills the `1`-horns of any native filler
data by the edge whose missing vertex is the extra facet `2` (`twist_face_missing`);
`twist_fill_ne`. Concretely, on the native singular Kan complex of an indiscrete two-point space,
**`indisc_fill_depends_on_extra`** gives two native horns with equal in-range facets and different
chosen fillers, and **`indisc_decorated_fill_depends_on_extra`** gives the same ordinary horn with
two extra families and different decorated fillers.

Global stage (`DecoratedSmallObject.lean`): `decoratedHorns` (all `hornι n i ℕ`),
`isCardinalPresentable_dom` (domains are `ℵ₁`-presentable),
**`instIsCardinalForSmallObjectArgument`** at `ℵ₁`, `instHasSmallObjectArgument`. Hence, for every
`X : SSet.{0}`: `replacementι X : X ⟶ replacement X` with **`anodyne_replacementι`**,
`transfiniteCompositions_replacementι` (shape `ω₁`, pushouts of coproducts of decorated
inclusions), `replacementFill` (chosen fillers for every decorated horn, from `replacement_rlp`),
`kanComplex_replacement`, functoriality `replacementMap` / `replacementι_naturality`, and the
native reading `nativeReplacement` (a native Kan complex on `ordinaryNative (replacement X)`,
via `fillEquiv` and `DecoratedFill.transport`) with `nativeReplacementUnit`.

Scope. The replacement is an algebraic fibrant replacement, not the free decorated chosen Kan
complex: its fillers come from the lifting property, and no strict universal property is claimed.
Mathlib's iteration attaches a cell for every decorated horn at each step. The free construction
with one cell per *new* decorated horn (as in `Free.lean`, but transfinite to `ω₁`, with
"new at a limit stage" meaning "not factoring through any earlier stage") is not built, so the
strict universal extension, the anodyne unit of the *free* object, functorial natural filling
and the universal pointed-origin claim for native choices are not proved here. (The free
object, its strict universal property and its anodyne unit are now built in section 32.)
- Tests: section `Decorated` of `Tests.lean`. Audit: appended to `FixedShellsAudit.lean`.

### 28. The homotopy diagonal theorem; based-vertex singular subcomplex; geometric singular examples (`HomotopyDiagonal.lean`, `BasedSubcomplex.lean`, `GeometricExamples.lean`)

Homotopy analogue of `FullRetract.unique` (section 15), stated with Mathlib's mapping complex
`X^X = (ihom X).obj X` (cartesian closed `SSet`), not with object-level functions.

**Exact statement** (`HomotopyDiagonal.diagonal_contractible`): for a Kan complex `X` and a
simplicial map `e : X ⟶ X^X` with `Function.Surjective (mapπ₀ e)`, there are a vertex `x` and
a Mathlib `SSet.Homotopy (𝟙 X) (const x)` (a map `X ⊗ Δ[1] ⟶ X`). `diagonal_consequences` adds:
`X` is a homotopy retract of `Δ[0]`, `X.IsConnected`, `WeaklyContractible X` and
`IsContractibleKan X` (`X ⟶ *` lifts against all monomorphisms).

Proof steps, each a separate declaration:
1. `nonempty_of_surjective`: the component of `vtx (𝟙 X)` is hit, so `X` has a vertex.
2. `subsetMap xa xb S`: for vertices `xa`, `xb` and `S ⊆ π₀ X`, the self-map
   `X ⟶ disc (π₀ X) ⟶ X` through the discrete component object (`toDiscπ₀`, `discTo`);
   `mapπ₀_subsetMap` computes it on components.
3. `evalAt`, `evalAt_vtx`, `mapπ₀_eq_of_edge`, `actπ₀`: an edge of `X^X` evaluates to an edge of
   `X` at every vertex, so components of `X^X` act on `π₀ X`. With two distinct components the
   composite `π₀ X → Set (π₀ X)` would be surjective, contradicting
   `Function.cantor_surjective` (`subsingleton_π₀_of_surjective`). Steps 1–3 need no Kan
   hypothesis.
4. Hence `π₀ (X^X)` is a subsingleton, `vtx (𝟙 X)` and `vtx (const x)` share a component
   (`π₀_id_eq_const_of_surjective`), the Kan complex `X^X` (Mathlib instance) joins them by one
   edge (`nonempty_edge_of_π₀_eq`), and an edge of `X^X` is a homotopy (`homotopyOfEdge`).

Converse and retract forms:
- `surjective_constMap`: if `X` is simplicially contractible (no Kan hypothesis), the
  constant-map map `constMap X : X ⟶ X^X` (curry of `snd`) is surjective on components. So
  `exists_surjective_iff_simpliciallyContractible` for Kan `X`.
- `simpliciallyContractible_iff_isHomotopyRetractOfPoint` (Kan): a contraction is exactly a
  homotopy retraction onto `Δ[0]`.
- `HomotopyFullRetract X`: `ev : X ⟶ X^X`, `ab : X^X ⟶ X`, `SSet.Homotopy (ab ≫ ev) (𝟙 _)`.
  `HomotopyFullRetract.contractible`; conversely `HomotopyFullRetract.ofContractible` contracts
  `X^X` by postcomposition (`ihomMapHomotopy`, `ihom_map_const`). So
  `nonempty_homotopyFullRetract_iff`: a Kan complex carries a homotopy full retract iff it is
  simplicially contractible.

Based-vertex subcomplex (`BasedSubcomplex.lean`, namespace `NaturalCoherence.Based`):
- `basedSubcomplex y₀`: simplices of `Y` all of whose vertices are `y₀`.
- `basedSubcomplex_kanComplex`: Kan when `Y` is. Horns `Λ[n + 2, i]` are filled in `Y`; every
  vertex lies on a face `≠ i` (`exists_ne_ne`, `allAt_of_faces`). Horns `Λ[1, i]` are filled by
  the degenerate edge inside the subcomplex (the filler in `Y` could have a new endpoint).
- Vertex formula: `basedSubcomplex_vertex_unique` (exactly one vertex), hence connected.
- Positive `π` bridge: `homotopyClassesEquiv y₀ n : HomotopyClasses (basedSubcomplex y₀) (n + 1)
  (basePt y₀) ≃ HomotopyClasses Y (n + 1) y₀`, no Kan hypothesis (pointed simplices and the
  `RelStruct₀` simplices relating them have all vertices at `y₀`).

Geometric models (`GeometricExamples.lean`, all Mathlib singular sets `TopCat.toSSet.obj T`):
- `kanComplex_toSSet`: every `Sing T` is Kan, from the repository's `TopCat.singular_kan` and
  `TopCat.nnToSSetIso`. `basedSingular T t₀`, `basedSingular_kanComplex`,
  `basedSingular_homotopyClassesEquiv`.
- Empty: `not_surjective_empty` for `Sing ∅`; `simpliciallyContractible_ihom_of_isEmpty`
  (mapping complexes out of a vertex-free simplicial set are contractible, so `(Sing ∅)^(Sing ∅)`
  is, while `Sing ∅` is empty); `isEmpty_ihom_empty` (`Fun(A, Sing ∅)` has no vertex if `A` has
  one).
- Contractible spaces: `simpliciallyContractible_toSSet` for `ContractibleSpace T` (Mathlib's
  `TopCat.Homotopy.toSSet`), `exists_surjective_of_contractibleSpace`, instances
  `interval_exists_surjective` (`[0, 1]`) and `real_exists_surjective`.
- `S⁰ = sphere (0 : ℝ) 1`: `sphereZero_components_ne` (intermediate value theorem plus Mathlib's
  `TopCat.zerothHomotopyEquiv`), `sphereZero_not_surjective`, `sphereZero_not_contractible`.

Not done here, and why:
- `Sing Sⁿ` for `n ≥ 1` is connected, so the Cantor step says nothing; excluding a
  component-surjective map needs `Sing Sⁿ` not contractible, i.e. a nonzero homotopy class.
  The pinned Mathlib has neither `π₁ S¹ ≅ ℤ` in a form comparable with simplicial classes nor
  the comparison of simplicial `πₙ (Sing T)` with topological homotopy groups.
- The `πₙ` bridge is a bijection of underlying pointed sets; there is no group law on
  `HomotopyClasses` in the repository.
- Maximal Kan subcomplex / core constructions were not started here (section 31 treats nerves of
  posets; section 39 defines the core of any simplicial set without proving it Kan or maximal).
- The geometric fixed pentagon shells (sections 17–20, merged from another branch) are not used
  here.

### 29. Appendix A track calculation: the inner-right front face is the identity (`AppendixATracks.lean`)

Integration note: this branch merges the topological branch `claude/semantic-lambda-tranche`
(`15bd95a`, section 28 above, originally numbered 17 there) into `main` (`851c40f`, sections
17-20). Both sides of the conflicting imports and tests were kept. A second merge brought in
`main` at `769d71b` (sections 21-26: route weights, faithful whiskering, coinverse recipes, bare
ordinary naturality, loop composition, spine embedding); this branch's own sections were
renumbered from 21-22 to 27-28, and both suites were again kept. (In the integration branch `claude/integrate-25-27`, main's section 27 on decorated horns keeps its number and these sections become 28-30.) The generic bicategory lemma
`whiskerLeft_injective_of_reversal` below has the same statement as section 22's
`Bicategory.whiskerLeft_injective_of_iso`; it keeps its own proof so that
`AppendixATracks.lean` still does not import `FixedPentagon.lean` (which `FaithfulWhisker.lean`
imports), and `Tests.lean` derives each from the other.

The target is `J := KanComplex.pentagonInnerRightFrontPath2 p q r s`, the front face of the
`Horn[2,0]` filler `pentagonInnerRightReflCandidateTetrahedron` whose other faces are
`reflPath2 (((p·q)·r)·s)`, `pentagonRightBackTriangle` and `pentagonInnerBackTriangle`.
**`AppendixA.innerRightFront_refl`**: for every native Kan complex and all paths `p q r s`,
`Nonempty (K.Path3 J (K.reflPath2 (q · (r · s))))`. The proof is a calculation in genuine
topological track classes on the realization:

1. Split-duration transport (`AppendixA.SplitDuration`, on top of `EqualDuration.splitWarp`):
   `warpClass_unique` (any two tracks `Γ ∘ h`, `Γ ∘ h'` with `h, h'` homotopies of interval
   warps have the same class), `transport`, `splitConcat`, `splitTransport`,
   `warpTrack_eq_transport(')`, the normalized defect `defect` with `defect_eq_id`,
   `defect_of_warpTracks` (the loop of three arbitrary warp tracks is trivial) and
   `defect_cocycle` (four-face cocycle law). Word compatibility: `transAssoc_eq_transport`,
   `transRefl_eq_transport` (Mathlib's associator and right unitor are split-duration transports
   of their words).
2. Faithful whiskering: `whiskerLeft_injective_of_reversal` (any Mathlib bicategory, a `1`-cell
   with a reversal `g ≫ f ≅ 𝟙`), `horizontal_left_injective` (geometric paths, reversal
   `p.symm` with Mathlib's `reflSymmTrans`).
3. Four faces of each filler: `tetClasses` (class form of `geometric_tetrahedron_equation`),
   `assocTriangle_class`, `whiskerLeftCompTriangle_class`, `whiskerRightTriangle_class`,
   `rightBack_class`, `innerBack_class`.
4. The two back tracks: `backTracks_agree` (generic bicategory lemma using the pentagon, the three
   associator naturalities and interchange) gives `realized_innerBack_eq_rightBack`.
5. Cancellation: `realized_innerBack_eq_whisker_front` (`[inner back] = (p ◁ [J]) ≫ [right
   back]`, from the candidate tetrahedron), `realized_front_class_eq_id` (`[J] = 𝟙`), then
   `innerRightFront_refl` by `KanComplex.path3_iff_relative_realized_tracks`.
   Consequences through existing adapters: `backComparison_refl`, `pentagon_path3`.

Relation to the existing witnesses: `pentagonWitness_native` (chosen reflexive back tetrahedron,
obtained combinatorially from shell transports and horn-filler comparison) and
`NKan.pentagonWitnessExplicit` (section 17) are Kan-internal constructions; the second is an
actual `3`-simplex with strict naturality. The present route is geometric and yields only
`Nonempty`. The tests check (`#uses`, with `#guard_msgs` and positive controls) that the constant
closure of `innerRightFront_refl` / `pentagon_path3`, as visible to an importing file, contains
neither `pentagonWitness_native`, `pentagonReflexiveBackTetrahedron` nor `pentagonBackExplicit`.

Honest gaps:
- The result is `Nonempty`: there is no explicit `3`-simplex, hence no strict naturality statement
  for this route (unlike section 19).
- The split-duration defect vanishes for the topological reason that warps form a convex space;
  the ambient pentagon used in step 4 is the repository's `ambientPentagon_classes` (proved by
  the same interval-comparison idea). Section 30 re-derives it from word transport and
  `defect_cocycle`, proves the left unitor's word compatibility, and re-runs steps 4-5 with it.
- The manuscript is private and not in the repository. Names such as "split-duration transport",
  "normalized defect" and "four word-compatible faces" are matched to the task description, not
  to numbered manuscript statements; no claim of complete Appendix A or manuscript coverage is
  made.
- Tests: section `AppendixATests` of `Tests.lean` (instances at arbitrary and repeated paths, the
  plane `ℝ × ℝ`, and the `#uses` closure checks, including a positive control through a theorem
  proof). Axioms: appended to `FixedShellsAudit.lean` with `#guard_msgs` (37 declarations, each
  at most `propext`, `Classical.choice`, `Quot.sound`).

### 30. Appendix A: left unitor word compatibility and the ambient pentagon from word transport (`AppendixAWordPentagon.lean`)

Closes the two gaps of section 29 without changing section 29.

1. **Left unitor word compatibility** (`SplitDuration.reflTrans_eq_transport`). Mathlib's
   `Path.Homotopy.reflTrans p` is the split-duration transport of `p` from the warp
   `reflTransWarp = refl · id` to the identity warp, up to the casts `along_reflTransWarp` and
   `along_idWarp`. The pointwise fact `reflTrans p z = p (reflTrans id z)` is `rfl`
   (`reflTrans_warp`).
2. **The ambient pentagon from the normalized defect cocycle**
   (`WordPentagon.pentagon_classes_of_wordTransport`, the exact statement of
   `ambientPentagon_classes`).
   - Generic part, for any path `Γ` and any five warps:
     - `pentagonLoop_eq_defects`: the pentagon loop of transports is `ξ(1,2,3) ξ(1,3,4) ξ(1,4,5)`.
     - `pentagonLoop_eq_id`: rewrite with the four-face cocycle law `defect_cocycle` on
       `(1,3,4,5)`, then `defect_eq_id`.
     - `pentagon_of_faces`: any five faces that are compatible with the transports of `Γ`
       satisfy the pentagon.
   - Geometric part: `face₁₂, face₂₃, face₃₄, face₁₅, face₅₄` show that each pentagon face (the
     whiskered `α(p,q,r) ▷ s`, `α(p,q·r,s)`, `p ◁ α(q,r,s)`, `α(p·q,r,s)`, `α(p,q,r·s)`) is the
     transport of the single balanced path `W = (p·q)·(r·s)` between the warps of its two
     bracketings of the quarter-interval paths.
3. **Connection to the back-track cancellation.** `wordPathBicategory X` repeats the fields of
   `pathBicategory X`, except that `pentagon` is the derived one. Re-running `backTracks_agree`
   in it, followed by the existing cancellation `realized_innerBack_eq_whisker_front`, gives:
   - `realized_innerBack_eq_rightBack_word`
   - `realized_front_class_eq_id_word` (`[J] = 𝟙`)
   - `innerRightFront_refl_word` (`JF = id` as a native `Nonempty Path3`)
   - `backComparison_refl_word`
   - `pentagon_path3_word`

Dependency guards in `Tests.lean` (`#uses` with `#guard_msgs`), section
`AppendixAWordPentagonTests`:
- The constant closures of `pentagon_classes_of_wordTransport`, `wordPathBicategory`,
  `innerRightFront_refl_word`, `backComparison_refl_word` and `pentagon_path3_word` do not contain
  `ambientPentagon_classes`. The pentagon closure also excludes `ambientPentagon`, and the
  `innerRightFront_refl_word` closure excludes `pathBicategory`, `pentagonWitness_native` and
  (for `pentagon_path3_word`) `pentagonBackExplicit`.
- Positive controls: the same check finds `ambientPentagon_classes` from section 29's
  `innerRightFront_refl` and from `pathBicategory`. It also finds `defect_cocycle` and
  `warpTrack_eq_transport'` in the derived pentagon, and `pentagon_classes_of_wordTransport`,
  `backTracks_agree` and `realized_innerBack_eq_whisker_front` in `innerRightFront_refl_word`.

Honest scope:
- The derivation proves the pentagon without `ambientPentagon` or `ambientPentagon_classes`. It
  still uses the same topological input, convexity of the space of warps (`warpClass_unique`
  through `compareInterval`). It also uses the universal quarter-interval paths and the pointwise
  evaluation lemmas (`associator_eval`, `hcomp_eval`, `path_trans_eval`) that
  `ambientPentagon` uses.
- In a transport groupoid, `defect_eq_id` and the cocycle law follow from `transport_trans`.
  The cocycle step organizes the proof; the geometric content is the word compatibility of the
  five faces.
- The rest of the route is unchanged: the faces of the native filler tetrahedra, the
  realization and the singular-unit track reflection. The result is still `Nonempty`.
- The triangle and the naturality fields of `wordPathBicategory` are those of `pathBicategory`
  (`ambientTriangle`, `ambient_*_natural`). Only the pentagon is re-derived.
- The manuscript is private and not in the repository. The names are this file's own, and no
  claim of complete Appendix A coverage is made.
- Tests: section `AppendixAWordPentagonTests` of `Tests.lean`. Axioms: section 30 of
  `FixedShellsAudit.lean` (26 declarations, each `propext`, `Classical.choice`, `Quot.sound`).

### 31. Geometric/topological tranche: a concrete interval composite, the singular circle, poset cores (`IntervalExample.lean`, `CoveringLift.lean`, `SingularLoops.lean`, `SingularCircle.lean`, `PosetCore.lean`)

Built on top of section 28 (originally numbered 17 on its branch; branch `claude/semantic-lambda-tranche` at `15bd95a`, PR #13). All
spaces are actual topological spaces and all simplicial sets are Mathlib's singular complexes
`TopCat.toSSet.obj T` or their based-vertex subcomplexes. No algebraic `K(A, n)` stands in for a
space. The Appendix A/B worker (#24) is not touched.

**Interval composite** (`IntervalExample.lean`, namespace `NaturalCoherence.IntervalExample`).
In `S([0, 1], 0)` (`SI = basedSingular [0, 1] 0`), with barycentric weights `x₀, x₁, x₂`:
- the loop `e = x₀ x₁` (`eB`), not the degenerate edge (`eB_ne_degenerate`: value `1/4` at the
  midpoint);
- the triangle `σ = x₀ x₁ + x₁ x₂ + 2 x₀ x₂` (`tB`), values in `[0, 1]` (`tFun_mem`), all vertices
  at `0`;
- exact faces: `δ₀_tB : d₀ σ = e`, `δ₂_tB : d₂ σ = e`, `δ₁_tB : d₁ σ = e ⋆ e`, where
  `e ⋆ e = 2 x₀ x₁` (`eeB`), and `eeB_ne_eB : e ⋆ e ≠ e` (`1/2` against `1/4` at the midpoint);
- `hornEE` is the `(2, 1)`-horn `(d₀, d₂) = (e, e)`, `tri_fills`, `tri_composite`;
- extension to a full Kan structure: `overrideKan K h₀ τ hτ` changes the chosen filler of one
  `(2, 1)`-horn of any `ChosenKan` and keeps every other filler; `chosenKan` is
  `overrideKan (ChosenKan.ofKanComplex SI) hornEE triMap tri_fills`, a chosen filler for every
  horn `Λ[n + 1, i]` of every dimension. `chosenKan_fill_hornEE`: its filler of `(e, e)` is exactly
  `σ`; `chosenKan_composite`: its composite `d₁ (fill (e, e))` is `e ⋆ e`, and `e ⋆ e ≠ e`, `e`
  nonconstant.
- the literal filler `x₀ x₂` (`pB`): `δ₀_pB`, `δ₂_pB : d₀ = d₂ = c` (the degenerate edge at `0`,
  `cB`), `δ₁_pB : d₁ = e`. `chosenKanP` is a full chosen Kan structure whose filler of the
  degenerate `(2, 1)`-horn `(c, c)` is `x₀ x₂`. `chosenKanP_composite`: its chosen `c ⋆ c` is the
  nonconstant edge `e`, and `e ≠ c`. So a chosen Kan structure on a singular complex need not
  compose degenerate edges to degenerate edges.

**Lifting along coverings; `πₙ (Sing S¹) = 0` for `n ≥ 2`** (`CoveringLift.lean`).
- `contract`: the straight-line contraction of `StdSimplex ℝ (Fin (k + 1))` onto vertex `0`.
- `exists_lift_of_faces_const`: for a covering map `p` (Mathlib `IsCoveringMap`), a singular
  simplex of dimension `m + 2` whose faces are constant at `b` lifts, from any `e` over `b`, to a
  singular simplex with faces constant at `e`. Homotopy lifting (`IsCoveringMap.liftHomotopy`)
  along `contract`; faces are connected and fibres discrete (`const_of_fiber`).
- `subsingleton_homotopyClasses_of_covering`: for a surjective covering `E → B`, triviality of
  `HomotopyClasses (Sing E) (n + 2) y` at every vertex gives it for `Sing B`. The relating
  `(n + 3)`-simplex in `Sing E` is pushed down (`Based.pushRel`).
- `subsingleton_homotopyClasses_real`: `Sing ℝ` has trivial classes in every degree
  (simplicially contractible, section 28).
- **`subsingleton_homotopyClasses_circle`**: for Mathlib's `Circle` and `Circle.exp : ℝ → S¹`,
  `HomotopyClasses (Sing S¹) (n + 2) x` is trivial at every vertex (`π₂ = π₃ = ⋯ = 0`).
  `subsingleton_homotopyClasses_basedCircle`: the same for `S(S¹, z)`.

**Based singular loops and the fundamental group** (`SingularLoops.lean`).
- `loopEquiv T t₀ : (Sing T).PtSimplex 1 (pt t₀) ≃ Path t₀ t₀` (parametrised by Mathlib's
  `StdSimplex.homeomorphI`); `basedLoopEquiv` for `S(T, t₀)`.
- `homotopyOfRelStruct₀`: a singular triangle `d₀ = f`, `d₁ = g`, `d₂ = const` gives an explicit
  `Path.Homotopy` (the triangle on the segments `((1 - u)(1 - s), u(1 - s), s)`).
- `toFundamentalGroup T t₀ : HomotopyClasses (Sing T) 1 (pt t₀) → FundamentalGroup T t₀`, well
  defined by the previous item, and `toFundamentalGroup_surjective`.

**`π₁ (Sing S¹)` is `π₁ (S¹)`** (`SingularCircle.lean`).
- `relStruct₀_of_homotopic`: path-homotopic singular loops of `Sing S¹` are related by a singular
  triangle. Lift both from `r` over `t₀`, the endpoints agree
  (`liftPath_apply_one_eq_of_homotopicRel`), fill the boundary (lift, lift, constant) in `Sing ℝ`,
  push down.
- `toFundamentalGroup_circle_bijective`, `circlePi1Equiv t₀`. `circlePi1EquivMul t₀ e` composes
  with Mathlib's `IsAddQuotientCoveringMap.fundamentalGroupEquiv` for `Circle.exp` (deck group
  `ℤ ∙ 2π`). `basedCirclePi1Equiv` for `S(S¹, t₀)`. These are bijections of sets. The repository
  has no group law on `HomotopyClasses`, so the group structure is Mathlib's, transported.

**Kan core of the nerve of a poset; maps from Kan complexes into preorder nerves**
(`PosetCore.lean`). Here a category whose hom-sets are empty or a point is a preorder `P`, with
Mathlib's `nerve P`. The factorization ("maximal") statement below is proved for **posets** only,
and "maximal" means only that every map from a Kan complex factors through `disc P`; no general
maximal Kan subcomplex is constructed.
- `nerve_le_of_kan`: for a Kan complex `K` and `g : K ⟶ nerve P`, every edge goes to an arrow
  `p ≤ q` with `q ≤ p` (fill `Λ[2, 0]` with a degenerate edge and the edge).
  `vertices_equiv_of_kan`: all vertices of the image of a simplex are pairwise equivalent.
- Posets: `vertices_eq_of_kan` (images are constant chains), `factor_of_kan` (every such `g`
  factors through `discToNerve : disc P ⟶ nerve P`, injective in each degree:
  `discToNerve_injective`), `kanComplex_disc` (`disc T` is Kan). **`maximal_kan_core`**: the
  constant chains form a Kan subcomplex containing the image of every map from a Kan complex.
- **Conditional CHPO contradiction** `not_kan_realizes_lt`: if `a < b`, no edge of a Kan complex
  maps to the arrow `a ≤ b` under a simplicial map to the nerve. So a model that realizes a
  nontrivial (antisymmetric) CHPO order by edges of a Kan complex, through a map to its nerve, is
  contradictory. This is conditional on that realization hypothesis. Section 15 notes the
  symmetric-order case (`kan_pathRel_collapse`). Nothing is claimed about Scott-continuous
  admissibility.

Blocked, with the exact missing prerequisite:
- **`K(S²)` (degree one versus degree zero, exact unitor obstruction).** It needs a pointed
  `2`-simplex of `Sing S²` that is not `RelStruct₀`-related to the constant one, i.e.
  `π₂(S²) ≠ 0`. The pinned Mathlib has no degree theory, no Hurewicz theorem and no computation
  of `π_n(Sⁿ)` (there is no `π_ n (sphere …)` result). Distinctness of two singular simplices with
  the same boundary is easy, but it is not the obstruction asked for and is not recorded as such.
- **`K(S³)` (distinct same-boundary tetrahedra, relative homotopy obstruction).** Same gap, with
  `π₃(S³) ≠ 0`.
- (Section 34 reduces both items exactly to `¬ ContractibleSpace S²`, `¬ ContractibleSpace S³`
  and proves the `S¹` case unconditionally. Section 36 proves both non-contractibility
  statements, so both items are now done unconditionally.)
- Lifting along coverings only kills `πₙ`, `n ≥ 2`, of spaces with contractible covers. It says
  nothing about simply connected spheres.
- Converse of `homotopic_of_relStruct₀` for a general space: building a singular triangle from a
  path homotopy needs a continuous collapse of a square onto a triangle. Not done. For `S¹` it is
  bypassed through the cover.
- Marked simplicial sets / marked posets and simplicial categories with contractible but not
  discrete mapping spaces: not treated. The core theorem is for nerves of preorders only.
- Comparison of `HomotopyClasses (Sing |X|)` with `HomotopyClasses X` for a general Kan `X`
  through the main theorem (`realizationUnit_isHomotopyEquivalence`): not stated. Transport of
  classes along a simplicial homotopy equivalence (with base-point change) is not in the
  repository.
- `circle`/`BZ` (combinatorial, sections 6 and 8 and main's `CircleGroup`, #22) are not compared
  with `Sing S¹`. A cocycle `Sing S¹ ⟶ BZ` read off from lifts would make that comparison
  possible. (On its own branch, PR #27, main was not merged. In the integration branch
  `claude/integrate-25-27` this section was renumbered from 18 to 31 and the conflicting
  imports and tests were resolved by keeping both sides; the comparison itself is still not
  done.)

Verification for this section: `lake build NaturalCoherence`, default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `GeometricSphereTests`) and
`lake env lean NaturalCoherence/Audit.lean`. The audit has 910 declarations, each depending only
on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new axioms. The toolchain
(`leanprover/lean4:v4.35.0`) and the Mathlib pin are unchanged.

### 32. The free decorated chosen Kan complex, transfinite of length `ω₁` (`DecoratedFree.lean`)

Section 27 has the local decorated theory and an algebraic fibrant replacement. That
replacement attaches a cell for every decorated horn at every stage, so it has no strict
universal property. This section builds the **free** object: one cell for each decorated horn,
and no filler equation imposed on a horn that already has a filler.

Why limit stages need care. A countably decorated horn `dom n i ℕ ⟶ X_λ` at a limit stage `λ`
may have each of its countably many simplices in some earlier stage without factoring through
any single earlier stage. Such a horn is new at `λ`, but this cannot be read off from `X_λ`
together with the image of one earlier stage. So the construction is iterated in the comma
category `C = Comma (𝟭 Type) DHornF`. An object is a simplicial set `X` with a type `D` and a map
`D → DHorn X`, where `DHorn X` is the type of decorated horns `⟨n, i, dom n i ℕ ⟶ X⟩` and `D`
lists the horns that already have a filler. The successor (`Step.succ`) attaches one
`(n+1)`-simplex along the ordinary horn part of each decorated horn of `X` that is not in the
image of `D` (`Step.New`, a single pushout of a coproduct of horn inclusions), then records every
decorated horn of `X` as filled. Mathlib's `SuccStruct.iterationFunctor` is applied with
`J = (ℵ₁).ord.ToType` (instance `NoMaxOrder J`). Colimits in `C` are computed componentwise,
so at limit stages the filled horns form the colimit of the earlier ones.

- **Filled = from an earlier stage.** `mem_range_of_lt` and `exists_lt_of_mem_range` (by
  `SuccOrder.limitRecOn`; the limit case uses `Types.jointly_surjective_of_isColimit` on the
  first component): a decorated horn of stage `j` is filled iff it is the image of a decorated
  horn of some stage `i < j`.
- **Monomorphisms and anodyne unit.** `transfinite` presents `unit A` as a transfinite
  composition of shape `J` of the step maps. Mathlib's `TransfiniteCompositionOfShape.mem_map`
  and `mem_incl_app` then give `mono_Xs_map`, `mono_ιs` and `mono_unit`. **`anodyne_unit`**:
  each step is a pushout of a coproduct of horn inclusions (`Step.anodyne_toNext`), and anodyne
  extensions (a left lifting class) are closed under transfinite composition.
- **Least stage.** `exists_stage` (from `exists_factor_dom_aleph_one`, i.e. `ℵ₁`-presentability
  of the decorated domains), `least`, `least_le`, `atLeast`, and **`atLeast_new`**: the
  factorization at the least stage is a new (unfilled) horn there.
- **Chosen fillers.** `fillDom` / **`freeFill : DecoratedFill (obj A)`**: the chosen filler of a
  decorated horn is the cell attached for it at the successor of its least stage
  (`horn_fillDom`).
- **Exactly one cell per decorated horn.** **`cellEquiv : (Σ j, NewAt A j) ≃ DHorn (obj A)`**
  (a stage and a new horn there map to the image horn). Injectivity is `cell_unique`: two cells
  for the same horn of `obj A` have the same stage and the same horn, using the monomorphisms
  `ιs`. Also `fill_cell`: the chosen filler of the horn of a cell is that cell.
- **Strict universal property.** For any `K : SSet.{0}` with `DK : DecoratedFill K` and
  `x : A ⟶ K`: `lift` (built with `Functor.WellOrderInductionData` on `j ↦ (X_j ⟶ K)`, sending
  each new cell to `DK.fill` of the image horn), `unit_lift`, **`lift_strict`**
  (`DecoratedStrict`), **`hom_ext_of_strict`** / **`lift_unique`** (by `SuccOrder.limitRecOn`: a
  strict map is forced on every cell by `cellObj_strict`), and
  **`homEquiv : {f : obj A ⟶ K // DecoratedStrict f (freeFill A) DK} ≃ (A ⟶ K)`**.
- Consequences: `kanComplex_obj`; `toReplacement` (the unique strict map to section 27's
  replacement under `A`, `unit_toReplacement`, `toReplacement_strict`); the native reading
  `nativeFree` / `nativeFreeUnit` (via `fillEquiv`, as for `nativeReplacement`).
- **Test.** `free_fill_depends_on_extra`: there are `A`, an ordinary horn `Λ[1,0] ⟶ obj A` and
  two families of extras with different chosen free fillers. The proof maps to
  `indiscTwisted` (section 27's test) by the strict extension of the identity.

Scope and limits.

- Everything is in `SSet.{0}` with extras indexed by `ℕ`, as in section 27.
- The construction is noncomputable. It uses `Classical.choice`: Mathlib's iteration chooses
  its colimits, and the least stage and its factorization are chosen. The audit lists
  `Classical.choice` for every declaration.
- The strict universal property here is stated for ordinary simplicial sets with decorated
  fillers (`DecoratedStrict`). Its native form, for arbitrary native Kan complexes, is section 33.
- Natural filling and the pointed comparison statements for native choices: section 33.
  Functoriality of `obj` in `A` follows from `homEquiv` but is not stated.
- `cellEquiv` counts cells by their decorated horns. A separate statement that distinct cells
  are distinct nondegenerate simplices of `obj A` is not proved. `free_fill_depends_on_extra`
  gives one instance of distinctness.
- Tests: section `DecoratedFreeTests` of `Tests.lean`. Axioms: section 32 of
  `FixedShellsAudit.lean` (24 declarations, `#guard_msgs`).

### 33. The native universal property of the free decorated object; native natural filling (`NativeDecoratedFree.lean`)

Section 32 proves the strict universal property of `obj A` against ordinary simplicial sets with
decorated fillers. This section transfers it to the native interface
`HigherLambdaModel.Lambda.ExtensionalKan` and builds natural filling and pointed comparison on
top. Namespace `NaturalCoherence.NativeFree`.

Native maps versus ordinary maps (any native simplicial sets `S T`; nothing is assumed):

- `ofOrdinary : (S.ordinary ⟶ T.ordinary) → NativeSimplicialMap S T`, defined degreewise through
  `ordinaryDegree`; its face and degeneracy laws come from `ordinary_face`, `ordinary_degen` and
  naturality.
- Round trips **`ordinary_ofOrdinary`** and **`ofOrdinary_ordinary`**, hence `mapEquiv`; also
  `ofOrdinary_id`, `ofOrdinary_comp` (with the existing `ordinary_id`, `ordinary_comp`).
- Reflection of filler preservation: **`nativeStrict_ofOrdinary_iff`** and `strictMapEquiv`
  (strict native maps ≃ strict decorated maps, through section 27's `strict_iff` and
  `fillEquiv`); `nativeStrict_id`, `nativeStrict_comp`; `decoratedStrict_comp` and
  `decoratedStrict_transport_iff` (strictness out of transported fillers).
- Native views: `fromOrdinaryNative X T : NativeSimplicialMap (ordinaryNative X) T ≃ (X ⟶
  T.ordinary)` and `ordinaryNativeMapEquiv X Y : (X ⟶ Y) ≃ NativeSimplicialMap (ordinaryNative
  X) (ordinaryNative Y)`, whose forward map is the existing `ordinaryNativeMap`; naturality
  `fromOrdinaryNative_comp_ordinaryNativeMap`, `fromOrdinaryNative_comp`.

Native strict free extension (for **every** native Kan complex `T`):

- `freeNativeFill A` and `univKan A` are the native fillers and the native Kan complex of section
  32's `nativeFree A`, definitionally (`nativeFree_nativeFill`, `univKan_eq_nativeFree`, `rfl`).
- `nativeStrict_iff`: a native map out of the free object is strict iff its ordinary map
  `obj A ⟶ T.ordinary` is decorated-strict.
- `nativeLift A T x`, **`nativeLift_strict`**, **`nativeLift_unit`** (unit law),
  **`nativeLift_unique`**, `nativeHom_ext`, **`nativeHomEquiv`** and `nativeFreeHomEquiv` (the
  same equivalence stated literally with `nativeFree A` and `nativeFreeUnit A`),
  `nativeLift_comp_strict` (naturality in strict native maps), `nativeLift_self`.

Native uniform natural filling:

- `NativeNatOp A S`: for every native Kan complex `T` and native input
  `x : ordinaryNative A ⟶ T`, a native map `ordinaryNative S ⟶ T`, commuting with all strict
  native maps. **`NativeNatOp.equiv : NativeNatOp A S ≃ (S ⟶ obj A)`** (Yoneda at the universal
  native input).
- `NativeUniformBoundary A n := ∂Δ[n] ⟶ obj A`, `boundaryEval`, `IsNativeNaturalFiller`.
  **`nativeNaturalFillerEquiv`**: native natural fillers of `b` are in bijection with extensions
  of `b` along `∂Δ[n] ⟶ Δ[n]` in `obj A`. So the universal instance is the only obstruction
  (`exists_nativeNaturalFiller_iff`), natural fillers are unique exactly when that extension is,
  and `exists_nativeNaturalFiller_iff_forall_eval`: a filler exists iff every evaluated boundary
  extends in every `T.ordinary`.
- `isContractibleKan_obj` (from `anodyne_unit` and `isContractibleKan_of_anodyne`),
  **`nativeUniformNaturalFilling`**: if `A` is weakly contractible, every uniform boundary of
  every dimension has a native natural filler. **`forall_exists_nativeNaturalFiller_iff`**: this
  characterizes weak contractibility of `A`.

Pointed comparison class and generated vertices:

- `obj A` has generated vertices (a filled decorated `Λ[1, i]`-horn adds an edge with a new
  endpoint). `decoratedStrict_toDisc` (every map into a discrete simplicial set is strict),
  `mapπ₀_unit_injective`, `mapπ₀_unit_surjective`, `mapπ₀_unit_bijective`,
  **`exists_unit_vertex_component`**: every vertex of `obj A`, generated or not, lies in the
  component of the unit image of an input vertex.
- **`nativeNaturalFiller_iff_pointed`**: for any vertex `y` and any pointed sphere `f` at `y`
  that is freely homotopic to `b` (the compatibility hypothesis), `b` has a native natural filler
  iff `HomotopyClasses.mk f = HomotopyClasses.one`. The criterion does not depend on the choice
  of `y` and `f`; `HomotopyClasses.mk_eq_one_iff` is the bridge to `RelStruct₀`.
- **`nativePointedComparison`**: a choice exists with base point `unit a` for an input vertex
  `a`.
- `ptPush`, `relStructPush`, `HomotopyClasses.mapOf` (pushforward with an explicit base-point
  equation), `mapOf_one`, `mapOf_comp`, `mapOf_congr`. `evalMap A T x : obj A ⟶ T.ordinary` (with
  `evalMap_eq`, `evalMap_universal`, `evalMap_comp_strict`, `evalMap_app_unit`: the base point
  `unit a` goes to the image of `a` under the input), `evalClass`. **`evalClass_natural`**: for a
  strict native map `g : T ⟶ T'`, pushing the evaluated class along `g` gives the class evaluated
  at `g ∘ x`. `evalClass_eq_one`: a trivial class evaluates to the trivial class everywhere.

Scope and limits.

- `SSet.{0}`, extras indexed by `ℕ`, as in sections 27 and 32. No new axioms; the audit lists
  `Classical.choice` for most declarations (through `DecoratedFree.lean` and the proofs).
- The comparison class itself is not unique: two pointed spheres freely homotopic to `b` at the
  same vertex can differ by the change-of-base-point action. Only triviality is proved to be
  choice-independent, and that is all that is claimed.
- Existence of a generated vertex outside the image of the unit, for a specific `A`, is not
  proved as a separate statement; the results above hold for all vertices, generated or not.
- No group structure on `HomotopyClasses` is used or defined (see "What remains").
- Tests: section `NativeDecoratedFreeTests` of `Tests.lean`. Axioms: section 33 of
  `FixedShellsAudit.lean` (53 declarations, `#guard_msgs`).

### 34. Actual spheres: quotient maps, relative homotopy comparison, exact `S²`/`S³` obstructions (`SingularRelHomotopy.lean`, `SphereQuotient.lean`, `ActualSpheres.lean`)

Built on the integration head `9b0fde9` (sections 28-31). Sections 32 (`DecoratedFree.lean`) and
33 (`NativeDecoratedFree.lean`) come from the other branches; this section does not use them. All spaces are actual topological
spaces: `Sⁿ⁺¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1`, with Mathlib's singular
complex `TopCat.toSSet.obj Sⁿ⁺¹`. No `K(A, n)` or other algebraic model stands in for a sphere.

**Based relative homotopy comparison** (`SingularRelHomotopy.lean`, any `T : TopCat.{0}`, any
pointed `f : (Sing T).PtSimplex (n + 1) (pt t₀)`, `∂Δⁿ⁺¹ = boundarySet (n + 1)`, the points with a
zero barycentric coordinate):
- `homotopyRelOfRelStruct₀`: a `RelStruct₀ f const` gives Mathlib's
  `(cont f.map).HomotopyRel (const t₀) ∂Δⁿ⁺¹`, along the straight-line prism
  `prismPt t z = (1 - t) δ₀ z + t v₀`.
- `relStruct₀OfHomotopyRel`: conversely. `prismMap : I × Δⁿ⁺¹ → Δⁿ⁺²` is a continuous
  surjection from a compact space to a Hausdorff space (`prismPt_surjective`,
  `isQuotientMap_prismMap`), and its fibres are points except over `v₀`
  (`prismPt_injective`). The homotopy, which is constant at `t = 1`, descends to an
  `(n + 2)`-simplex with faces `(f, const, …, const)`.
- **`relStruct₀_const_iff_homotopyRel`** and **`homotopyClasses_mk_eq_one_iff`**: the class of
  `f` in `HomotopyClasses (Sing T) (n + 1) (pt t₀)` is the base point iff `f` is null-homotopic
  relative to `∂Δⁿ⁺¹`. For `n = 0` this is the null-homotopic case of the converse left open in
  section 31 (a general space, a loop against the constant loop). The case of two arbitrary
  loops `f ≃ g` is still not done.
- Helpers: `exists_map_succAbove_of_weights_eq_zero` (a point with `x_j = 0` lies on face `j`),
  `cont_ptSimplex_of_mem_boundary`, `simplexOfCont`, `face_simplexOfCont`, a `T2Space` instance
  for `StdSimplex ℝ (Fin k)`.

**The quotient map `Δⁿ⁺¹ → Sⁿ⁺¹`** (`SphereQuotient.lean`). Write `c = n + 2`, `b` for the
barycenter, `u = (1/√c, …)` for the north pole, and `ρ x = 1 - c · minᵢ xᵢ` for the gauge
(`0` exactly at `b`: `vec_eq_zero_iff`; `1` exactly on `∂Δ`: `gauge_eq_one_iff`; positively
homogeneous: `gauge_eq_of_vec_eq_smul`). The map is
`q x = cos (π ρ x) • u + (sin (π ρ x) / ‖x - b‖) • (x - b)`.
- `norm_qFun`, `continuous_qFun` (squeeze at the barycenter), `q n : C(Δⁿ⁺¹, Sⁿ⁺¹)`.
- `q_of_mem_boundary` (`∂Δ ↦ south = -u`), `q_bary` (`b ↦ north`), `north_ne_south`.
- **`q_eq_iff`**: `q x = q y ↔ x = y ∨ (x ∈ ∂Δ ∧ y ∈ ∂Δ)`. Proof: the `u`-component gives
  `ρ x = ρ y` (`cos` is injective on `[0, π]`), the radial parts give `x - b = λ (y - b)` with
  `λ > 0`, and homogeneity forces `λ = 1`.
- **`q_surjective`**: the poles, and otherwise `θ = arccos ⟨u, y⟩ ∈ (0, π)` along the direction of
  the hyperplane component, rescaled by the gauge.
- `isQuotientMap_q`. **`quotientHomeomorph n : Quotient (boundarySetoid n) ≃ₜ Sⁿ⁺¹`**: the
  quotient `Δⁿ⁺¹/∂Δⁿ⁺¹` is homeomorphic to the standard sphere.

**Exact obstructions** (`ActualSpheres.lean`). `sigma n : (Sing Sⁿ⁺¹).PtSimplex (n + 1) (pt south)`
is the singular simplex `q n` (`cont_sigma`).
- `sigma_ne_const` (unconditional): it differs from the constant simplex, which has the same
  boundary.
- `contractible_of_homotopyRel`: a null-homotopy of `q` relative to `∂Δ` descends along the
  quotient map `I × Δⁿ⁺¹ → I × Sⁿ⁺¹` (`prodQ`) to a null-homotopy of `id Sⁿ⁺¹`.
- `subsingleton_of_contractible`: if `Sⁿ⁺¹` is contractible, every `HomotopyClasses` of
  `Sing Sⁿ⁺¹` (every degree, every vertex) is trivial (section 28's `simpliciallyContractible_toSSet`).
- **`sigma_class_eq_one_iff`**: `HomotopyClasses.mk (sigma n) = one ↔ ContractibleSpace Sⁿ⁺¹`.
  The same holds in the forms `relStruct₀_sigma_iff`, `homotopyRel_q_iff`, `subsingleton_iff` and
  `sphere_sigma_extends_iff` (the pointed boundary `∂Δ[n + 2] ⟶ Sing Sⁿ⁺¹` with faces
  `(sigma n, const, …)` has a filler).
- `SphereNotContractible n := ¬ ContractibleSpace Sⁿ⁺¹` is the non-nullhomotopy criterion:
  through Mathlib's `contractible_iff_id_nullhomotopic`, it says the identity of the sphere is
  not null-homotopic.

Proved unconditionally:
- **`S¹`**: `not_contractibleSpace_circle` (a contractible space is simply connected, but
  Mathlib's `fundamentalGroupEquiv` for the quotient covering `exp : ℝ → Circle` identifies
  `π₁` with `ℤ ∙ 2π`), `sphOneHomeomorphCircle` (`ℝ² ≅ ℂ` through
  `Complex.orthonormalBasisOneI`), `sphereNotContractible_zero`. Hence `S1.sigma_class_ne_one`,
  `S1.not_relStruct₀`, `S1.not_homotopyRel`, `S1.not_extends`, `S1.not_subsingleton`. The whole
  route (quotient map, comparison, descent, criterion) is verified in dimension one.
- `S²` and `S³`: the quotient maps and homeomorphisms (`n = 1, 2`), the distinctness of the
  degree-one simplex from the constant one (`S2.degreeOne_ne_degreeZero`, `S3.tetrahedra_ne`,
  `S3.same_boundary`), and the exact equivalences `S2.class_ne_iff`, `S3.class_ne_iff` and
  `S3.homotopyRel_iff`.

**Open at the time of this section (closed by section 36).** `SphereNotContractible 1` (`S²`) and
`SphereNotContractible 2` (`S³`). The pinned Mathlib has no Brouwer fixed point theorem, no
no-retraction theorem for balls, no degree theory, no Mayer–Vietoris/excision for singular
homology (only homotopy invariance and `H₀`), and no computation of `π_n Sⁿ`. The repository has
none of these either. Lifting along coverings does not apply (the spheres are simply connected).
The negative statements are therefore stated as implications from that hypothesis alone:
- `S2.not_relStruct₀`: no singular tetrahedron of `S²` relates the degree-one triangle to the
  constant one.
- `S2.not_extends`: the boundary `(sigma 1, const, const, const)` of `Δ[3]` has no filler.
- `S3.not_homotopyRel`: the two tetrahedra with the same boundary are not homotopic relative
  to `∂Δ³`.
- `S3.not_relStruct₀`.

The hypothesis is never assumed elsewhere, and no axiom is added. Each implication is also an
equivalence (`*_iff`), so these statements are exactly as strong as the criterion and no stronger.
The pentagon/unitor consumers of earlier sections are not instantiated here. "Exact unitor
obstruction" is matched to the degree-one versus degree-zero class from the task description,
not to a manuscript statement.

Not done:
- `S² ≇ S³ ≇ pt` and the group structure on these classes. The classes are pointed sets, as in
  section 5.
- Free homotopy versus based. Not needed: the criterion is free (contractibility), and the
  converse direction goes through simplicial contractibility.
- A general maximal Kan core for simplicial categories with empty or contractible mapping spaces.
  (Section 39 defines the core of a simplicial set, the simplices whose edges are invertible, and
  proves its Kan-free consequences; that the core is Kan is taken as an explicit hypothesis there
  and reduced to `CoreOuterHornsFill` in section 41, and maximality is not proved.)
  Section 31 covers preorders only. It was not attempted, because the sphere route gave exact
  reductions plus a verified `S¹` case.

Verification: `lake build NaturalCoherence`, default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `ActualSphereTests`, including
`#guard_msgs` axiom checks for `S2.not_relStruct₀` and `S1.sigma_class_ne_one`), and
`lake env lean NaturalCoherence/Audit.lean`. The audit now has 962 entries, each depending on at
most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new axioms. The toolchain and
the Mathlib pin are unchanged.

### 35. The universal comparison class of two uniform loops on the free chosen Kan complex on `Δ[0]` (`FreePointComparison.lean`)

Built on sections 32 and 33. The object is `K0 = univKan Δ[0]` (definitionally
`nativeFree Δ[0]`, `K0_eq_nativeFree`), and the generator `gen` is the unit image of the input
vertex. Comparison classes are the exact-track classes `VerticalClasses.Hom K p q`: `2`-cells
modulo **one** exact `Path3`, not a zigzag.

**Prescribed boundaries (any weakly contractible input `A`).** `obj A` is a contractible Kan
complex by the anodyne unit (`isContractibleKan`, through `isContractibleKan_obj`), so:
- `exists_native_simplex`: compatible native faces bound a native simplex.
- `exists_native_edge`: any two vertices are joined.
- `nonempty_path2`: parallel native paths have a comparison witness.
- `nonempty_path3`: any two witnesses are joined by one exact `Path3`.
- `uniqueHom`, `hom_subsingleton`: the comparison set is a singleton.

All of this holds at every vertex, including generated ones.

**The track torsor collapses.** `NativeGeometricPi2Torsor.lean` makes every comparison set a free,
transitive `π₂`-set. Freeness together with the singleton comparison set gives
`carrierPi2_subsingleton` and `pi2_subsingleton` (Mathlib's `π_ 2` of the realization), and
`trackDiffPi2_eq_one`.

**Uniform loops at the generator.** A uniform loop is `p : K0.PathSpace gen gen`.
- **`universalClass p q`** with `universalClass_unique`.
- `universalClass_eq_ofPath2`: it is the class of every witness.
- `exists_witness`.
- **Classes versus witnesses:** `witnesses_joined` gives one exact `Path3` between any two
  witnesses. Neither the witnesses nor the `Path3` are claimed to be unique.
- `exists_path_gen`: every vertex, generated or not, is joined to `gen`. Generated vertices are
  never assumed equal to `gen`.
- `pi2_gen_subsingleton`.

**Natural transport.**
- Native maps act on paths, `2`-cells, exact `3`-cells and classes: `mapPath`, `mapPath2`,
  `mapPath3`, `mapHom`, with `mapHom_comp`, `mapHom_id` and `mapHom_heq`. Strictness is not used
  here.
- A pointing of `T` is a native map `x` from the native point, and `basept x` is its vertex.
- `ev T x = nativeLift Δ[0] T x`, with `ev_strict`, `ev_gen` (`gen ↦ basept x`), `ev_unique`,
  `ev_natural`, `basept_natural` and `ev_self`.
- `evClass T x p q := mapHom (ev T x) (universalClass p q)`.
- `evClass_eq_mapHom_ofPath2`: it is the image of every universal witness.
- `evWitnesses_joined`.
- **`evClass_natural`**: for strict `g` with `g ∘ x = x'`, `mapHom g (evClass T x p q)` is
  `HEq` to `evClass T' x' p q`. The evaluated loops agree only propositionally, hence `HEq`.
- `evClass_unique_strict`.

**Scope.**
- This is the special case of loops at the generator of the free object on `Δ[0]`, or more
  generally of parallel paths in the free object of a weakly contractible input. At an arbitrary
  base point of an arbitrary native Kan complex the comparison set is a `π₂`-torsor, and a
  comparison class there depends on the choice of a reference (`trackRefEquiv`). Section 33's
  comparison class is likewise determined only up to change of base point. Neither statement
  changes here.
- `evClass T x p q` is one class in `T`. `T`'s comparison set is in general not a singleton. Its
  distinguished status comes from naturality and independence of the universal witness, not from
  uniqueness in `T`.
- Not proved: that some `K0.Path2 p q` has two distinct elements. This is expected, but
  distinctness of attached cells as simplices is still open from section 32. Also not proved: a
  uniqueness statement for `Path3` witnesses (only their existence).
- `SSet.{0}`, extras indexed by `ℕ`.
- Tests: section `FreePointComparisonTests` of `Tests.lean`. It includes `#uses` dependency
  guards: `universalClass_unique` reaches `DecoratedFree.anodyne_unit` and
  `isContractibleKan_iff_forall_extends` but not `trackSmul_free`; `pi2_gen_subsingleton` reaches
  `trackSmul_free`; `evClass_natural` reaches `nativeLift_comp_strict`.
- Axioms: section 35 of `FixedShellsAudit.lean` (49 declarations, `#guard_msgs`). Each uses at
  most `propext`, `Classical.choice` and `Quot.sound`. The map constructions use only `propext`
  and `Quot.sound`.

### 36. No-retraction, Brouwer, and non-contractibility of every sphere (`BallNoRetraction.lean`, `SphereNonContractible.lean`)

Built on `6861114` (section 34). This closes the criterion section 34 left open:
`SphereNotContractible 1` and `SphereNotContractible 2` are now theorems, and so are the
`S²`/`S³` obstructions. There is no hypothesis and no axiom, and `K(A, 2)` plays no part. The
spheres are still `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1`.

**Route.** The proof is analytic. It does not use Sperner's lemma or homology. Sperner would
need a simplicial-complex parity theory (door counting on iterated subdivisions with labels),
and Mathlib has none at this pin. Every analytic ingredient, however, is already in Mathlib:
change of variables, smoothing by convolution, Lagrange interpolation, a degree bound for
`det (X • A + B)`, and the Banach fixed point theorem. The argument is Kannai's proof of the
no-retraction theorem, for `E = ℝᴺ`, any `N`:

- `no_C1_retraction`: there is no `r` that is `C¹` on an open `U ⊇ B̄`, has `‖r‖ = 1` on `B̄`
  and `r = id` on the sphere. Put `g = r - id` on `B̄` and `0` outside. It is `C`-Lipschitz on
  `E`: on `B̄` by the mean value inequality, and across the sphere by `norm_sub_radial_le`. For
  `0 < t < 1/(C+1)`, `f_t = id + t • g` is injective on `E`, and it maps the open ball onto
  itself (Banach fixed point theorem for `y - t • g`). On the ball, `Df_t = id + t (Dr - id)`
  has positive determinant (`det_pos_of_norm_lt`). Change of variables gives
  `∫_ball det Df_t = vol ball`. For each `x`, `t ↦ det (id + t (Dr x - id))` is a polynomial
  of degree `≤ N` (`exists_poly_det`, via `Polynomial.natDegree_det_X_add_C_le`). Lagrange
  interpolation at `N + 1` nodes in `(0, 1/(C+1))` (`interp`) moves the identity to `t = 1`:
  `∫_ball det Dr = vol ball > 0`. But `det Dr = 0`, because `⟪r, Dr v⟫ = 0` and
  `r ≠ 0` (`det_fderiv_eq_zero_of_norm_eq_one`). Contradiction.
- `exists_fixedPoint_of_C1`: Brouwer for `C¹` maps `h` with `h(B̄) ⊆ B̄`. A fixed-point-free
  `h` gives `r x = x + λ(x)(x - h x)`, where `λ` is the nonnegative root of
  `‖x + λ(x - h x)‖ = 1`. The discriminant is positive on a neighbourhood of `B̄`, so `r` is
  `C¹` there, and `r = id` on the sphere.
- `exists_fixedPoint`: **Brouwer's fixed point theorem** for continuous `h`. The fixed-point
  defect has a positive minimum `δ` on `B̄`. Mathlib's convolution smoothing gives a smooth map
  within `δ/2`, which is rescaled into `B̄` and still has no fixed point.
- `no_retraction`: no continuous retraction `B̄ → S` (apply Brouwer to `-r ∘ radial`).
- **`not_contractibleSpace_sphere`**: the unit sphere of `ℝᴺ` is not contractible, for every
  `N`. A contraction `H` factors through the cone quotient `I × S → B̄`, `(s, y) ↦ (1 - s) y`
  (compact to Hausdorff, as in section 34). This gives a retraction `R`, and `-R ∘ radial`
  has no fixed point.

**Consequences** (`SphereNonContractible.lean`, namespace `ActualSpheres`):
- `sphereNotContractible n` for all `n`, including `sphereNotContractible_one` (`S²`) and
  `sphereNotContractible_two` (`S³`). For `n = 0` this is a second proof, independent of the
  `π₁` proof in section 34.
- For every `n`: `sigma_class_ne_one'`, `isEmpty_relStruct₀`, `isEmpty_homotopyRel`, `no_filler`,
  `not_subsingleton`.
- `S2.class_ne_one`, `S2.isEmpty_relStruct₀`, `S2.no_filler` (the boundary
  `(sigma 1, const, const, const)` of `Δ[3]` has no filler), and `S2.not_subsingleton`. This is
  the degree-one versus degree-zero obstruction in `π₂ (Sing S²)`.
- `S3.isEmpty_homotopyRel` (the two tetrahedra with the same boundary are not homotopic relative
  to `∂Δ³`), `S3.class_ne_one`, `S3.isEmpty_relStruct₀` and `S3.no_filler`.

The conditional statements of section 34 are unchanged; the new ones instantiate them.

Not done: Sperner's lemma, simplicial or singular homology of spheres, and degree theory. None of
them is needed now. The general-dimension `π_n Sⁿ ≠ 0` (as non-triviality of the class of
`sigma n`) is proved for every `n`, but no group structure or `≅ ℤ` computation is attempted.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `SphereNonContractibleTests`, with
`#guard_msgs` axiom checks for `no_C1_retraction`, `not_contractibleSpace_sphere`,
`S2.class_ne_one`, `S2.isEmpty_relStruct₀`, `S3.isEmpty_homotopyRel` and `S3.isEmpty_relStruct₀`),
and `lake env lean NaturalCoherence/Audit.lean`. There are 31 new audit entries, 993 in total,
and each depends on at most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new
axioms, no `native_decide`. The toolchain and the Mathlib pin are unchanged.

### 37. Low pointed homotopy classes of the actual spheres; the class set behind `π₂ (Sing S³)` is a singleton; the missed-point criterion (`SphereApprox.lean`, `SphereLowHomotopy.lean`)

Built on public `main` at `95c0374` (sections 34-36). The spheres are still
`Sⁿ⁺¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1` with Mathlib's singular complex. No
homotopy group of a sphere is assumed, no degree is defined, no axiom is added, and no `K(A, n)`
or other algebraic model stands in for a sphere. Brouwer (section 36) is not reproved.

Scope of "trivial" in this section: the **set** `HomotopyClasses (Sing Sⁿ⁺¹) (k + 1) x` of pointed
classes is a singleton (it contains the constant class `HomotopyClasses.one`). No group law is
constructed on these sets, so `S3.pi2_trivial`, `S3.pi1_trivial` and `S2.pi1_trivial` are
statements about singleton sets of pointed classes, not about a constructed group.

**Generic topology** (`SphereApprox.lean`, only Mathlib). `E` a finite-dimensional real inner
product space, `X` compact with a continuous injection `π : X → V`, `finrank V + 1 < finrank E`:
- **`nullHomotopyRel_of_finrank_lt`**: every continuous `f : X → sphere (0 : E) 1` with `f = t₀` on
  `B ⊆ X` is homotopic to the constant map `t₀` relative to `B` (Mathlib's `HomotopyRel`).
- Steps: `exists_differentiable_near` (Stone–Weierstrass for the subalgebra of `F ∘ π`, `F`
  differentiable; `diffSubalgebra_separatesPoints` uses `SeparatingDual`), `exists_missed` (the
  cone `(v, s) ↦ s • G v` has range with dense complement by Mathlib's
  `Differentiable.dense_compl_range_of_finrank_lt_finrank`, which gives a unit vector `p` far
  from `t₀` that is no direction of `G`), the cut-off `cutoff` and the normalized deformation
  `f ≃ f₁` (relative to `B`), and **`homotopyRelConstOfMissed`**: a map missing `p` (with
  `t₀ ≠ p`) is contracted relative to `B` along Mathlib's `stereographic` projection from `p`.

**Actual spheres** (`SphereLowHomotopy.lean`, namespace `ActualSpheres`). `coords k` (the first
`k + 1` barycentric coordinates) injects `Δᵏ⁺¹` into `ℝᵏ⁺¹`; the comparison is section 34's
`homotopyClasses_mk_eq_one_iff`.
- **`homotopyClasses_eq_one_of_lt`**, **`subsingleton_homotopyClasses_of_lt`**: for `k < n`,
  `HomotopyClasses (Sing Sⁿ⁺¹) (k + 1) x` is a singleton at **every** vertex `x`
  (`exists_pt_eq`). `nonempty_relStruct₀_of_lt`, `boundary_extends_of_lt` (every
  `∂Δ[k + 2] ⟶ Sing Sⁿ⁺¹` extends, via section 5's `forall_extends_iff_subsingleton`).
- **`S3.pi2_trivial`** (the set of pointed `2`-classes of `Sing S³` is a singleton at every
  vertex), `S3.pi1_trivial`, `S3.triangle_relStruct₀`, `S3.every_boundary_three_extends`,
  `S3.every_boundary_two_extends`, `S2.pi1_trivial`, `S2.every_boundary_two_extends`. These are
  singleton sets of pointed classes; no group law is constructed.
- **Missed-point criterion, any dimension** (`homotopyClasses_eq_one_of_not_surjective`): a
  pointed simplex of `Sing Sⁿ⁺¹` whose map misses a point is in the constant class. With
  section 36: `surjective_of_class_eq_sigma` (every pointed simplex in the class of `sigma n` is
  surjective), `surjective_cont_sigma`, `class_ne_of_missed`.
- Pointed tetrahedra of `S³` (boundary at the base point): `S3.tetrahedron_class_eq_one_of_missed`
  (a pointed tetrahedron missing a point lies in the constant class; the tetrahedron itself need
  not be constant), `S3.class_ne_sigma_of_missed` (it is not in the class of `sigma 2`),
  `S3.surjective_of_class_eq_sigma`. The same for pointed triangles of `S²`:
  `S2.triangle_class_eq_one_of_missed`, `S2.class_ne_sigma_of_missed`,
  `S2.surjective_of_class_eq_sigma`.
- The test of the generic theorem (`SphereLowHomotopyTests`) is stated for an arbitrary compact
  space with a continuous injection into `ℝ²` and target `S³`, not for a specific square.

**Inequivalence versus numerical degree.** Sections 34 and 36 (PR #34) already prove, without any
degree, that the class of `sigma n` differs from the constant class: `S2.class_ne_one`,
`S2.isEmpty_relStruct₀`, `S2.no_filler`, `S3.class_ne_one`, `S3.isEmpty_homotopyRel`,
`S3.isEmpty_relStruct₀`, `S3.no_filler`. That is an inequivalence of two classes, not the
computation of a number. This section adds the criterion that separates the two classes
geometrically (missing a point forces the constant class), still without defining a degree.

**Not done, with the exact missing bridge.**
- **`π₂ (Sing S²) ≃ ℤ`.** Not proved. What is proved about this set: it is not a singleton
  (`S2.not_subsingleton`, section 36), the class of `sigma 1` is not the constant class, and every
  non-surjective pointed triangle is in the constant class. A bijection with `ℤ` needs one of:
  (a) the homotopy lifting property of the Hopf map `S³ → S²` for `Δ² × I` relative to
  `∂Δ² × I ∪ Δ² × {0}` (a Serre fibration with fibre `S¹`), giving the connecting bijection
  `π₂ (S²) ≃ π₁ (S¹)`. Of the other inputs of that exact sequence, the following are available as
  statements about sets: the pointed class sets of `Sing S³` in dimensions `2` and `1` are
  singletons (this section) and `π₁ (S¹) ≃ ℤ` (Mathlib, section 31). Or
  (b) a degree theory or a computation of `H₂ (S²)`. Mathlib at this pin has neither the
  lifting property nor Mayer–Vietoris/excision. A group structure on `HomotopyClasses` is also
  not in the repository (section 36), so "`= ℤ`" could at present only mean a bijection of sets.
- **Numerical degree of the quotient triangle `sigma 1`, of `sigma 2`, and of the unitors.** No
  degree map is defined, so no number (in particular neither `1` for `sigma 1` nor the normalized
  label `-1` for the unitors) is claimed. The orientation convention that such a statement would
  have to fix is the one of `q n` (`SphereQuotient.lean`): vertex order of `Δⁿ⁺¹`, boundary to
  `south = -u`, barycenter to `north = u`, with `u = (1/√(n+2), …)`. The unitor labels of the
  repository (`lab_leftUnitorPath2 = -b 1 g`, `lab_rightUnitorPath2 = -b g 1`, section 20) live in
  `N(G) × K(A, 2)`; there is no chosen Kan structure on `Sing S²` in the repository whose
  composition of the degenerate loop is `sigma 1`, so the actual-`S²` unitors are not defined
  here and are not identified.
- **`S³` tetrahedra: constant class versus class of `sigma 2`.** What is available is the constant
  class (that of the constant tetrahedron, which by the criterion above also contains every
  non-surjective pointed tetrahedron) and the class of `sigma 2`, which differs (section 36). No
  degree is attached to either. A statement `deg (sigma 2) = 1` would need
  `π₃ (S³) ≃ ℤ`, which is further away than `π₂ (S²)` (no Freudenthal suspension, no Hopf degree
  theorem at this pin).

Verification: `lake build NaturalCoherence`, the default `lake build`, and the four check files
`Audit.lean`, `Tests.lean` (section `SphereLowHomotopyTests`, with `#guard_msgs` axiom checks),
`FixedShellsAudit.lean`, `FixedShellsTests.lean`. There are 40 new audit entries (1033 in total); each new declaration depends on at most
`propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new axioms, no `native_decide`.
The toolchain and the Mathlib pin are unchanged.

### 38. Natural pointed loops, natural comparison families and their coherence (`NaturalLoopComparison.lean`)

Built on section 35 (namespace `NaturalCoherence.FreePoint`, reusing its `mapPath`, `mapPath2`,
`mapPath3`, `mapHom`, `K0`, `gen`, `UniformLoop`, `universalClass`, `ev` and `evClass`). The
pointed-family results are ported from draft PR #36 (`NativeUniversalComparison.lean`); the parts
of #36 that duplicated section 35 are not re-added.

**Strict maps preserve the chosen vertical structure (new).** `transPath2` and `symmPath2` are
faces of chosen fillers of `3`-horns, so for a native map `f` with
`NativeStrict f K.nativeFill L.nativeFill`:
- **`mapPath2_transPath2`**, **`mapPath2_symmPath2`**: equalities of native `2`-cells.
- **`mapHom_compose`**, **`mapHom_inverse`**: compatibility of `mapHom` with
  `VerticalClasses.compose` and `VerticalClasses.inverse`.
- `mapHom_identity` (no strictness needed).

**Explicit transport.** `Path2.recast`, `Path3.recast`, `Hom.recast` read a cell or class with
other names for its boundary edges, given equalities of edge simplices; `Hom.recast_rfl`,
`Hom.recast_recast`, `Hom.recast_identity`, `mapHom_recast`, and (new) `Hom.recast_compose`,
`Hom.recast_inverse`.

**Natural pointed loops (from #36).** `NaturalLoop`: a loop at the base point of every pointed
native Kan complex `(T, x)`, natural in strict native maps.
**`NaturalLoop.equiv : NaturalLoop ≃ UniformLoop`** (Yoneda, #36's `UniformLoop.equiv`). A generic
`NativeNatOp Δ[0] Δ[1]` corresponds to an edge of `obj Δ[0]` with arbitrary endpoints, so it does
not by itself give a natural pointed loop; the docstring of `FreePointComparison.lean` that said
otherwise is corrected. Also `pointEquiv`, `pointInput`, `basept_pointInput`, `comp_pointInput`.

**Natural comparison families (from #36).** `classAt ℓ ℓ' T x := Hom.recast _ _ (evClass T x _ _)`.
- **`classAt_natural`**: `pushAt ℓ ℓ' g hg x (classAt ℓ ℓ' T x) = classAt ℓ ℓ' T' (g ∘ x)`, an
  equality after explicit transport (section 35's `evClass_natural` is the `HEq` form).
- `classAt_universal`, `classAt_self`.
- **`natural_family_unique`**: every natural family of comparison classes is `classAt`.

**Coherence (new).**
- `universalClass_compose`, `universalClass_inverse`, `evClass_compose`, `evClass_inverse`.
- **`classAt_compose`**: `compose T (classAt ℓ ℓ' T x) (classAt ℓ' ℓ'' T x) = classAt ℓ ℓ'' T x`.
- **`classAt_inverse`**: `inverse T (classAt ℓ ℓ' T x) = classAt ℓ' ℓ T x`.
- `pushAt_compose`, `pushAt_inverse`: the naturality transport along a strict map commutes with
  composition and inverses.

**Scope.**
- Compatibility with composition and inverses is proved for strict native maps only (the hypothesis
  `NativeStrict`; `ev` is strict by `nativeLift_strict`). Nothing is claimed for non-strict maps.
- `classAt ℓ ℓ' T x` is one element of the `π₂`-torsor `VerticalClasses.Hom T _ _`; it is not
  claimed to be the only class in `T`. Uniqueness is for natural families only.
- Not done: horizontal composition/whiskering of natural classes, and higher (`Path3`-level)
  coherence of the witnesses; only classes are treated.
- Tests: section `NaturalLoopComparisonTests` of `Tests.lean` (with `#uses` guards that
  `classAt_compose` reaches `mapPath2_transPath2` and `nativeLift_strict`, and `classAt_inverse`
  reaches `mapPath2_symmPath2`). Axioms: section 38 of `FixedShellsAudit.lean` (`#guard_msgs`).

### 39. The core of a simplicial set with empty or contractible mapping spaces (`QuasiCore.lean`)

Built on `95c0374` (after sections 35 and 36). Namespace `NaturalCoherence.QuasiCore`. This
defines the core (simplices whose edges are all invertible) of an arbitrary simplicial set, with
the matching conditional CHPO/sphere statement. It is **not** shown to be Kan (that is an explicit
hypothesis wherever used; section 41 reduces it to `CoreOuterHornsFill`) or maximal among Kan
subcomplexes (both proved later, in sections 46 and 48); section 31's factorization statement for nerves of posets is not generalized.

**What the pinned Mathlib has and lacks.** It has `Quasicategory`, inner fibrations, the homotopy
category, `Edge.InvStruct` and `PtSimplex`/`RelStruct`. It has no mapping spaces (left, right or
balanced), no core, and no Joyal theorem (the core of a quasicategory is Kan). The first two are
built here. The third is not proved, and it appears only as an explicit
`[KanComplex (core X)]` hypothesis.

**Definitions.**
- `shiftHom`/`Dec X`: the left cone `[n] ↦ [n + 1]` and the décalage `(Dec X)_n = X_{n+1}`.
- `LMap X x y`, the left mapping space `Hom^L_X(x, y)`: the subcomplex of `Dec X` of
  `(n + 1)`-simplices with vertex `0` at `x` and `0`-th face constant at `y`. `lmapMap` gives
  functoriality. `lmapZeroEquivEdge` shows its vertices are the edges `x → y`.
- `IsInvEdge` (an `InvStruct` exists) and `core X`: the simplices all of whose edges are
  invertible. `vertex_mem_core` puts every vertex in it.
- The hypothesis: `EmptyOrContractibleMaps X := ∀ x y, IsEmpty (LMap X x y)₀ ∨
  IsContractibleKan (LMap X x y)`. Contractibility is in the Kan form `IsContractibleKan` (Kan,
  and every sphere bounds), so the Kan condition on `Hom^L` is part of the hypothesis: that
  `Hom^L` is Kan for a quasicategory is not formalized (see the gaps below). The hypothesis is about whole mapping spaces,
  endomorphism spaces included. It is not antisymmetry of the homotopy preorder.

**Theorem A: the core's mapping spaces are the full subcomplexes on the invertible vertices.**
- `mem_core_of_vEdge`: an `(n + 1)`-simplex whose `0`-th face is constant lies in the core when
  its vertex edges `0 → k + 1` do. Every other edge is degenerate.
- `core_lmap_full`: a simplex of `Hom^L_X(x, y)` comes from `Hom^L_{core X}(x, y)` once its
  vertices (edges `x → y`) are invertible, i.e. `Hom^L_{core X}(x, y) ⟶ Hom^L_X(x, y)` is a full
  monomorphism onto the full subcomplex on the invertible vertices. Nothing is claimed about
  components. `allSpheresFill_of_full`: full monomorphisms inherit sphere filling.
- **`core_emptyOrContractibleMaps`**: the hypothesis passes from `X` to `core X`. No
  quasicategory assumption is needed.

**Theorem B: positive homotopy from the endomorphism space.** `ptLMap` sends a pointed
`(n + 1)`-simplex at `x` to a pointed `n`-simplex of `Hom^L_K(x, x)` at the degenerate edge.
- `relStruct₀_of_lmap`: a filler of its pointed sphere there is a `RelStruct₀` to the constant
  simplex in `K`.
- `homotopyClasses_subsingleton_of_lmap`, `homotopyClasses_subsingleton`: every
  `HomotopyClasses K (n + 1) x` is a singleton set of pointed classes. No Kan hypothesis.

**Main results.**
- **`core_homotopyClasses_subsingleton`**: under the hypothesis, the core has trivial positive
  homotopy classes (singleton sets) at every vertex, in every degree. No Kan hypothesis.
- With an explicit Kan hypothesis:
  - `core_spheres_extend`: assuming `[KanComplex (core X)]` (Joyal's theorem, taken as a
    hypothesis, not proved), every sphere of dimension `≥ 1` in the core bounds.
  - `π₀_eq_iff_lmap_nonempty` (any Kan `K`): the components are the classes under edges.
  - `isContractibleKan_of_connected` (any Kan `K`): a connected Kan complex satisfying the
    hypothesis is contractible in the Kan sense `IsContractibleKan` (every sphere bounds). This is
    not topological contractibility of `|K|` (see the gaps).
- **Comparison sets.** `LPath2`/`LPath3`/`Comparison` use the native `Path2`/`Path3` boundary
  conventions. `comparison_unique` and **`core_comparison_unique`**: between parallel
  (invertible) edges the comparison set is a singleton, so the comparison torsor is trivial.
- **Compatible boundaries.** `exists_filler_of_faces` (for `AllSpheresFill W`, compatibility as
  `boundary.IsCompatible`) and, added at integration, `exists_simplex_of_faces`: for any
  `IsContractibleKan W` (any universe), `n + 3` faces satisfying the simplicial identities bound an
  `(n + 2)`-simplex. This keeps the generic statement of draft PR #36 (which stays unmerged)
  without its `SSet.{0}` restriction; one extra audit entry.
- **Realization.** All of these assume `[KanComplex K]` (for `core_realization_nullRel`:
  `[KanComplex (core X)]`, i.e. Joyal's theorem as a hypothesis). They go through
  `AutomaticCoherence.MainTheorem.realizationUnit_isHomotopyEquivalence` (free nullity
  transported along the homotopy `g ≫ η ≃ 𝟙`).
  - `realization_spheres_extend`, `realization_homotopyClasses_subsingleton`: the same holds for
    `Sing |K|` at every point.
  - `realization_nullRel`, `core_realization_nullRel`: every continuous `Δⁿ⁺¹ → |K|` with boundary
    at `t₀` is null-homotopic relative to the boundary. This is vanishing of relative-simplex
    homotopy at every point, not topological contractibility of the components of `|K|`.
- **Conditional sphere incompatibility.**
  - `not_retract_sphere`: a simplicial set with contractible `Hom^L(x, x)` at the image of the
    south pole does not retract onto `Sing Sⁿ⁺¹`.
  - `not_retract_sphere_of_maps`, `core_not_retract_sphere`: the same under the hypothesis. This
    uses the unconditional `sigma_class_ne_one'` (section 36) and no Kan hypothesis.
  - Nothing is claimed about the existence or properties of a `K∞`. A candidate `K∞`, or its
    core, that satisfies the hypothesis cannot carry a sphere retract. This is conditional on the
    hypothesis `EmptyOrContractibleMaps`; it is not a CHPO contradiction for an antisymmetric
    homotopy preorder (antisymmetry does not imply the hypothesis; see
    `based_sphere_antisymmetric_not_hypothesis` below).

**Examples and precision.**
- `disc_emptyOrContractibleMaps`.
- `nerve_emptyOrContractibleMaps`: any preorder, not only posets.
- `mem_core_nerve_iff`: the core of `nerve P` is the chains with pairwise equivalent vertices.
  In the tests, the indiscrete preorder on two points gives a non-discrete core with trivial
  positive classes. This goes beyond section 31's discrete poset core.
- `sphere_not_emptyOrContractibleMaps`: `Sing Sⁿ⁺¹` fails the hypothesis.
- `based_sphere_antisymmetric_not_hypothesis`: `S(Sⁿ⁺¹, south)` has one vertex, so its homotopy
  preorder is the one-point poset. Yet its `πₙ₊₁` classes are nontrivial and the hypothesis fails.
  Antisymmetry is not enough.

**Gaps (not assumed anywhere except as named hypotheses).**
- Joyal's theorem `KanComplex (core X)` for quasicategories.
- That `Hom^L_X(x, y)` is Kan for a quasicategory.
- Comparison of `Hom^L` with `Hom^R` or with the fibres of `Fun(Δ[1], X) ⟶ X × X`.
- Topological contractibility of components of `|core X|`. That would need Whitehead's theorem
  for CW complexes, which the pinned Mathlib lacks. The realized statement is vanishing of
  relative-simplex homotopy at every point.
  (Section 45 now proves `ContractibleSpace |C|` for each simplicial component `C` of the core,
  under `CoreOuterHornsFill`, without a Whitehead theorem; section 48 identifies `|C|` with the
  path component of `|core X|` through the realized inclusion.)
- Bridge of `Comparison` to the native `VerticalClasses.Hom` (native `KanComplex` is a different
  simplicial-set type), so native `carrierPi2` triviality is not derived here.
- `Sing ℝ` and other contractible Kan complexes are not shown to satisfy the hypothesis. That
  needs `Hom^L` spheres as spheres of `K`, which needs joins.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `QuasiCoreTests`, with `#guard_msgs` axiom
checks) and `lake env lean NaturalCoherence/Audit.lean`. There are 76 new audit entries (1109 in
`Audit.lean` in total, after section 37's 40), and each
depends on at most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, axiom or
`native_decide`. The toolchain and Mathlib pin are unchanged.

### 40. The pointed set behind `π₂ (Sing S²)` is in bijection with `ℤ`, through the Hopf fibration; the orientation of the quotient triangle (`CircleWinding.lean`, `HopfBundle.lean`, `SingularRelHomotopyEq.lean`, `SphereTwoPi.lean`, `SphereTwoPiOrientation.lean`)

Built on PR #37 at `161d819` (section 37); integrated after sections 38 and 39. The spheres are the actual ones of sections 34-37
(`S² = Sph 1 ⊆ ℝ³`, `S³ = Sph 2 ⊆ ℝ⁴`, Mathlib's singular complex). No homotopy group of a sphere
is assumed, no axiom is added, no algebraic model stands in for a sphere. The only homotopical
inputs are section 37's unconditional `nonempty_relStruct₀_of_lt` / `nullHomotopyRel_of_finrank_lt`
for `S³`, and Mathlib's covering-space path lifting for `exp : ℝ → S¹`.

**Statement and its form.** `HomotopyClasses` carries no group law in the repository (section 36),
so the result is a **bijection of pointed sets** (base class ↦ `0`), not a group isomorphism:
- **`SphereTwoPi.pi2Equiv b : HomotopyClasses (Sing S²) 2 (pt (b 0)) ≃ ℤ`** for every orthonormal
  frame `b` of `ℝ³` (`pi2Equiv_apply`, `degClass_one`), and **`exists_pi2Equiv y`**: such an `e`
  with `e one = 0` exists at **every** vertex `y` (`exists_frame`).
- **`pi2EquivS : HomotopyClasses (Sing S²) 2 (pt (south 1)) ≃ ℤ`** with
  **`pi2EquivS_sigma : pi2EquivS [sigma 1] = 1`** and `pi2EquivS_one`; `pi2EquivS_symm_one`,
  `sigma_one_class_ne_one`.

**Circle winding** (`CircleWinding.lean`, only Mathlib). Real lifts of circle paths
(`exists_lift`, from `Circle.isCoveringMap_exp`), the angle `angle γ = θ 1 - θ 0` and its
additivity (`angle_pmul`, `angle_pinv`, `angle_trans`, `angle_eq_add_of_trans`), invariance under
homotopies of closed loops (`angle_eq_of_homotopy`, by `liftHomotopy`), the winding number
`wind` (`angle_eq_wind`, `wind_eq_of_angle_eq`), and `exists_closed_lift_of_angle_eq_zero`.

**The concrete Hopf bundle** (`HopfBundle.lean`). `hopfR (z, w) = (|z|² - |w|², 2 Re z̄w, 2 Im z̄w)`
on `ℝ⁴`, `hopfS b : S³ → S²` (`hopf b v = b.repr.symm (hopfR v)`), the fibre over `b 0` is the
circle `{v₂ = v₃ = 0}` (`mem_fiber_iff`, `fiber_norm`), fibres are circle orbits
(`eq_phase_of_hopfR_eq`), `SU(2)` multiplication `suMul`, `suMulStar` (`suMul_suMulStar`,
`suMulStar_self`, `suMul_fiber`). **Explicit local sections**: `sectionFun u₀ y =
normalize (proj (b.repr y) u₀)` with the Pauli projector `proj`, continuous and a section on
`{y ≠ -hopf u₀}` (`continuousOn_sectionFun`, `hopf_sectionFun`). **Relative lifting**
(`exists_lift`): for a compact `K`, a contraction `Φ : I × K → K` to `c` fixing `c`, any
`h : K → S²` and `v₀` over `h c` have a lift `L : K → S³` with `L c = v₀`; it is built by
iterated projections along the contraction with a uniform step (`exists_uniform_delta`,
`iterP_spec`, `exists_lift_coord`). It is applied to `Δ²` (straight-line contraction to the vertex
`0`) and to `I × Δ²` (contraction to `(0, 0)`), i.e. the simplex and cylinder pairs.

**Simplicial versus topological relative homotopy** (`SingularRelHomotopyEq.lean`).
**`homotopyClasses_mk_eq_mk_iff`**: `mk f = mk g ↔ Nonempty (cont f ≃ cont g rel ∂Δⁿ⁺¹)` for
pointed simplices of any `Sing T` (via the quotient map `interp : I × Δⁿ⁺¹ → Δⁿ⁺²`,
`isQuotientMap_interp`, `homotopyRelOfRelStruct₀'`, `relStruct₀OfHomotopyRel'`).

**The degree** (`SphereTwoPi.lean`). `deg f` = winding number of the boundary circle loop
`0 → 1 → 2 → 0` of a Hopf lift of `f : Δ² → S²` (`bdLoop`, `loopC`).
- Well defined: independent of the lift (`angle_loopC_eq_of_lift`: two lifts differ by a circle
  valued map on `Δ²`, whose boundary loop is null, `angle_bd_eq_zero`), and invariant under
  homotopy rel `∂Δ²` (`deg_eq_of_homotopyRel`: lift the homotopy on `I × Δ²`), so
  `degClass b` descends to classes (`deg_eq_of_mk_eq`).
- **Surjective** (`exists_deg_eq`, `degClass_surjective`): the fibre loop of winding `n` bounds a
  singular triangle of `S³` (the pointed `1`-class set of `Sing S³` is a singleton, section 37),
  whose Hopf image has degree `n`.
- **Injective** (`homotopyRel_of_deg_eq`, `degClass_injective`): equal degrees give equal boundary
  angles; the relative phase extends over `Δ²` (`exists_phase`: real lifts along the three edges
  glued at the vertices, then Tietze); after correcting the lift, `k = L_f⁻¹ L_g' : Δ² → SU(2) = S³`
  is `1` on `∂Δ²`, hence null-homotopic rel `∂Δ²` (`nullHomotopyRel_of_finrank_lt`), and
  `hopf (L_f · K)` is a homotopy rel `∂Δ²` from `g` to `f`.

**Orientation of the quotient triangle** (`SphereTwoPiOrientation.lean`). Explicit frame `bS`:
`bS 0 = -(1,1,1)/√3 = south`, `bS 1 = (2,-1,-1)/√6`, `bS 2 = (0,1,-1)/√2` (`base_bS`). Explicit lift
of the actual quotient map `q 1` (`liftC`, `hopfS_liftC`):
`L x = (sin(πg/2)⟪n̂,bS 1⟫, -sin(πg/2)⟪n̂,bS 2⟫, cos(πg/2), 0)`, `g` the gauge, `n̂` the radial
direction. On each edge the boundary circle path stays in an open half plane, and its angle is
`-2π/3` (`angle_eq_of_re_pos`, `angle_edge`), so `angle_loopC_liftC = -2π` and
**`deg_sigmaS : deg sigmaS = -1`** for `sigma 1` read at `pt (base bS)`. This raw degree is
specific to the frame `bS` (how `deg` changes with the frame is not formalised). Separately,
`pi2EquivS` is the negated degree, a normalised coordinate chosen so that `[sigma 1] ↦ +1`. The two
numbers `-1` (raw, frame `bS`) and `+1` (normalised coordinate) are different statements and
neither is a frame-independent orientation. Neither is identified with the unitor label `-b 1 g` of
section 20, which lives in `N(G) × K(A, 2)` (see section 37).

**Not done.** No group structure on `HomotopyClasses` (so the bijection is of pointed sets, not a
group isomorphism); no `π₃ (S³)` statement or `S³` degree; no actual-`S²` unitors or unitor
degrees (unitors at the degenerate loop: section 42).

Verification: `lake build NaturalCoherence`, the default `lake build`, and the four check files
(`Tests.lean` section `SphereTwoPiTests` with `#guard_msgs` axiom checks). 87 new audit entries
(after section 39); each depends on at most `propext`, `Classical.choice` and `Quot.sound`. No
`sorry`, no new axioms, no `native_decide`. The toolchain and the Mathlib pin are unchanged.

### 41. The core of a quasicategory: two-out-of-three, special `2`-horns, reduction of Kan-ness to `CoreOuterHornsFill` (`QuasiCoreKan.lean`)

Built on `fe96857` (PR #39, section 39); integrated after section 40. Namespace
`NaturalCoherence.QuasiCore`. Section 39 used `[KanComplex (core X)]` as an explicit hypothesis.
This section proves its inner and low-dimensional parts for every quasicategory and reduces the
rest to one named residual, `CoreOuterHornsFill X`. It does **not** prove Joyal's theorem, and
every Kan statement about a core below assumes `CoreOuterHornsFill` (except for nerves of
preorders, where it is proved). "Contractible Kan complex" means `IsContractibleKan` (Kan, every
sphere bounds); no topological contractibility is claimed.

**Unconditional, for every quasicategory `X`.**
- `isInvEdge_iff_isIso`: `IsInvEdge e` (an `Edge.InvStruct`) iff the class of `e` is an
  isomorphism in Mathlib's `HomotopyCategory₂ ((truncation 2).obj X)`.
- Two-out-of-three: `isInvEdge_comp` (both factors invertible ⇒ composite),
  `isInvEdge_right` (`f`, `h` ⇒ `g`), `isInvEdge_left` (`g`, `h` ⇒ `f`), for any
  `Edge.CompStruct f g h`.
- Special horns in dimension `2`: `exists_compStruct_of_left` (`Λ[2, 0]`, invertible `0 → 1`),
  `exists_compStruct_of_right` (`Λ[2, 2]`, invertible `1 → 2`), `exists_compStruct_inner`.
- `core_hornFilling_two`: the core fills `Λ[2, 0]`, `Λ[2, 1]`, `Λ[2, 2]`.
  `core_lift_of_lift`: in dimension `≥ 3` a filler in `X` of a horn of the core lies in the core.
  `hornFilling_one`: `Λ[1, i]` always extends.
- **`quasicategory_core`**: the core of a quasicategory is a quasicategory.
- **`kanComplex_core_iff`**: `KanComplex (core X) ↔ CoreOuterHornsFill X`. The residual asks that
  every `Λ[n, 0]` and `Λ[n, n]`, `n ≥ 3`, with values in the core extend in `X`: Joyal's special
  outer horns of dimension `≥ 3` (every edge of the core is invertible). This is a reduction, not
  a proof of either side.
- Components: `compSub x`/`Comp x` (simplices with all vertices in the `π₀`-class of `x`).
  `kanComplex_comp` (components of a Kan complex are Kan), `comp_emptyOrContractibleMaps` (the
  hypothesis passes to components), **`isContractibleKan_comp`** (under the hypothesis, each
  component of a **Kan** complex satisfies `IsContractibleKan`).
- `realization_isContractibleKan`: if `IsContractibleKan C` then `IsContractibleKan (Sing |C|)`.
- Non-vacuous instance: `nerve_horn_extends` (horns of dimension `≥ 3` extend in the nerve of a
  preorder), `nerve_coreOuterHornsFill`, `kanComplex_core_nerve`, `nerve_core_comp_contractible`
  (any preorder, antisymmetric or not).

**Under `EmptyOrContractibleMaps X` (the exact hypothesis of section 39).**
- `homotopicL_of_maps`, `hoHom_eq_of_maps`: parallel edges are homotopic, so the homotopy category
  is thin. `compStruct_of_maps`: every triangle bounds. `isInvEdge_iff_exists_reverse`: an edge is
  invertible iff there is an edge back.
- With the residual `CoreOuterHornsFill X`: `core_comp_isContractibleKan`,
  `core_comp_realization_isContractibleKan` (`IsContractibleKan (Sing |C|)` for every component
  `C` of the core), `core_comp_realization_nullRel`, `core_realization_nullRel'` (section 39's
  `core_realization_nullRel` with `KanComplex (core X)` replaced by the residual).

**Conditional tower obstruction.** `tower_no_sphere_retract`, `tower_core_no_sphere_retract`,
`tower_conditional`: for `F : ℕ ⥤ SSet` with a cocone whose point satisfies the hypothesis (and,
for the component clause, is a quasicategory with the residual), no stage carries a sphere
retract, every core component `C` satisfies `IsContractibleKan`, as does `Sing |C|`, and the
homotopy category is thin. No antisymmetry is assumed or concluded. Nothing is claimed about the
existence of a `K∞` with these properties.

**Not proved (exact gaps).**
- The residual `CoreOuterHornsFill X` for a general quasicategory, i.e. Joyal's special outer
  horns of dimension `≥ 3`; so `KanComplex (core X)` stays unproved in general, also under
  `EmptyOrContractibleMaps`. Planned route under the hypothesis, dimension `3` first: fill the
  inner `Λ[3, 1]`, compare the new face with the given one by an inner `Λ[3, 1]` whose missing
  face is a loop in `Hom^L(x₀, x₃)`, kill the loop by contractibility (a `2`-simplex of
  `Hom^L`), then two inner `Λ[4, 3]` fillings. Dimension `≥ 4` needs the same comparison with
  partially degenerate bases (the left-fibration lemma), which is not started.
- Topological contractibility of `|C|` (no Whitehead theorem at this pin): the realized statement
  is `IsContractibleKan (Sing |C|)`. (Closed in section 45 by realizing a simplicial contraction;
  no Whitehead theorem is used.)

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `QuasiCoreKanTests`, with `#guard_msgs` axiom
checks) and `lake env lean NaturalCoherence/Audit.lean`: 57 new audit entries (after section 40),
each depending on at most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`,
axiom or `native_decide`. Toolchain and Mathlib pin unchanged.

### 42. The actual chosen unitors of `Sing S²` at the degenerate loop; a Hopf boundary equation for `3`-simplices (`SphereUnitors.lean`)

Built on `a22d8ee` (public `main`, after section 41). Namespace `NaturalCoherence.SphereUnitors`.
Everything is about the actual singular complex `Sing S² = TopCat.toSSet.obj (SphT 1)` and the
classes of section 40 (`pi2EquivS`, normalised so that `[sigma 1] ↦ 1`, and the raw Hopf degree
`deg`). No algebraic model stands in for `S²`; the Kan core and the package files are untouched.

**Boundary equation** (`deg_alternating`). For every frame `b` and every singular `3`-simplex
`T : Δ[3] ⟶ Sing S²` whose four faces are pointed `2`-simplices `f 0, …, f 3` at `b 0`:
`deg (f 0) - deg (f 1) + deg (f 2) - deg (f 3) = 0`. Proof: lift `T` through the Hopf map on all
of `Δ³` (`HopfBundle.exists_lift`, straight-line contraction `ctr3C` to the vertex `0`); the
restriction to face `i` lifts `f i`, so `deg (f i) · 2π` is the sum of the three edge angles of
that face (`angle_loopC`); each of the six edges of `Δ³` occurs in two faces, in the same direction
(`angle_edge_eq`) or reversed (`angle_edge_eq_neg`, from `angle_reverse`), and the alternating sum
cancels. No group law is used. Corollaries at the south pole: `deg_alternating_at` (every frame
`b` with `base b = south`) and `class_alternating` (in the normalised coordinate `pi2EquivS`).

**The chosen Kan structure** (`chosenS2`). `overrideKan (ChosenKan.ofKanComplex (Sing S²)) hornEE
sigMap`: the classical fillers, except that the degenerate `(2, 1)`-horn `(e, e)` at the south
pole (`e` the degenerate edge, `hornEE = Λ[2, 1].ι ≫ (sigma 1).map`) is filled by the quotient
triangle `σ = sigma 1` (`chosenS2_fill_hornEE`); every other horn keeps its classical filler
(`chosenS2_fill_of_ne`). `NS := chosenS2.toNKan` runs the native recipes.
- **Horn selection, checked rather than assumed** (`compHorn_desc`): the native composition horn
  `compHorn e e`, glued into a Mathlib horn by `hornFamily_isCompatible … |>.desc`, is exactly
  `hornEE`. Hence `compSimplex_e : NS.compSimplex e e = σ` and **`compPath_e : e ⋆ e = e`**.

**The two actual chosen unitors** `lam := NS.leftUnitorPath2 e`, `rho := NS.rightUnitorPath2 e`
(both `Path2 (e ⋆ e) e`), read as pointed simplices (`cellPt`) with
`label α := pi2EquivS [cellPt α]`.
- The unitor tetrahedra have faces `(s₁e, λ, s₀e, σ)` (left) and `(s₁e, ρ, s₁e, σ)` (right), the
  last face being the chosen triangle `σ`. By the boundary equation:
  **`label_lam : label lam = -1`**, **`label_rho : label rho = -1`**, and **`unitors_class`**: the
  two classes are equal, equal to `pi2EquivS.symm (-1)`, and not the base point.
- **Frame-free form** (`deg_unitors_eq_neg`): for **every** frame `b` with `b 0 = south`,
  `deg λ = -deg σ` and `deg ρ = -deg σ` (raw Hopf degrees; for `bS`, where `deg σ = -1`, both are
  `+1`, see the tests). This does not depend on the normalisation of `pi2EquivS`.
- The argument only uses the faces of the `3`-horns, not which filler was chosen for them, so the
  labels do not depend on the classical choices in dimension `3`.
- **No exact `Path3` to the identity.** `idCell` is the degenerate `2`-cell `s₁ e` as a
  `Path2 (e ⋆ e) e` (`label_idCell = 0`). `label_eq_of_path3`: a native `Path3 α β` forces
  `label α = label β`. Hence **`not_path3_lam`**, **`not_path3_rho`**: there is no
  `Path3 λ idCell`, `Path3 idCell λ`, `Path3 ρ idCell` or `Path3 idCell ρ`.

**Independent checks.**
- `label_lam_eq_label_rho`: the equality of the two labels also follows from the core recipe
  `reflUnitorsPath3` (a native `Path3 λ_e ⇛ ρ_e`) and the boundary equation, without computing
  either label.
- `no_simplex_sigma_const`: no `3`-simplex has faces `(σ, c, c, c)`; this re-derives the `S²`
  obstruction of sections 34/36 from the Hopf winding sum alone.
- Tests: raw degree `+1` of `λ` for `bS`, horn selection, `e ⋆ e = e`, the classical filler of a
  `Λ[2, 0]`-horn is unchanged.

**Conventions.** Faces follow the repository's native convention (`Path2`: `d₀` the degenerate
edge at the target, `d₁` the target path, `d₂` the source path; `Path3`: `d₁` target, `d₂` source).
"Label `-1`" means the coordinate `-1` of the pointed-set bijection `pi2EquivS` normalised by
`[σ] ↦ 1`; `HomotopyClasses` still carries no group law, so it is not stated as an inverse.

**Not done (exact gaps).**
- Unitors at a non-degenerate loop `p`: their tetrahedra contain the classical (choice) triangle
  `compTriangle (reflPath a) p`, whose class is not computed; only the degenerate loop is treated.
- Associator, triangle and pentagon cells of `chosenS2` at `e`: not computed (the boundary
  equation applies, but the classical fillers of the other `2`-horns that enter `assocTriangle`
  and the whiskerings are not identified).
- Correspondence with the manuscript's face orientation: the manuscript is private and not
  consulted; the repository convention above is the one formalised.
- A group law on `HomotopyClasses`, and `π₃ (S³)`: unchanged (sections 36, 40).

Verification: `lake build NaturalCoherence`, the default `lake build`, and the four check files
(`Tests.lean` section `SphereUnitorsTests` with `#guard_msgs` axiom checks). 52 new audit entries
(after section 41); each depends on at most `propext`, `Classical.choice` and `Quot.sound`. No
`sorry`, no new axioms, no `native_decide`. Toolchain and Mathlib pin unchanged.

### 43. The sphere examples in the based-vertex subcomplexes `K(S²)`, `K(S³)` (`BasedSphereExamples.lean`)

Built on `90bcb31` (public `main` after merging PR #43, whose section-42 commit is `95117b2`). Namespace `NaturalCoherence.BasedSphereExamples`.
`K T t₀ := (Based.basedSubcomplex (pt t₀) : SSet)` is the based-vertex subcomplex of the actual
singular complex `Sing T` at the vertex `pt t₀` (definitionally `basedSingular T t₀`,
`K_eq_basedSingular`): the simplices all of whose vertices are `t₀`. It is Kan
(`basedSubcomplex_kanComplex`) and has one vertex. `K(S²) = K (SphT 1) south` (`KS`, vertex
`aK = basePt a`) and `K(S³) = K (SphT 2) south` (`KS3`). The existing `Based` API is reused
and nothing in it is re-proved: `pullPt` (built from `AllAt`/`liftOf`) lifts the sphere simplices,
`homotopyClassesEquiv` (forward `pushB`, inverse `pullPt`/`pullRel`) compares classes with
`Sing T`, `pushPt_pullPt` and `ptSimplexOfδ` build and compare pointed simplices. `SphereUnitors.lean` and the primary
higher outer horn proof are untouched.

**Restricted transport** (`SigmaChoice`). A `SigmaChoice` is a chosen Kan complex `C`, a map
`φ : C.X ⟶ Sing S²`, a vertex `c` with `φ c = south`, and a triangle `τ` of `C` with all faces
`const c`, `τ ≫ φ = σ` and `C.fill (Λ[2, 1].ι ≫ τ) = τ`. Nothing else is assumed about `C`'s
fillers. Section 42's argument is stated once for all of them, reading labels in `Sing S²` through
`φ` (`label s := pi2EquivS [ptOf (φ s)]`) and applying section 42's boundary equation
`class_alternating` to the `φ`-image of each `3`-simplex of `C` (`alt4`; `φ` commutes with faces
and degeneracies, `app_δ`, `app_σ`). Results for every `SigmaChoice`: horn selection
(`compHorn_desc`), `compSimplex_e = τ`, `compPath_e : e ⋆ e = e`, `labelP_lam = -1`,
`labelP_rho = -1`, `labelP_idCell = 0`, `labelP_eq_of_path3`, `not_path3_lam`, `not_path3_rho`,
and the cross-check `labelP_lam_eq_labelP_rho` (from `reflUnitorsPath3`).
- `ofS2` (`C = chosenS2`, `φ = 𝟙`) recovers section 42: `ofS2_labelP : ofS2.labelP α = label α`
  holds by `rfl`.

**The chosen example in `K(S²)`.** `sigK := (pullPt (sigma 1)).map` is the quotient triangle lifted
into `K(S²)` (`sigK ≫ ι = σ` by `rfl`, faces `const aK`, `δ_sigK`). `chosenK :=
overrideKan (ChosenKan.ofKanComplex K(S²)) hornEEK sigK`: the classical fillers of the Kan complex
`K(S²)` itself, except that the single degenerate horn `hornEEK = (e, e)` is filled by `sigK`
(`chosenK_fill_hornEE`). Every other horn keeps its classical filler: `chosenK_fill_of_ne` (all
horn types other than `Λ[2, 1]`) and `chosenK_fill_of_ne_hornEE` (other `Λ[2, 1]`-horns). As a
`SigmaChoice` (`ofK`, `φ` the inclusion `ι : K(S²) ⟶ Sing S²`): `compSimplex_eK`, **`compPath_eK :
e ⋆ e = e` in `K(S²)`**, and the horn selection is checked, not assumed.
- **Classes in `K(S²)` itself.** `cellPtK α : K(S²).PtSimplex 2 aK` is the chosen `2`-cell as a
  pointed simplex of `K(S²)`. `degK := homotopyClassesEquiv a 1 ≫ pi2EquivS :
  HomotopyClasses K(S²) 2 aK ≃ ℤ`. `degK_cellPtK : degK [cellPtK α] = ofK.labelP α` (through
  `pushB_ptOfK`, i.e. `Based.pushB` of the `K`-simplex is the `Sing S²` simplex of `ι α`).
- **`degK_unitors`**: `degK [λ] = -1`, `degK [ρ] = -1`, `degK [id] = 0`.
  **`unitorsK_class`**: in `HomotopyClasses K(S²) 2`, `[λ] = [ρ] = degK⁻¹ (-1)`, `[λ] ≠ one`, and
  `[λ] ≠ [sigK]`.
- **`not_path3K`**: no `NK.Path3` from `λ` or `ρ` to the identity `2`-cell `s₁ e`, nor back.
- **Comparison with section 42** (`labelP_lamK_eq`): the chosen unitors of `K(S²)` and of `Sing S²`
  have the same label `-1`. The `2`-cells themselves are not compared and are not claimed equal:
  the classical `3`-dimensional fillers of `K(S²)` (`ChosenKan.ofKanComplex K(S²)`) and of
  `Sing S²` are independent choices. The label computation uses only the faces of the unitor
  tetrahedra, so it does not depend on those choices.

**Constant and quotient tetrahedra in `K(S³)`.** `tetQ := pullPt (sigma 2)`, `tetC := pullPt const`
(`tetC_eq : tetC = const`), both pointed `3`-simplices of `K(S³)` at its vertex.
- `tet_same_boundary`: same boundary. `tet_ne`: distinct.
- **`tet_class_ne`**: `[tetQ] ≠ [tetC]` in `HomotopyClasses K(S³) 3` (by
  `homotopyClassesEquiv_mk_pullPt` and `homotopyClassesEquiv_one` this is section 36's
  `S3.class_ne_one`).
- `tet_not_relStruct₀`: no `4`-simplex of `K(S³)` relates them, in either direction.
  `tet_no_filler`: the pointed boundary `(tetQ, c, c, c, c)` of `Δ[4]` has no filler in `K(S³)`
  (through `sphere_extends_iff`).
- `tri_K`: the `S²` analogue, `sigK` and the constant triangle of `K(S²)` have the same boundary
  and `degK` values `1` and `0`.

**Numerical degrees: done and not done.**
- `S²`: **numerical.** `degK` is the normalised Hopf degree of section 40 transported to `K(S²)`
  (a bijection with `ℤ`), and `degK_const_sigma` gives `degK [const] = 0`,
  `degK [sigK] = 1`. These are integer values of a topologically defined invariant (the winding
  of a Hopf lift), not a boolean.
- `S³`: **only the boolean obstruction** `[tetQ] ≠ [tetC]`. It is not reported as "degree `1`
  versus `0`". A numerical degree needs new infrastructure that neither the repository nor the
  pinned Mathlib has: either `π₃ (S³) ≅ ℤ`, or an identification `H₃ (Sing S³; ℤ) ≅ ℤ` (Mathlib
  has simplicial homology `SSet.homology` with homotopy invariance, `H₀` and relative homology,
  but no excision or Mayer–Vietoris and no homology of spheres) together with the fact that the
  quotient tetrahedron `sigma 2` represents a generator (a Hurewicz-type statement, or the
  relative class of `Δ³ → Δ³/∂Δ³`). The Hopf route of sections 40/42 does not go up a dimension:
  it uses the circle bundle `S³ → S²` and the winding number of a circle-valued edge loop.
  No such map was introduced.

**Not done.** The group law on `HomotopyClasses` (unchanged), unitors at non-degenerate loops,
associator/pentagon cells (section 42's list), and any comparison of the individual `3`-simplices
chosen in `K(S²)` and `Sing S²`.

Verification: `lake build NaturalCoherence`, the default `lake build`, and the four check files
(`Tests.lean` section `BasedSphereExamplesTests` with `#guard_msgs` axiom checks). 57 new audit
entries; each depends on at most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new
axioms, no `native_decide`. Toolchain and Mathlib pin unchanged.

### 44. Joyal's special outer horns in dimension `3`; residual from dimension `4` (`QuasiCoreKan.lean`)

Built on `a22d8ee` (after section 41); integrated after sections 42 and 43. Namespace `NaturalCoherence.QuasiCore`. This proves the
dimension-`3` part of the residual `CoreOuterHornsFill` of section 41 unconditionally, for every
quasicategory. It does **not** prove Joyal's theorem: dimension `≥ 4` remains open.

**Unconditional, for every quasicategory `X`.**
- `exists_fill_inner` (inner horn filling stated on faces), `innerFill31`, `innerFill32`,
  `innerFill41`, `innerFill42`, `innerFill43` (the concrete inner `3`- and `4`-horns used below),
  `horn_faces_compat`, `horn_eq_of_faces` (faces of a horn in any dimension and gluing back).
- `joyal3_special`: with `β : f ≫ g = id`, `α : g ≫ f = id` the two `2`-cells of an
  `Edge.InvStruct` of `f : x₀ → x₁`, every `2`-simplex `γ` on `(x₀, x₁, x)` with first edge `f` is
  the `2`-nd face of a `3`-simplex on `(x₀, x₁, x₀, x)` with `1`-st face `s₀(x₀ → x)` and `3`-rd face
  `β`. Inner fillers only: `Λ[3, 2]` on `(x₀, x₁, x₀, x₁)`, `Λ[3, 1]` on `(x₀, x₁, x₁, x)`, `Λ[3, 2]`
  on `(x₁, x₀, x₁, x)`, and `Λ[4, 3]` on `(x₀, x₁, x₀, x₁, x)`, whose `3`-rd face is the output.
- **`joyal3_left`** / **`joyal_hornFilling_three_zero`**: a horn `Λ[3, 0] ⟶ X` whose edge `0 → 1`
  is invertible extends to `Δ[3]` (simplex form with exact faces, and horn form). Proof: the
  special simplices for the faces `(0, 1, 2)` and `(0, 1, 3)`, an inner `Λ[3, 1]` on
  `(x₁, x₀, x₂, x₃)` and an inner `Λ[4, 2]` on `(x₀, x₁, x₀, x₂, x₃)` whose `2`-nd face is the
  filler.
- **`joyal3_right`** / **`joyal_hornFilling_three_three`**: the mirror statement for `Λ[3, 3]` with
  invertible `2 → 3` (`joyal3_special'`; written out, no transport through `SSet.op`).
- `isInvEdge_horn_face`, **`core_outerHornFilling_three`**: outer horns `Λ[3, 0]`, `Λ[3, 3]` with
  values in the core extend in `X`.
- `CoreOuterHornsFillFour X` (outer horns of the core of dimension `≥ 4` extend in `X`),
  **`coreOuterHornsFill_iff_four`** (`CoreOuterHornsFill X ↔ CoreOuterHornsFillFour X`) and
  **`kanComplex_core_iff_four`**: `KanComplex (core X) ↔ CoreOuterHornsFillFour X`.

All results of section 41 stated with `CoreOuterHornsFill` apply with `CoreOuterHornsFillFour`
through `coreOuterHornsFill_iff_four`.

**Not proved (exact gaps).**
- `CoreOuterHornsFillFour X` for a general quasicategory: Joyal's special outer horns `Λ[n, 0]`,
  `Λ[n, n]` for `n ≥ 4`; so `KanComplex (core X)` is still unproved in general, also under
  `EmptyOrContractibleMaps X`. The dimension-`3` construction is the `n = 3` instance of
  Joyal's join argument (`Λ[n, 0] = Δ[1] ⋆ ∂Δ[n - 2] ∪ {0} ⋆ Δ[n - 2]`): in dimension `n` it needs
  one special simplex on `(x₀, x₁, x₀, …)` for every face of `∂Δ[n - 2]`, built by induction over
  those faces, i.e. joins/slices (`X_{f/} ⟶ X_{x₀/}`) or an equivalent face-indexed bookkeeping
  for simplices of arbitrary dimension. Neither joins nor slices are in the pinned Mathlib, and
  that apparatus is not built here.
- The route under `EmptyOrContractibleMaps` sketched in section 41 (comparison through
  `Hom^L(x₀, x₃)`) was not needed for dimension `3` and is not done in dimension `≥ 4`: it
  requires the left-fibration lemma (a left fibration with contractible fibres lifts against
  `∂Δ[m] ⟶ Δ[m]`), which needs left-anodyne pushout-products that the pinned Mathlib does not
  provide (only inner and full anodyne versions).

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `QuasiCoreKanTests`, with `#guard_msgs` axiom
checks for `joyal_hornFilling_three_zero`, `joyal_hornFilling_three_three` and
`kanComplex_core_iff_four`), `lake env lean NaturalCoherence/Audit.lean` (24 new entries, each
depending on at most `propext`, `Classical.choice` and `Quot.sound`),
`lake env lean NaturalCoherence/FixedShellsTests.lean` and
`lake env lean NaturalCoherence/FixedShellsAudit.lean`. No `sorry`, `admit`, axiom or
`native_decide`. Toolchain, Mathlib pin and package files unchanged.
### 45. Contractible Kan complexes have contractible realizations; realized core components (`RealizedContraction.lean`)

Built on `d950a66` (public `main`, after section 44). Namespace
`NaturalCoherence.RealizedContraction`. This closes the topological contractibility step for a
contractible Kan complex directly, by realizing a simplicial contraction. It uses no Whitehead
theorem, no statement about `Sing |C|`, and no horn filling beyond what is named below. The
higher outer horns (`CoreOuterHornsFillFour`, section 44) are untouched.

**Simplicial contraction from the lifting property.**
- `isTerminal_ihom_pt`: `Fun(B, Δ[0])` is terminal. `isContractibleKan_ihom`: if `W ⟶ *` lifts
  against all monomorphisms, so does `Fun(B, W) ⟶ *` (from `ihom_map_toPt_rlp`).
- **`simpliciallyContractible_of_isContractibleKan`**: `IsContractibleKan C →
  SimpliciallyContractible C`, i.e. a vertex `x` and an `SSet.Homotopy (𝟙 C) (const x)`
  (`C ⊗ Δ[1] ⟶ C`). Proof: `Fun(C, C)` is a contractible Kan complex, so it has one component;
  `vtx (𝟙 C)` and `vtx (const x)` are joined by an edge (`nonempty_edge_of_π₀_eq`), and an edge of
  the mapping complex is a homotopy (`homotopyOfEdge`).

**The geometric cylinder comparison** `realizeCylinder X : C(I × |X|, |X ⊗ Δ[1]|)` (in the
`ℝ≥0` model `SSet.nnToTop`).
- For an `n`-simplex `x`, `prismToTensor x : N(Fin (n+1) × Fin 2) ⟶ X ⊗ Δ[1]` is
  `(N(fst) ≫ (Δ[n] ⟶ X), N(snd))`. `prismToTensor_map` gives its naturality for every
  `f : ⦋n⦌ ⟶ ⦋m⦌`, as an equality of simplicial maps.
- The charts `cylinderCharts X` push the repository's geometric prisms
  `standardPrism n : C(I × Δⁿ, |N(Fin (n+1) × Fin 2)|)` along `prismToTensor x`. They agree by
  `standardPrism_natural`, and descend by `RealizationChartMap.descend` (the weak topology of
  the realization). No product-preservation property of realization is used.
- `realizeCylinder_chart`; ends: **`realizeCylinder_zero`** `(0, z) ↦ |ι₀| z` and
  **`realizeCylinder_one`** `(1, z) ↦ |ι₁| z`. These come from `standardPrism_end` and
  `prismToTensor_endLabel_zero`/`_one`: the end simplices of the prism are `ι₀ x` and `ι₁ x`.

**Realization of homotopies and contractions.**
- **`realizeHomotopy`**: an `SSet.Homotopy f g` gives a `ContinuousMap.Homotopy |f| |g|`
  (`|H| ∘ realizeCylinder`).
- `nnToTopPtHomeo`, `subsingleton_nnToTop_pt`, `nonempty_nnToTop_pt`: `|Δ[0]|` is a point.
- `contractibleSpace_nnToTop_of_simpliciallyContractible`, and for Mathlib's realization
  **`contractibleSpace_toTop_of_simpliciallyContractible`**, transported along `nnToTopIso`.
- **`contractibleSpace_toTop_of_isContractibleKan`**: `IsContractibleKan C →
  ContractibleSpace (SSet.toTop.obj C)`. No hypothesis beyond the lifting property.

**Application to the core** (quasicategory `X`, `EmptyOrContractibleMaps X`).
- **`core_comp_realization_contractibleSpace`**: under the explicit residual
  `CoreOuterHornsFill X` (equivalently `KanComplex (core X)`, `kanComplex_core_iff`),
  `ContractibleSpace |Comp x|` for every vertex `x` of the core. It goes through the existing
  `core_comp_isContractibleKan`.
- `core_comp_realization_contractibleSpace_four`: the same under the current residual
  `CoreOuterHornsFillFour X` (dimension `≥ 4`; dimension `3` is section 44's
  `coreOuterHornsFill_iff_four`).
- `core_comp_realization_contractibleSpace_of_kanComplex`: the same, with
  `[KanComplex (core X)]` in place of the residual.
- `nerve_core_comp_realization_contractibleSpace`: unconditional for nerves of preorders (the
  residual is `nerve_coreOuterHornsFill`).

**Exact remaining assumptions and gaps.**
- `CoreOuterHornsFillFour X` (Joyal's special outer horns of dimension `≥ 4`; dimension `3` is
  proved in section 44) stays an explicit hypothesis of the core application. It is proved only
  for nerves of preorders.
- The statement concerns `|Comp x|`, the realization of the *simplicial* component. It does not
  identify `|Comp x|` with a path component of `|core X|`. That topological component
  correspondence is not proved and is not used. `Sing |C|` is not claimed to be contractible in
  any sense beyond section 41's `IsContractibleKan (Sing |C|)`.
- No CW Whitehead theorem is proved or used.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `RealizedContractionTests`, with
`#guard_msgs` axiom checks) and `lake env lean NaturalCoherence/Audit.lean`: 24 new audit entries
(after section 44). Each depends on at most `propext`, `Classical.choice` and `Quot.sound`. No
`sorry`, no new axioms, no `native_decide`. Toolchain and Mathlib pin unchanged.

### 46. Joyal's theorem: special outer horns in all dimensions; the core of a quasicategory is a Kan complex (`JoyalSpecial.lean`, `JoyalCore.lean`)

Built on `1d76e01` (public `main`, after section 45). Namespaces `NaturalCoherence.JoyalSpecial`
and `NaturalCoherence.JoyalCore`. This proves the residual `CoreOuterHornsFillFour` of section 44
for every quasicategory, hence Joyal's theorem `KanComplex (core X)`, with no hypothesis beyond
`[X.Quasicategory]`.

**Special outer horn `Λ[n, 0]`, `n = k + 2 ≥ 2`** (`JoyalSpecial.lean`). The dimension-`3` proof of
section 44 is generalized as one inner anodyne extension in `Δ[k + 4]`, with Mathlib's Moss
pairings (`Subcomplex.PairingCore`, `IsInner`, `IsRegular`,
`Subcomplex.Pairing.innerAnodyneExtensions`) doing the face-indexed induction.
- Vertices of `Δ[k + 4]`: head `0, 1, 2, 3` (read as `x₀, x₁, x₀, x₁`) and tail `4, …, k + 4`
  (the horn vertices `2, …, k + 2`). `B`: the simplices `T` with `¬(3 ∈ T ∧ tail ⊆ T)`. `A = R ⊔ Hd`
  where `R` (no `{1, 2} ⊆ T`, and `1, 3 ∉ T` or `tail ⊄ T`) maps to `Λ[k + 2, 0]` through the
  collapse `0, 2 ↦ 0`, `1, 3 ↦ 1`, `v ↦ v - 2` (`rmap`), and `Hd` is the head face, mapped by the
  `3`-simplex `W` of section 44's `joyal3_right` with faces `δ₀ = α` (the `invHomId` cell of the
  inverse), `δ₁ = s₀ f`, `δ₂ = s₁ f` (`hdmap`). `sq`, `agree`: `R`, `Hd` glue (`BicartSq`).
- `pc : (A k).PairingCore`: the simplices of `B` not in `A` are paired `T ↔ T ∪ {3}` for
  `T = {1, 2} ∪ S`, `{0, 1, 2} ∪ S` (`S ⊊ tail`) and `T ↔ T ∪ {2}` for `T = {1} ∪ tail`,
  `{0, 1} ∪ tail`. All pairs are inner (`IsInner`); the rank `2 |T ∩ tail| + [0 ∈ T]` makes the
  pairing regular (`IsRegular`). **`innerAnodyne_A`**: `A ⟶ B` is inner anodyne.
- **`joyal_hornFilling_zero`**: for a quasicategory `X`, a horn `σ₀ : Λ[k + 2, 0] ⟶ X` whose edge
  `0 → 1` (`e01`, an actual simplex of the horn) is invertible (`IsInvEdge`) extends to
  `Δ[k + 2]`. Proof: lift `A ⟶ X` along `A ⟶ B` (inner fibration `X ⟶ *`); the filler is the face
  `{0, 1} ∪ tail` of the lift (`jx`, `face_mem_R`, `rn_en`), checked face by face with
  `horn_eq_of_faces`. The invertibility of `0 → 1` enters only through `W`.

**Mirror `Λ[n, n]` through `X.op`** (`JoyalCore.lean`).
- `exists_opHorn`, `exists_unopHorn`: a horn `Λ[n + 2, i] ⟶ X` gives a horn
  `Λ[n + 2, i.rev] ⟶ X.op` with reversed faces, and conversely (glued with
  `horn.IsCompatible.exists_desc`; `rev_pred`, `rev_castPred`).
- **`quasicategory_op`** (instance): `X.op` is a quasicategory. **`isInvEdge_op`**: an invertible
  edge of `X` is invertible in `X.op` (the two `CompStruct` cells swap).
- `app_e01`: `e01` is the edge `g01 = (0 → 1)` of the last face. **`joyal_hornFilling_zero'`**:
  `Λ[k + 2, 0]` with the invertibility read off that face.
- **`joyal_hornFilling_last`**: a horn `Λ[k + 2, k + 2] ⟶ X` whose edge `k + 1 → k + 2` (the edge
  `glast = (k → k + 1)` of the `0`-th face) is invertible extends to `Δ[k + 2]`. `rev_g01`:
  `SimplexCategory.rev` sends `g01` to `glast`.

**Consequences, for every quasicategory `X`.**
- **`coreOuterHornsFillFour`**: `CoreOuterHornsFillFour X`; `coreOuterHornsFill`:
  `CoreOuterHornsFill X`. The edges used are invertible because the horn takes values in the core
  (`isInvEdge_horn_face`).
- **`kanComplex_core`** (instance): `KanComplex (core X)` (via `kanComplex_core_iff_four`).
- `core_comp_isContractibleKan'`, **`core_comp_realization_contractibleSpace'`**: the core
  applications of sections 41 and 45 without the residual (under `EmptyOrContractibleMaps X`,
  `|Comp x|` is a contractible space for every vertex `x` of the core). Every other result of
  sections 41, 44, 45 stated with `CoreOuterHornsFill`, `CoreOuterHornsFillFour` or
  `[KanComplex (core X)]` now applies to every quasicategory by `coreOuterHornsFill X` or the
  instance.

**Not proved / scope.** Section 45's caveat (identification of `|Comp x|` with a path component of
`|core X|`) and maximality of the core among Kan subcomplexes are both closed in section 48.
Joins, slices and left fibrations are not used.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `JoyalCoreTests`, with `#guard_msgs` axiom
checks for `joyal_hornFilling_zero`, `joyal_hornFilling_last`, `kanComplex_core` and
`core_comp_realization_contractibleSpace'`) and `lake env lean NaturalCoherence/Audit.lean`: 31
new audit entries (after section 45), each depending on at most `propext`, `Classical.choice` and
`Quot.sound`. No `sorry`, no new axioms, no `native_decide`. Toolchain and Mathlib pin unchanged.

### 47. Sphere-model homology: Hurewicz classes, the generator of `H_m(Δ[m]/∂Δ[m])`, and the `S³` tetrahedra (`SphereModelHomology.lean`, `SphereModelDegree.lean`)

Developed on `d950a66` (sections 1-44), integrated on `db0b5b4` (after sections 45-46). Namespace `NaturalCoherence.SphereModel`. Everything is
stated with Mathlib's simplicial homology `SSet.homology` (alternating face map complex of the free
`R`-object on the simplices) and its normalized complex `SSet.normalizedChainComplex`
(`Homology/Nondegenerate.lean`), for any coefficient object `R` of a preadditive category with
coproducts and homology; `Zc = ModuleCat.of ℤ ℤ` gives integer coefficients. This tranche is
separate from the Joyal (sections 41/44/46) and topological-core work and does not modify them.

**Hurewicz class of a pointed simplex** (`SphereModelHomology.lean`, any simplicial set, no Kan
condition). For `f : X.PtSimplex (n + 1) x`:
- `ptChain f = ι f - ι (const x)` is a cycle in every dimension (`ptChain_d`).
  `hurewicz R f : R ⟶ X.homology R (n + 1)` is its class.
- `relStructChain_d`: for `ρ : RelStruct₀ f g`, `d (ι ρ - ι const) = ptChain f - ptChain g`. Hence
  `hurewicz_eq_of_relStruct₀` and `hurewicz_eq_of_eqvGen`: the class is a homotopy invariant
  of pointed simplices. `hurewicz_const`: the constant simplex gives `0`.
- `hurewicz_naturality`: along any map of simplicial sets.
- `hurewiczClass` (`SphereModelDegree.lean`): the map
  `HomotopyClasses X (n + 1) x → (R ⟶ H_{n+1}(X; R))` on the repository's classes, with
  `hurewiczClass_one = 0`.

**The simplicial sphere model** `sphereModel m = Δ[m]/∂Δ[m]`. It is built directly: a `k`-simplex is
the base point `none` or a `k`-simplex of `Δ[m]` outside `∂Δ[m]`, and faces that land in the boundary
go to the base point.
- `degenerate_of_lt` and the instance `HasDimensionLT (m + 1)`: every simplex of dimension `> m`
  is degenerate. `ιS_mem_nonDegenerate`, `eq_ιS_of_mem_nonDegenerate`: for `m ≥ 1` the top simplex
  `ιS` is the only nondegenerate `m`-simplex.
- `proj : Δ[m] ⟶ sphereModel m` (the quotient map), `taut` (it as a pointed `m`-simplex),
  `classify f : sphereModel m ⟶ X` (the classifying map of a pointed simplex; `proj_classify`,
  `classify_base`, `classify_const`).
- **Transfer lemma** `hurewicz_eq_classify`: `hurewicz f = hurewicz taut ≫ H(classify f)`.

**Generator** (`m = n + 2 ≥ 2`). The normalized complex of the model is `0` in degrees `n + 1` and
`n + 3` (`isZero_normalized_pred`, `isZero_normalized_succ`). In degree `n + 2` it is one copy of
`R` (`topIso`, from Mathlib's coproduct description over nondegenerate simplices).
- **`homologyIso : H_{n+2}(Δ[n+2]/∂Δ[n+2]; R) ≅ R`**. It is the composite of the quasi-isomorphism
  to the normalized complex, `isoHomologyπ`, `iCyclesIso` and `topIso`.
- **`hurewicz_taut_homologyIso`**: the tautological class goes to `𝟙 R`. So the class of the
  quotient map is a generator.
- `hurewicz_eq_homologyIso_inv`: for every pointed `(n + 2)`-simplex `f` of any `X`,
  `hurewicz f = homologyIso⁻¹ ≫ H_{n+2}(classify f)`.

**Integer degree on the model** (`SphereModelDegree.lean`). `modelDegree n g = endInt (homologyIso⁻¹ ≫ H(g) ≫
homologyIso)`, the integer by which a self-map `g` of `Δ[n+2]/∂Δ[n+2]` acts on `H_{n+2}(-; ℤ) ≅ ℤ`.
It satisfies `modelDegree_id = 1`, `modelDegree_comp` (multiplicative) and `modelDegree_classify`.
The two maps of the request: **`modelDegree_const`** (constant map: `0`) and **`modelDegree_taut`**
(the classifying map of the quotient `Δ[n+2] ⟶ Δ[n+2]/∂`: `1`). These are values of a homology
computation on the simplicial model `Δ[3]/∂Δ[3]` (take `n = 1`). They are not degrees of the
topological maps `Δ³/∂ → S³`.

**The `S³` tetrahedra of section 43** (`K(S³)`, `tetQ = pullPt (sigma 2)`, `tetC`):
- `hurewicz_tetC`: `0`.
- `hurewicz_tetQ`: `homologyIso⁻¹ ≫ H₃(q̂)`, with `q̂ = classify tetQ : Δ[3]/∂Δ[3] ⟶ K(S³)`. It is
  the image of the generator.
- `hurewicz_sigma`: pushed into `H₃(Sing S³; R)` along the inclusion, this is the class of `sigma 2`.
- **`degree_of_isIso`, the exact remaining hypothesis.** If `H₃(q̂; ℤ)` is an isomorphism, then
  `deg = endInt ∘ (homologyIso ∘ H₃(q̂)⁻¹ ∘ hurewiczClass)` is a function
  `HomotopyClasses K(S³) 3 → ℤ` with `deg [tetQ] = 1` and `deg [tetC] = 0`. It is invariant
  because `hurewiczClass` is. The inequality `[tetQ] ≠ [tetC]` of section 43 is not used.

**Not done (the exact gap).** No numerical degree of the topological maps `Δ³/∂ → S³` is proved.
The hypothesis of `degree_of_isIso`, `H₃(K(S³); ℤ) ≅ ℤ` generated by `[tetQ]` (equivalently, for
`Sing S³`, by `[sigma 2]`), is open. Two routes:
- singular excision or Mayer–Vietoris, which the pinned Mathlib does not have;
- (i) `|Δ[3]/∂Δ[3]| ≅ S³`, (ii) invariance of simplicial homology under weak equivalences or
  anodyne extensions (horn-pushout invariance of the normalized complex), and (iii) Milnor's
  theorem for non-Kan simplicial sets. Only the Kan case of (iii) is formalized here
  (`Challenge.lean`), and `Δ[3]/∂Δ[3]` is not Kan.

Neither route is attempted here. Also not done: the case `m = 1` of the generator (`H₁` of the
simplicial circle `Δ[1]/∂Δ[1]`), and the group law on `HomotopyClasses` (so `hurewiczClass` is not
claimed to be a homomorphism).

Verification: `lake build NaturalCoherence`, the default `lake build`, and the four check files
(`Tests.lean` section `SphereModelTests`, with `#guard_msgs` axiom checks for
`hurewicz_eq_of_relStruct₀`, `hurewicz_taut_homologyIso`, `hurewicz_eq_homologyIso_inv`,
`modelDegree_const`, `hurewicz_tetQ` and `degree_of_isIso`). 66 new audit entries; each depends on at
most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new axioms, no `native_decide`.
Toolchain and Mathlib pin unchanged.

### 48. Maximality of the core; realized components are the path components (`CoreComponents.lean`)

Built on `db0b5b4` (public `main`, after section 46), rebased onto `ac9372c` (after section 47).
Namespace `NaturalCoherence.CoreComponents`.
This closes the two caveats of sections 45 and 46: maximality of the core, and the identification
of `|Comp x|` with a topological path component of `|core X|`. Joyal's theorem is used as proved
in section 46 (`JoyalCore.kanComplex_core`); nothing about it is redone.

**Maximality.**
- `exists_rightInv`: in a Kan complex, every edge `e : x → y` has an edge `r : y → x` with a
  `CompStruct e r (id x)` (a `Λ[2, 0]` filler of `(e, id x)`, glued by `horn₂₀.isPushout`).
- **`isInvEdge_of_kanComplex`**: every edge of a Kan complex is invertible (`IsInvEdge`). Applying
  `exists_rightInv` to `e` and to `r` makes the class of `e` an isomorphism of the homotopy category
  (`r` has a left and a right inverse there), and `isInvEdge_iff_isIso` (section 41) gives an
  `InvStruct`.
- `isInvEdge_map`: simplicial maps preserve invertible edges (Mathlib's `InvStruct.map`).
- **`range_le_core`**: the image of any simplicial map from a Kan complex lies in `core X`;
  **`le_core_of_kanComplex`**: every Kan subcomplex of any simplicial set `X` is contained in
  `core X`; `eq_core_of_kanComplex_of_le`.
- **`isGreatest_core`**: for a quasicategory `X`, `core X` is the greatest element of
  `{A : X.Subcomplex | KanComplex A}`.

**Realized `π₀` and the retraction (any simplicial set `K`, no hypothesis).**
- `vtx s k`, `vtx_class`: all vertices of a simplex have the same simplicial `π₀`-class (the edge
  `0 → k` of the simplex). `π₀Disc K`: Mathlib's `π₀ K` with the discrete topology; `classOf s`;
  `classOf_map`; `mem_compSub_iff`: `s ∈ Comp x ↔ classOf s = [x]`.
- **`realizedπ₀ K : C(|K|, π₀Disc K)`** (`ℝ≥0` model), by chart descent
  (`RealizationChartMap.descend`) from the constant charts `Δᵃ → {classOf s}`;
  `realizedπ₀_char`: every point of a realized simplex goes to the class of its vertices.
- `compRetract x : K ⟶ Comp x` (identity on the component, constant at `x` elsewhere; natural
  because membership only depends on `classOf`), **`ι_compRetract`**: `ι ≫ compRetract = 𝟙`.
- `joined_char`, `joined_vtx`, `joined_of_edge`, **`joined_of_π₀_eq`**: realized vertices with the
  same simplicial class are joined by a path. `π₀_comp_eq`: any two vertices of `Comp x` have the
  same class **in `Comp x`** (the zigzag of edges stays in the component).
  **`pathConnectedSpace_nnToTop_comp`**, `pathConnectedSpace_toTop_comp`: `|Comp x|` is path
  connected.

**Path components (Mathlib's realization `SSet.toTop`, any `K`).**
- **`range_realize_ι`**: the range of `|ι| : |Comp x| ⟶ |K|` is `realizedπ₀⁻¹ {[x]}`;
  `isClopen_range_nnToTop_ι`, **`isClopen_range_toTop_ι`** (transported along `nnToTopIso`).
- `homeoRange`, `pathComponent_eq_range_of_isClopen`: a continuous map with a continuous left
  inverse is a homeomorphism onto its range; a path-connected clopen range is the path component
  of each of its points.
- **`pathComponent_eq_range`**: `pathComponent (|ι| q) = range |ι|` for every `q ∈ |Comp x|`.
  **`compHomeoPathComponent`**, **`compHomeoPathComponentVertex`**:
  `|Comp x| ≃ₜ pathComponent (|ι| q)` and `|Comp x| ≃ₜ pathComponent |x|`; the forward map is
  `|ι|` (`compHomeoPathComponent_apply`, by `rfl`), the inverse is `|compRetract x|`.
- **`exists_pathComponent_eq`**: every path component of `|K|` is the range of `|ι|` for some
  vertex. **`vertexPt_mem_pathComponent_iff`**: realized vertices lie in the same path component
  iff they have the same simplicial `π₀`-class.

**Core application.**
- `core_compHomeoPathComponent`: `|Comp x| ≃ₜ pathComponent |x|` in `|core X|`.
- **`core_pathComponent_contractibleSpace`**: for a quasicategory `X` with
  `EmptyOrContractibleMaps X` (the conditional hypothesis of section 39; not antisymmetry of a
  CHPO order, see `based_sphere_antisymmetric_not_hypothesis`), every path component of
  `|core X|` is a `ContractibleSpace`. The contraction is section 45's on `|Comp x|` (through
  section 46), transported along the homeomorphism. `core_pathComponent_vertex_contractibleSpace`
  at a realized vertex; `nerve_core_pathComponent_contractibleSpace`: unconditional for nerves of
  preorders.

**Scope.** The identification of components holds for every simplicial set; only contractibility
uses `EmptyOrContractibleMaps X`, which stays an explicit hypothesis. No Whitehead theorem, no
comparison with `Sing`, no product preservation of realization. Nothing is claimed about
mapping spaces of a quasicategory being Kan, or about an antisymmetric CHPO order.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `CoreComponentsTests`, with `#guard_msgs`
axiom checks for `isGreatest_core`, `compHomeoPathComponentVertex`,
`vertexPt_mem_pathComponent_iff` and `core_pathComponent_contractibleSpace`) and
`lake env lean NaturalCoherence/Audit.lean`: 57 new audit entries (after section 47), each
depending on at most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new axioms,
no `native_decide`. Toolchain and Mathlib pin unchanged.

### 49. The presheaf Kleisli construction on the point: mapping spaces need not be empty or contractible (`PresheafKleisli.lean`)

Built on `ac9372c` (public `main`, after section 47), reconciled onto `9fba966` (after section 48). Namespace `NaturalCoherence.PresheafKleisli`.
Independent of the realized-component work (sections 45, 48) and of the `S³` work (sections 43, 47);
it uses only `QuasiCore` (`LMap`, `lmapZeroEquivEdge`, `EmptyOrContractible`,
`EmptyOrContractibleMaps`, `exists_simplex_of_faces`, `comparison_unique`) and Mathlib's nerve API
(`nerve.homEquiv`, `nerve.homEquiv_comp`, `nerve.edgeMk`, `nerveMap`).

**Mathematics.** For the free presheaf construction `P(C) = Fun(Cᵒᵖ, S)`, the Kleisli
construction has `Map_Kl(C, D) = core Fun(C, P(D))`. On the terminal one-object category,
presheaves are spaces by evaluation, so `Map_Kl(*, *) ≃ core S`. Its loops at the discrete
two-point space `2` are `Aut(2) ≃ Σ₂`: exactly two self-equivalences, in different components.
So `Map_Kl(*, *)` is neither empty nor contractible. This refutes `EmptyOrContractibleMaps` for the
presheaf Kleisli construction.

**What is proved.**
- *Evaluation, size-correctly.* `Pt = Discrete PUnit` (small), `PSh = Ptᵒᵖ ⥤ Type u`.
  `presheafEval : PSh ≌ Type u` (`presheafEval_functor_obj`: it is evaluation at the point, by
  `rfl`). `kleisliHomEval : (Pt ⥤ PSh) ≌ Type u` (`kleisliHomEval_functor_obj`), and
  `kleisliHomCoreEquiv : Core (Pt ⥤ PSh) ≌ Core (Type u)`. These categories live in
  `Type (u + 1)` with `u`-small homs, and the nerve below is an `SSet.{u + 1}`. They concern
  set-valued presheaves, i.e. the discrete spaces.
- *The full subgroupoid on discrete spaces* `DiscSpaces = Core (Type u)` (sets and bijections).
  `two = ULift Bool`. `autTwoEquiv : (two ⟶ two) ≃ Perm (ULift Bool)`, **`card_aut_two`**
  (`Nat.card (two ⟶ two) = 2`), `swapTwo_ne_id`, `aut_two_cases` (every self-equivalence is `𝟙`
  or `swapTwo`). `lmapAutTwoEquiv`, `card_lmap_two`: the vertices of `Hom^L(two, two)` in
  `nerve DiscSpaces` are these two self-equivalences.
- *Detection, for any simplicial set.* `exists_compStruct_id`: in a contractible Kan complex,
  parallel edges `e₁, e₂ : x → y` bound a `2`-simplex with faces `(id_y, e₂, e₁)`.
  `homEquiv_eq_of_contractible`: a map to a nerve then identifies their morphisms.
  **`not_emptyOrContractible_of_detect`**: a vertex with two loops separated by a map to a nerve
  rules out `EmptyOrContractible`.
- *The nerve.* `nerve_lmap_not_emptyOrContractible` (any category, two distinct parallel
  morphisms), **`nerve_lmap_two_not_emptyOrContractible`** (loops at `two`) and
  `not_emptyOrContractibleMaps_discSpaces`.
- *Interface theorem.* `KleisliDiscreteComparison K t` for `K : SSet.{u + 1}` and a vertex `t` is
  the **explicit comparison assumption**. It consists of maps
  `incl : nerve DiscSpaces ⟶ LMap K t t` and `trunc : LMap K t t ⟶ nerve DiscSpaces` with
  `incl ≫ trunc = nerveMap F` for a faithful functor `F`. `ofRetract` covers the strict-retract
  case `incl ≫ trunc = 𝟙`. `trunc_separates`: the images of `𝟙` and `swapTwo` at `incl two` are
  separated by `trunc`. **`lmap_not_emptyOrContractible`**: `Hom^L_K(t, t)` is not empty or
  contractible. **`not_emptyOrContractibleMaps`**: `¬ EmptyOrContractibleMaps K`.

**Not proved / scope.** The pinned Mathlib has no `∞`-category of spaces, no space-valued presheaf
monad and no Kleisli `∞`-category. None is constructed here, and `Map_Kl(*, *) ≃ core S` is not
verified. The comparison is exactly the hypothesis `KleisliDiscreteComparison`, and no instance
of it is built for an actual Kleisli model. The faithful-functor form asks for a strict equality
of simplicial maps `incl ≫ trunc = nerveMap F`. A comparison holding only up to homotopy is not
covered. The `1`-categorical evaluation equivalences concern set-valued presheaves only.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `PresheafKleisliTests`, with `#guard_msgs`
axiom checks for `card_aut_two`, `not_emptyOrContractibleMaps_discSpaces` and
`KleisliDiscreteComparison.not_emptyOrContractibleMaps`) and
`lake env lean NaturalCoherence/Audit.lean` (also `FixedShellsTests.lean`, `FixedShellsAudit.lean`): 23 new audit entries, each depending on at most
`propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no new axioms, no `native_decide`.
Toolchain and Mathlib pin unchanged.

### 50. Simplicial homology is invariant under anodyne extensions; the sphere model after fibrant replacement (`AnodyneHomology.lean`, `SphereModelAnodyne.lean`)

Developed on `ac9372c` (after section 47), integrated on `de4aebf` (after sections 48-49). Namespaces `NaturalCoherence.AnodyneHomology` and
`NaturalCoherence.SphereModel`. This tranche attacks the hypothesis left open by
`degree_of_isIso` (section 47). It proves a general prerequisite and reduces the hypothesis to a
statement about a map between Kan complexes. **It does not prove the hypothesis.**

**Library check (pinned Mathlib).** Section 47 said that Mathlib lacked the needed homology. At
this pin Mathlib does have: relative simplicial homology with its long exact sequence
(`SimplicialSet/Homology/Relative.lean`), homotopy invariance of simplicial homology
(`SSet.Homotopy.congr_homologyMap`), singular homology of spaces with homotopy invariance
(`SingularHomology/`), the class `anodyneExtensions` with its small-object-argument description
(`anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape`), and Grothendieck axioms
(`AB4`, `AB5` for `ModuleCat`). It does not have singular excision, Mayer–Vietoris,
`|Δ[n]/∂Δ[n]| ≅ Sⁿ`, the Kan–Quillen model structure, or the statement that homology commutes
with colimits. So the excision / Mayer–Vietoris route is not available. This tranche follows
the anodyne route.

**General theorem** (`AnodyneHomology.lean`). Coefficients: any `R` in an abelian category `C`
(hom universe that of the simplicial sets) with coproducts, `AB4` and `AB5` (`AB5OfSize.{0, 0}`,
for `ℕ`-indexed compositions); `ModuleCat ℤ` qualifies.
- **`isIso_homologyMap_of_anodyne`**: for every anodyne extension `f : X ⟶ Y` of simplicial
  sets, `H_d(f; R)` is an isomorphism for all `d`. **`monoQis_chains_of_anodyne`**: the chain
  map is a monomorphism and a quasi-isomorphism. No Kan condition on `X` or `Y`.
- Step 1, horns. `seg a b` is the straight homotopy `Δ[n] ⊗ Δ[1] ⟶ Δ[n]` between
  order-preserving maps `a ≤ b`. It restricts to subcomplexes stable under it (`homotopyOn`),
  and `Λ[n, k]` is stable when `a`, `b` take values in `{v, k}` (`stable_horn`). The zigzag
  `id ≥ min(-, k) ≤ const k` contracts both `Λ[n, k]` and `Δ[n]` to the vertex `k`.
  **`isIso_homologyMap_horn`** (instance): `H_d(Λ[n, k] ↪ Δ[n]; R)` is an isomorphism, with
  inverse `H_d(toVertex)`, for any coefficients in a preadditive category with coproducts.
- Step 2, complexes. `monoQis` = monomorphic quasi-isomorphisms in `HomologicalComplex C c`.
  `quasiIso_f_iff`: in a short exact sequence, `QuasiIso S.f ↔ S.X₃.Acyclic`. Hence `monoQis_iff`
  (mono with acyclic cokernel). `monoQis` is stable under cobase change (the cokernels agree,
  `isIso_cokernel_map_of_isPushout`) and under colimits of every shape `J` with exact
  `J`-colimits (`exactAt_of_isColimit`: such colimits of complexes exact at `i` are exact at `i`,
  via `colim.exact_mapShortComplex` and `exact_of_evaluation`). So it is stable under coproducts
  (`AB4`), filtered colimits (`AB5`), transfinite compositions and retracts.
- Step 3, transfer. `chains R : SSet ⥤ ChainComplex C ℕ` preserves colimits
  (`preservesColimitsOfShape_chains`: degreewise it is evaluation followed by the left adjoint
  `sigmaConst.obj R`). Horn inclusions are in `monoQis` (`horn_mem`), and so are pushouts of
  coproducts of horn inclusions (`coproducts_le`). Mathlib's description of anodyne extensions
  as retracts of `ℕ`-indexed compositions of such pushouts then gives the theorem.

**The sphere model and the `S³` hypothesis** (`SphereModelAnodyne.lean`).
- `repl m`, `replι m`: the small-object fibrant replacement of `Δ[m]/∂Δ[m]`.
  `anodyneExtensions_replι` holds and `kanComplex_repl` (instance) holds.
  **`replHomologyIso : H_{n+2}(repl (n+2); R) ≅ R`**, with **`hurewicz_taut_replHomologyIso`**:
  the image of the quotient class is the generator.
- **`isIso_homologyMap_realizationUnit`**: for a Kan complex `X`, `X ⟶ Sing |X|` is an
  isomorphism on simplicial homology with any coefficients. It uses the repository's
  `realizationUnit_isHomotopyEquivalence` (`Solution.lean`, now imported by `NaturalCoherence`)
  and homotopy invariance. **`replSingHomologyIso : H_{n+2}(Sing |repl (n+2)|; R) ≅ R`**, with
  generator the image of the quotient class (**`hurewicz_taut_replSingHomologyIso`**). This is
  singular homology of an actual space, the realization of the Kan replacement.
- `exists_extension`: `K(S³)` is Kan, so `q̂ = classify tetQ` extends along any anodyne
  `j : Δ[3]/∂Δ[3] ⟶ F` to some `φ : F ⟶ K(S³)`.
- **`isIso_q_iff`**: for every such extension, `IsIso H₃(q̂; ℤ) ↔ IsIso H₃(φ; ℤ)`.
- **`degree_of_homotopyEquiv`**: if some such `φ` is a simplicial homotopy equivalence, then
  `H₃(q̂; ℤ)` is an isomorphism and `degree_of_isIso` gives `deg [tetQ] = 1`, `deg [tetC] = 0`.

**Not proved (the exact remaining gap).** `IsIso H₃(q̂; ℤ)` is still open, and so is the numerical
degree on `K(S³)`. Equivalently (`isIso_q_iff`), what is missing is `IsIso H₃(φ; ℤ)` for the
extension `φ : repl 3 ⟶ K(S³)`, a map between Kan complexes. Either of the following would close
it:
- `φ` is a simplicial homotopy equivalence. This needs Whitehead's theorem for Kan complexes
  together with the homotopy groups of `S³` and of `repl 3` in all degrees. None of these is
  formalized here.
- A comparison of `Sing |repl 3|`, where `H₃ ≅ ℤ` is now proved, with `Sing S³`. This needs
  (i) a homeomorphism `|Δ[3]/∂Δ[3]| ≅ S³` compatible with `sigma 2`, and (ii) that the realization
  of an anodyne extension induces an isomorphism on singular homology. Step (ii) is topological:
  pushouts of `|Λ[n,k]| ↪ |Δ[n]|` and colimits of the realization, or excision.

The `ℕ`-indexed form of the small object argument needs `AB5OfSize.{0, 0}`. The general theorem is
stated for simplicial sets in any universe `w`, with coefficients whose hom universe is `w`.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean` (section `AnodyneHomologyTests`, with `#guard_msgs`
axiom checks for `isIso_homologyMap_horn`, `monoQis_chains_of_anodyne`,
`isIso_homologyMap_of_anodyne`, `hurewicz_taut_replHomologyIso`,
`isIso_homologyMap_realizationUnit`, `hurewicz_taut_replSingHomologyIso`, `exists_extension`,
`isIso_q_iff`, `degree_of_homotopyEquiv`) and `lake env lean NaturalCoherence/Audit.lean`: 68 new
audit entries, each depending on at most `propext`, `Classical.choice` and `Quot.sound` (1639
entries in all, none outside these). No `sorry`, no new axioms, no `native_decide`. Toolchain and
Mathlib pin unchanged.

### 51. Finite ordinary horn search in the free chosen Kan complex (`HornSearch.lean`, `HornSearchNatural.lean`)

Built on `de4aebf` (public `main`, after section 49), merged with `f84ebb3` (section 50). Namespace `NaturalCoherence.HornSearch`.
Independent of the `S³` work (sections 43, 47, 50) and of the presheaf Kleisli work (section 49):
`HornSearch.lean` imports only `Free.lean` and Mathlib's `HornColimits`; `HornSearchNatural.lean`
adds `Obstruction.lean` (section 2).

**Mathematics.** The ordinary free chosen Kan complex `F A` (`Free.lean`) is the colimit of stages
`X 0 = A`, `X (m + 1)` = `X m` with one cell attached along each ordinary horn of `X m` that is new
(does not factor through `X (m - 1)`). For an effectively presented, degreewise finite input,
every stage is effectively presented and degreewise finite: in degree `d` only horns of
dimension `≤ d + 1` contribute cells. So the simplices of `F A` are exactly the finite-stage horn
words, equality of words is decidable, and a filler of finitely represented boundary data can be
found by enumerating words stage by stage.

**What is proved.**
- *Effective data* (computable). `Raw`: degreewise types with `DecidableEq`, the action of
  `SimplexCategory` morphisms, a list of simplices per degree, and a Boolean `old` predicate;
  `Raw.Lawful` (functoriality, complete lists); `Raw.toSSet`. Horn data `HornD` (missing index,
  faces with `none` at the missing index; `Good` = well formed, compatible as in
  `horn.IsCompatible`, new). `Raw.Cell`: good horn data and a monotone `s` outside the horn.
  `Raw.step` (old simplices `⊕` cells; faces of a cell inside the horn are evaluated through the
  horn data, `Raw.hornValue`, via the least missed face `firstMiss`), `Raw.cellList`,
  `dim_le_of_cover`, `mem_cellList`. `eff R0 m`: the `m`-th effective stage.
- *One stage* (`Free.Stage` with a monic `inc`; any lawful `R` with `Ψ : R ≅ S.cur` whose old
  simplices are exactly the image of `S.inc`). `horn_factors_iff` (a horn factors through a mono
  iff its faces do), `semHorn` (the horn glued from effective faces, `horn.IsCompatible.desc`),
  `hornValue_comp`, **`step_lawful`**, `newOf` (effective cells give new horns), `nextHom`,
  `dataOf`/`dataOf_good` (new horns give effective horn data), `cellMap`, `nextInv` (by
  `Free.Stage.descNext`), **`nextIso : R.step ≅ S.next`**, `nextIso_inl`, **`nextIso_old`** (the old
  simplices of the next stage are exactly the image of `S.toNext`).
- *Tower.* `input h0` (the simplicial set presented by `R0`), **`stageIso h0 m : eff R0 m ≅
  Free.X (input h0) m`** for every `m`. `interp`, `interp_inl` (compatible with the stage
  inclusions), `interp_act`, `interp_injective` (at a fixed stage), **`interp_surjective`** (every
  simplex of `F A` is a finite-stage word, from `Free.exists_factor`).
- *Search* (computable). `Word R0 d := Σ m, (eff R0 m).S d`. `wordEq` (compare at the stage
  `m + m'`, `wordEq_iff`), `wordFace`, **`check`** (the candidate certificate check: the faces of a
  candidate are the boundary words), **`check_iff`** (sound and complete), `cands N d` (all words of
  stage `≤ N`; fair: `mem_cands`), `search b N`. **`search_sound`**, **`search_complete`**
  (termination whenever a filler exists in the ordinary free construction),
  **`exists_search_iff`**, `findFiller`/`findFiller_fills` (unbounded search via `Nat.find`).
- *Natural fillers* (`HornSearchNatural.lean`). `extends_iff_faces` (a map `∂Δ[n + 1] ⟶ X` extends
  to `Δ[n + 1]` iff some simplex has its faces), `Represents`, **`exists_boundaryWords`** (every
  uniform boundary is represented by `n + 2` words), **`exists_naturalFiller_iff_search`**: a uniform
  boundary of `F A` has a strictly natural filler iff the search over its boundary words succeeds
  at some finite bound; `exists_naturalFiller_of_search`.
- *Effective inputs.* `subSimplex k P hP` (a subcomplex of `Δ[k]` cut out by a Boolean predicate
  closed under precomposition), `subSimplex_lawful`, `effSimplex`, `effHorn`, `vertexWord`.

**Tests** (section `HornSearchTests` of `Tests.lean`). For `Λ[2, 1]` and the boundary `(2, 0)` of
the missing edge, `(search b02 0).isNone` and `(search b02 1).isSome` are proved by
`decide +kernel` (kernel evaluation of the search, no `native_decide`), giving
`exists_fills_b02 : ∃ σ, Fills _ b02 σ` in `F Λ[2, 1]`. By compiled evaluation (`#guard`): the
certificate has stage `1`; for `∂Δ[1]` there are `222` words of stage `≤ 2` in degree `1` and none
fills `(1, 0)`; for `Λ[3, 1]` the missing triangle `023` is filled at stage `1` and not at stage `0`.
To let the kernel evaluate the check, the stage types use a cast-free `DecidableEq` on sums
(`sumDecEq`) and the decidability instances are given with `inferInstanceAs`.

**Not proved / scope.**
- Only ordinary horns and the ordinary free construction of `Free.lean`. Countably decorated
  horns (sections 27, 32, 33) are not claimed to be effectively enumerable, and nothing here is
  about `DecoratedFree`; a decorated horn carries `ℕ` many extra simplices, which a finite word
  does not.
- The search is a semi-decision procedure. It terminates exactly when a filler exists; it does
  not decide that no filler exists (the `∂Δ[1]` test is a bounded check only).
- The input must be given as effective, degreewise finite data (`Raw` with `Raw.Lawful`). An
  arbitrary `SSet` with finitely many nondegenerate simplices (`SSet.Finite`) is not converted to
  such data here. The examples `effSimplex`, `effHorn` are effective descriptions; no isomorphism
  with Mathlib's `Δ[k]`, `Λ[k, i]` is proved.
- The words are effective normal forms (old simplex or cell simplex at each stage), not a
  reduced syntax of iterated fills with faces and degeneracies. The enumeration is exhaustive
  and exponential; no complexity bound is claimed.
- `#print axioms` lists `Classical.choice` also for the computable definitions (`check`,
  `search`): it enters through proof terms inside Mathlib decidability instances. Computability is
  shown by compiled and kernel evaluation in the tests.

Verification: `lake build NaturalCoherence`, the default `lake build`,
`lake env lean NaturalCoherence/Tests.lean`, `lake env lean NaturalCoherence/Audit.lean` (61 new
audit entries, each depending on at most `propext`, `Classical.choice` and `Quot.sound`; 1717
entries in all after the merge with section 50, none outside these), and the two fixed-shell
files. No `sorry`, no new axioms, no `native_decide`. Toolchain and Mathlib pin
unchanged.

## What remains

- (Non-contractibility of `S²` and `S³`: done in section 36.)
- (Singleton pointed class sets in dimensions `1`, `2` of `Sing S³` and dimension `1` of
  `Sing S²`: done in section 37; no group law constructed.)
- (A bijection of pointed sets between the `2`-classes of `Sing S²` and `ℤ`, and the frame-`bS`
  raw degree `-1` of the quotient triangle (normalised coordinate `+1`): done in section 40; no
  group law.)
- **Numerical degrees of the unitors and of `S³` tetrahedra**: the actual chosen unitors of
  `Sing S²` at the degenerate loop (with `fill (e, e) = σ`) have normalised label `-1` (section 42),
  and so do those of the based-vertex subcomplex `K(S²)` (section 43, numerical coordinate `degK`).
  Unitors at non-degenerate loops remain open. For `S³`, section 47 adds the Hurewicz class of
  pointed simplices (a homotopy invariant), `H₃(Δ[3]/∂Δ[3]; ℤ) ≅ ℤ` with the quotient class as
  generator, the transfer lemma, and the integer degree `0`/`1` of the constant and quotient
  self-maps of the simplicial model. The numerical degree on `K(S³)` (`deg [tetQ] = 1`,
  `deg [tetC] = 0`) is reduced to one open hypothesis: `H₃(q̂; ℤ)` is an isomorphism
  (`degree_of_isIso`), i.e. `H₃(S³; ℤ) ≅ ℤ` generated by the quotient tetrahedron.
  Section 50 proves that simplicial homology is invariant under anodyne extensions. It computes
  `H₃ ≅ ℤ` for the Kan fibrant replacement of `Δ[3]/∂Δ[3]` and for `Sing` of its realization,
  with the quotient class as generator. It reduces the hypothesis to `H₃(φ; ℤ)` being an
  isomorphism for an extension `φ : repl 3 ⟶ K(S³)` of `q̂` (`isIso_q_iff`); a homotopy
  equivalence suffices (`degree_of_homotopyEquiv`). That last step is still open.
- (Kan-ness of the core of a quasicategory (Joyal): done in section 46, for every
  quasicategory; sections 41 and 44 reduce it to special outer horns, section 46 fills them in all
  dimensions.)
- (Topological contractibility of realized core components `|Comp x|`: done in section 45, and
  without residual in section 46; section 48 identifies `|Comp x|` with the path component of the
  realized vertex in `|core X|`, so every path component of `|core X|` is contractible under
  `EmptyOrContractibleMaps X`.)
- (Maximality of the core among Kan subcomplexes: done in section 48.)

- (Finite ordinary horn search for effective inputs: done in section 51, as a semi-decision
  procedure; decorated horns are out of scope there.)

- **Presheaf Kleisli comparison** (section 49): constructing the space-valued presheaf Kleisli
  `∞`-category and an instance of `KleisliDiscreteComparison` for it.

- **Mathlib weak equivalences.** Not available at this Mathlib pin: the Kan–Quillen model
  structure is still an upstream TODO (`AnodyneExtensions/Basic.lean`). `WeaklyContractible` is
  the Kan-test definition. `circleCoc_weakEquiv` is stated through `π₀`, `π₁` and the
  combinatorial homotopy classes. Once Mathlib has the weak equivalences, two things remain:
  showing they agree with these definitions, and restating `circleCoc_weakEquiv` with them.
- **Topological realization.** Nothing compares `circle`, `U F circle` or `BZ` with `|S¹|` or
  with topological homotopy groups. That needs the comparison between the combinatorial
  homotopy groups of a Kan complex and those of its geometric realization (Milnor's theorem). It
  is not in Mathlib at this pin, and it is theorem-sized well beyond this tranche.
- **Group structure.** For the free circle and `BZ`, `π₁` is now a group under composition of
  loops and the winding number is a group isomorphism with `ℤ` (section 25). Not done: a group
  structure on `HomotopyClasses X n x` for a general Kan complex (Mathlib at this pin has
  `PtSimplex.MulStruct` and associativity data but no group law), abelianness for `n ≥ 2`, and
  the action of `π₁`. Sections 12–13 use Mathlib's topological `π_ 2`, which is a group.
- **Fixed-recipe boundaries.** Two boundaries are treated: the mixed-whiskering normalized
  boundary and the inner-right pentagon front 3-cell. Preservation is proved for the recipes
  listed in sections 7–8, (section 19) for the full explicit pentagon witness, and (section 23)
  for the coinverse and inverse recipes. Recipes of the native interface that are not used by
  these constructions (e.g. the interchange cells `interchangePrime*`) are not done.
- **Spine versus Mathlib's spine.** `Spine.toStdSimplex` is a monomorphism and `Spine` is
  isomorphic to its image (section 26). Not done: identifying that image with a named spine-type
  subcomplex of `Δ[4]` (e.g. the union of the faces `stdSimplex.face {i, i+1}`). Nothing above
  depends on this.
- **Track criterion, general form.** The criterion is proved when the faces `d₀` and `d₁` are
  `2`-cells (`γ.toTriangle`, `β.toTriangle`), either against a reference tetrahedron
  (`nonempty_tetrahedron_iff_track`) or against the track read off from `d₀, d₂, d₃`
  (`nonempty_tetrahedron_iff_hornTrack`, no reference needed). This covers both recipe
  boundaries (their `d₀` is `reflPath2 (reflPath _)`). Not done: a boundary of four arbitrary
  triangles (`d₀` not degenerate on its first edge), and a form symmetric in all four faces.
  The criterion singles out `d₁`.
- **Natural fillers are not unique.** Any two natural fillers of the glued boundaries are joined
  by a natural homotopy (`exists_naturalFillers_one`, since the shapes are weakly contractible).
  No canonical choice is made.
- **Free nullity versus pointed nullity.** The equivalence used is per boundary (move along a
  horn filler, then test). There is no general statement about free homotopy classes of
  spheres as `π₁`-orbits.
- **Free decorated chosen Kan complex.** Built in section 32: the `ω₁`-transfinite free
  construction attaching exactly one cell per new decorated horn, its strict universal property
  for decorated fillers (`homEquiv`) and the anodyne, monic unit. Section 33 proves the native
  form of the universal property for arbitrary native Kan complexes, native uniform natural
  filling and the pointed comparison criterion. Still open there: uniqueness of the comparison
  class itself (only its triviality is choice-independent), a group structure on it, and an
  explicit example of a generated vertex outside the image of the unit. Section 35 settles the
  special case of loops at the generator of the free object on `Δ[0]`: there, the exact-track
  comparison class of two uniform loops is unique and is transported naturally along strict
  pointed maps. Witnesses are not claimed unique (only joined by an exact `Path3`), and the general
  arbitrary-base-point case is unchanged. Section 38 adds natural pointed loops
  (`NaturalLoop.equiv`), uniqueness of natural comparison families, and their compatibility with
  vertical composition and inverses (from strict preservation of `transPath2` and `symmPath2`).
  Still open: horizontal composition and whiskering of these classes.
- **Appendix A.** The left unitor's word compatibility and the pentagon from the defect cocycle
  are done (section 30). Still open: an explicit `3`-simplex for this route (it yields
  `Nonempty` only), and a vanishing argument for the defect other than convexity of warps.
- **Correspondence with the manuscript.** The manuscript is private and is not in this
  repository, so the Lean names are not mapped to its numbered statements.
- (Ordinary naturality over unstructured Kan complexes: done in section 24.)
- The default targets and the Comparator selection are unchanged. `lake build NaturalCoherence`,
  the default `lake build`, the audit and the tests were rerun for this branch. `NaturalCoherence`
  imports `AutomaticCoherence.NativeMixedShells` and `AutomaticCoherence.NativePentagonShells`
  (through `Recipes.lean`) and `AutomaticCoherence.EqualDurationUnitalDecorated` (through
  `UnitalStructural.lean`), so building it also builds those modules.
