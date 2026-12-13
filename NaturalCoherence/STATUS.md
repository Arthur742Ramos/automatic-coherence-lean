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

### 8. Representing shapes, natural tetrahedra at arbitrary data, tracks (stacked branch `claude/representing-shapes-tracks`)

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
  with the edges `{0,1}, {1,2}, {2,3}, {3,4}`.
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
  `coinvPath_simplex_map` (named with `_simplex_` so they do not collide with same-named lemmas in
  the separate draft branch `claude/close-gaps`).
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

## What remains

- **Mathlib weak equivalences.** `WeaklyContractible` is the Kan-test definition. Once Mathlib
  has the Kan–Quillen weak equivalences, show they agree with it (e.g. `A ⟶ Δ[0]` is a weak
  equivalence iff `WeaklyContractible A`). The comparison with combinatorial homotopy sets of a
  Kan replacement is `weaklyContractible_iff_isWeakEquivToPoint`. No comparison with
  topological homotopy groups or with `|A|` is formalized.
- **Circle versus `BZ`.** Higher classes of `U F circle` and of `BZ` are shown to vanish
  (section 6). It is **not** shown that `circleCoc : U F circle ⟶ BZ` is a weak equivalence: the
  `π₀`/`π₁` comparison (that the loop generates `π₁(U F circle)` freely) is missing, and so is a
  comparison of `π₁` with `ℤ` as a group, since no group structure is defined.
- **Topological realization.** Nothing compares `circle`, `U F circle` or `BZ` with `|S¹|` or
  with topological homotopy groups. Geometric realization is not used anywhere.
- **Spine versus Mathlib's spine.** `Shape.Spine` is an iterated pushout. `Spine.toStdSimplex`
  maps it to `Δ[4]` with the right edges, but it is not shown to be a monomorphism or to be
  isomorphic to a spine subcomplex of `Δ[4]`. Nothing above depends on this.
- **Track criterion, general form.** The criterion is proved when the faces `d₀` and `d₁` are
  `2`-cells (`γ.toTriangle`, `β.toTriangle`), either against a reference tetrahedron
  (`nonempty_tetrahedron_iff_track`) or against the track read off from `d₀, d₂, d₃`
  (`nonempty_tetrahedron_iff_hornTrack`, no reference needed). This covers both recipe
  boundaries (their `d₀` is `reflPath2 (reflPath _)`). Not done: a boundary of four arbitrary
  triangles (`d₀` not degenerate on its first edge), and a form symmetric in all four faces
  (an obstruction class in `π₂`, or one equation between composite tracks read off from all
  faces). The criterion singles out `d₁`.
- **Natural fillers are not unique.** Any two natural fillers of the glued boundaries are joined
  by a natural homotopy (`exists_naturalFillers_one`, since the shapes are weakly contractible).
  No canonical choice is made.
- **Other fixed-recipe boundaries.** Only the mixed-whiskering normalized boundary and the
  inner-right pentagon front 3-cell have glued natural boundaries. `transPath2`, `invPath`,
  `coinvPath` and `rightInverseTriangle` now have preservation lemmas. The full pentagon
  witness (`pentagonWitness_native`), `transPath3` and the whiskering/interchange `Path3`
  recipes do not. Each follows the same pattern.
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
- The default targets and the Comparator selection are unchanged. `lake build NaturalCoherence`,
  the default `lake build`, the audit and the tests were rerun for this branch. `NaturalCoherence` now
  imports `AutomaticCoherence.NativeMixedShells` and `AutomaticCoherence.NativePentagonShells`
  (through `Recipes.lean`), so building it also builds those modules.
