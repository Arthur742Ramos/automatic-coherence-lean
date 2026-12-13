# Automatic coherence — Lean 4 formalization

**Authors:** Arthur Freitas Ramos, David Barros Hulak, and Ruy de Queiroz
([citation metadata](CITATION.cff)). **Maintainer:** Arthur Freitas Ramos.
**Licence:** MIT ([LICENSE](LICENSE)).

Lean 4.35.0, Mathlib tag `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`).

## Palomar candidate: the realization–singular unit of a Kan complex

The Comparator configuration [`comparator.json`](comparator.json) selects a single theorem,
stated in [`Challenge.lean`](Challenge.lean) using only Mathlib definitions:

```lean
theorem AutomaticCoherence.realizationUnit_isHomotopyEquivalence (X : SSet.{u}) [X.KanComplex] :
    ∃ g : TopCat.toSSet.obj (SSet.toTop.obj X) ⟶ X,
      Nonempty (SSet.Homotopy (sSetTopAdj.unit.app X ≫ g) (𝟙 X)) ∧
      Nonempty (SSet.Homotopy (g ≫ sSetTopAdj.unit.app X)
        (𝟙 (TopCat.toSSet.obj (SSet.toTop.obj X))))
```

In words: for every Kan complex `X`, the unit `η_X : X → Sing|X|` of Mathlib's adjunction
between geometric realization and the singular simplicial set is a simplicial homotopy
equivalence. There is a simplicial map `g : Sing|X| → X` and there are simplicial homotopies
(Mathlib's `SSet.Homotopy`, i.e. maps through `· ⊗ Δ[1]`, absolute and directed from the first
map to the second) from `η_X ≫ g` to `𝟙 X` and from `g ≫ η_X` to `𝟙 (Sing|X|)`.

**Mathematical context.** This is a classical theorem. Milnor's theorem (Kerodon,
Theorem 3.6.4.1, Tag 0141) says that the unit is a weak homotopy equivalence for every simplicial
set. For a Kan complex it is a homotopy equivalence (Kerodon, introduction to §3.6). It is the
key ingredient of the Quillen equivalence between simplicial sets and topological spaces
(Goerss–Jardine, *Simplicial Homotopy Theory*, §I.11). Its audience is homotopy theorists and
people building formal libraries of homotopy theory. At the pinned revision Mathlib still lists
"Show the adjunction `sSetTopAdj` is a Quillen equivalence" as a TODO in
`Mathlib/AlgebraicTopology/SingularSet.lean`, and does not contain this theorem.

**Scope and limitations.**
- Only the Kan-complex form is formalized; the weak-equivalence statement for arbitrary simplicial
  sets is not part of the submission.
- Homotopies are absolute (relative to the empty subcomplex) and directed, exactly as in
  `SSet.Homotopy`.
- The proof uses only `propext`, `Classical.choice` and `Quot.sound`.
- We do not claim novelty for the mathematics. As far as we could find (November 2026), this is
  the first Lean formalization of this statement. Tau Ceti independently formalizes related facts
  (the unit is a monomorphism and a bijection on `π₀`, and an open pull request shows singular
  sets are Kan), but not this theorem.

**How the proof is organized** (see [`Solution.lean`](Solution.lean) and
`AutomaticCoherence/MainTheorem.lean`):
1. The development works with an earlier Mathlib model of the topological simplex, using
   `ℝ≥0`-valued barycentric coordinates (`AutomaticCoherence/Compat/NNSimplex.lean`).
   `AutomaticCoherence/Compat/NNSimplexBridge.lean` proves that this model is naturally
   homeomorphic to Mathlib's current `StdSimplex ℝ` model. It deduces that the corresponding
   singular functors, realization functors and adjunction units agree up to isomorphism, so the
   theorem transfers to Mathlib's `sSetTopAdj`.
2. A map between Kan complexes is a simplicial homotopy equivalence as soon as the second
   projection `q₁` of its mapping-path factorization lifts against every boundary inclusion
   `∂Δ[n] ⟶ Δ[n]` (`SSet.OrdinaryKanMappingPath.ordinaryHomotopyEquivalence_of_q₁_boundary_lifts`).
3. For the unit, that lifting problem reduces to a statement about singular simplices
   (`SSet.q₁_boundary_lift_of_strict_side_extension`, `SSet.strict_side_of_geometric_relative_unit`).
   Every singular simplex of `|X|` whose boundary comes from `X` is homotopic, relative to its
   whole boundary, to the realization of an actual simplex of `X`
   (`SSet.singularUnit_simplex_class_full`). This is proved by an explicit geometric construction
   using subdivision and approximation in the realization (the `Barycentric*`, `Fat*`, `Native*`
   and `Parametric*` modules).
4. The repository's own homotopies through the ordered prism are converted into Mathlib's
   `SSet.Homotopy`, and the Kan property of the singular set (`TopCat.singular_kan`) is
   transported along the comparison isomorphisms.

## The rest of the repository

The library `AutomaticCoherence` also contains the authors' larger development of
fixed-filler path structures: native and geometric fundamental bigroupoids, a biequivalence
between them, and equal-duration coherence results. These results are **not** part of the
Comparator selection above. The `Audit*` modules report the axioms of their main declarations.
The authors' manuscript *Automatic Coherence in Higher λ-Models: Fixed-Filler Transport and
Unital Coherence* is not yet public.

The legacy higher λ-model interface uses the full function type on objects.
[`ReflexiveKanComplex.obj_subsingleton`](AutomaticCoherence/HigherLambdaModel/Lambda/ReflexiveObjectCollapse.lean)
shows that the object type in this interface is a subsingleton. The research tranche sharpens
this (`NaturalCoherence/LambdaFullRetract.lean`): a native Kan complex underlies a reflexive or
extensional Kan complex iff it has exactly one object, so the full semantics identifies terms
that Church–Rosser separates. Restricted (admissible-function) semantics, with soundness for the
repository's βη and a separating term model, is in section 15 of
[NaturalCoherence/STATUS.md](NaturalCoherence/STATUS.md). Section 16 interprets actual archived
reduction lists in single-object `K(A, 2)` models (each step is the degenerate edge; diamond
comparison labels are length differences times the chosen composition label) and builds the
disjoint union of `K(A_d, 2)` over βη-classes, whose vertices are the term-model classes. The port preserves the legacy
interface; it does not verify a replacement with a categorical function space. The selected
realization–singular theorem is about Mathlib's arbitrary Kan complexes and does not use the
legacy reflexive interface.

## Research tranche: natural coherence for chosen Kan complexes

The separate library `NaturalCoherence` (not a default target, not in the Comparator selection)
formalizes strictly natural horn fillers on chosen Kan complexes. It covers the free chosen Kan
complex `F ⊣ U`, the general natural-filler theorem from weak contractibility of the input
shape, the obstruction corollary, and strict versus ordinary naturality with the inner
`2`-horn example. Status, exact theorem names and open items are in
[NaturalCoherence/STATUS.md](NaturalCoherence/STATUS.md). Build with
`lake build NaturalCoherence`.

## Production and review

The original Lean 4.24 development was written mostly by AI coding agents under the direction
of the human authors, who chose the mathematical route and the statements. Claude Code agents
started the port to Lean 4.35.0 / Mathlib v4.35.0. The port covers the module system, Mathlib API
changes, the `ℝ≥0`-simplex compatibility layer and its comparison with Mathlib, the
Challenge/Solution files and the metadata. The maintainer checked that the Challenge statement
expresses the classical theorem. No independent external review has been performed.
The full Lean 4.35 build passes. A local Lean Comparator run also matched the selected
statement and accepted its proof with only the three standard axioms listed above.
Local checks are distinct from Palomar's protected verification, which is not reported
as complete here. See [BUILDING.md](BUILDING.md) for reproduction and preflight instructions.
The pre-port Lean 4.24 bundle is preserved in this repository's history at commit
`f9ffc52e142e0e6c71976547ca2c4dac3c181cbe`.

## Building

See [BUILDING.md](BUILDING.md).
