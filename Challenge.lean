module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# A Kan complex is homotopy equivalent to the singular complex of its realization

For a simplicial set `X`, let `|X|` be its geometric realization (`SSet.toTop.obj X`) and
`Sing |X|` the singular simplicial set of that space (`TopCat.toSSet.obj |X|`). The
realization–singular adjunction `sSetTopAdj : SSet.toTop ⊣ TopCat.toSSet` has a unit
`η_X : X ⟶ Sing |X|`, sending an `n`-simplex of `X` to its characteristic map
`Δⁿ → |X|`.

**Theorem.** If `X` is a Kan complex, then `η_X` is a simplicial homotopy equivalence:
there is a map of simplicial sets `g : Sing |X| ⟶ X` together with simplicial homotopies
`η_X ≫ g ⟹ 𝟙 X` and `g ≫ η_X ⟹ 𝟙 (Sing |X|)`.

Here a simplicial homotopy `f ⟹ f'` between maps `A ⟶ B` is Mathlib's `SSet.Homotopy f f'`:
a map `A ⊗ Δ[1] ⟶ B` restricting to `f` at the vertex `0` and to `f'` at the vertex `1`
of the simplicial interval `Δ[1]`. No relative condition is imposed (the homotopies are
relative to the empty subcomplex). The statement is universe polymorphic and uses only
Mathlib's definitions; no new definitions are introduced in this file.

This is the classical theorem underlying the Quillen equivalence between simplicial sets
and topological spaces (Milnor 1957; Gabriel–Zisman 1967; Quillen 1967; see e.g.
Goerss–Jardine, *Simplicial Homotopy Theory*, §I.11). The Kan hypothesis is used to
construct the inverse `g`, which is a map *into* `X`; for an arbitrary simplicial set the
unit is still a weak homotopy equivalence, but that more general statement is not part of
this submission.
-/

public section

open CategoryTheory Simplicial

namespace AutomaticCoherence

universe u

/-- **The realization–singular unit of a Kan complex is a simplicial homotopy equivalence.**

For every Kan complex `X`, the unit `η_X = sSetTopAdj.unit.app X : X ⟶ Sing |X|` has a
two-sided homotopy inverse `g : Sing |X| ⟶ X`: there are simplicial homotopies
(maps through `· ⊗ Δ[1]`, Mathlib's `SSet.Homotopy`) from `η_X ≫ g` to `𝟙 X` and from
`g ≫ η_X` to `𝟙 (Sing |X|)`. -/
theorem realizationUnit_isHomotopyEquivalence (X : SSet.{u}) [X.KanComplex] :
    ∃ g : TopCat.toSSet.obj (SSet.toTop.obj X) ⟶ X,
      Nonempty (SSet.Homotopy (sSetTopAdj.unit.app X ≫ g) (𝟙 X)) ∧
      Nonempty (SSet.Homotopy (g ≫ sSetTopAdj.unit.app X)
        (𝟙 (TopCat.toSSet.obj (SSet.toTop.obj X)))) := by
  sorry

end AutomaticCoherence
