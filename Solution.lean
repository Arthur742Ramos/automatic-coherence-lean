module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import AutomaticCoherence.MainTheorem

/-!
# Solution

Proves the statement of `Challenge.lean` from `AutomaticCoherence.MainTheorem`.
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
        (𝟙 (TopCat.toSSet.obj (SSet.toTop.obj X)))) :=
  MainTheorem.realizationUnit_isHomotopyEquivalence X

end AutomaticCoherence
