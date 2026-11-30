module

public import Mathlib
public import AutomaticCoherence.NativeHornFiltrationRLP
public import AutomaticCoherence.MixedPrismMappingLift

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism MixedPrism
universe u

theorem q₁_lifts_mixed_prism {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (d : Nat) (i : Fin (d+2)) :
    HasLiftingProperty (inclusionOfLE (mixedPrism_filtration.{u} d i).le) (q₁ f) :=
  (mixedPrism_filtration d i).rlp (q₁ f) (q₁_horn_lifts f)

theorem q₁_lifts_one_sided_prism {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (n : Nat) :
    HasLiftingProperty (inclusionOfLE (finitePrism_filtration.{u} n).le) (q₁ f) :=
  (finitePrism_filtration n).rlp (q₁ f) (q₁_horn_lifts f)

end SSet.OrdinaryKanMappingPath
