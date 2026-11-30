module

public import Mathlib
public import AutomaticCoherence.NativeOrdinaryComparisonFactor

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory SSet.OrdinaryKanMappingPath

/-- Exact endpoint-fixed comparison for arbitrary ordinary Kan
simplicial sets: use the unchanged original native left-pinching
operation on their literal native degree views. -/
theorem ordinary_endpoint_fixed_comparison {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X⟶Y) (hf : ordinaryHomotopyEquivalence f)
    (a b : X.obj (op (mk 0))) :
    ordinaryHomotopyEquivalence ((ordinaryNativeMap f).pinched a b).ordinary := by
  let i := ordinaryNativeMap (constantSection f)
  let p₀ := ordinaryNativeMap (q₀ f)
  let p₁ := ordinaryNativeMap (q₁ f)
  have c₀ : p₀.comp i=NativeSimplicialMap.id _ := by
    dsimp [p₀,i]
    rw [←ordinaryNativeMap_comp,constantSection_q₀,ordinaryNativeMap_id]
  have c₁ : p₁.comp i=ordinaryNativeMap f := by
    dsimp [p₁,i]
    rw [←ordinaryNativeMap_comp,constantSection_q₁]
  exact (ordinaryNativeMap f).pinched_homotopy_equivalence_of_factor i p₀ p₁ c₀ c₁
    (ordinaryNative_boundary_lifts (q₀ f) (q₀_boundary_lifts f))
    (ordinaryNative_boundary_lifts (q₁ f) (q₁_boundary_lifts f hf)) a b

end HigherLambdaModel.Lambda.ExtensionalKan
