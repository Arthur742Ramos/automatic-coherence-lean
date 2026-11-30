module

public import Mathlib
public import AutomaticCoherence.RealizationUnitPositiveBoundary
public import AutomaticCoherence.RealizationUnitStrictVertex
public import AutomaticCoherence.ParametricNativeTetraClassSingular
public import AutomaticCoherence.SingularKan
public import AutomaticCoherence.NativeTetraClassSingular
public import AutomaticCoherence.OrdinaryPinchedEndpointComparison

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet
open OrdinaryKanMappingPath
universe u

/-- Every native mapping-path boundary square for the actual
realization–singular unit has a strict simplicial lift. -/
theorem realizationUnit_q₁_boundary_lifts (X : SSet.{u}) [SSet.KanComplex X] (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (q₁ (nnSSetTopAdj.unit.app X)) := by
  apply q₁_boundary_lift_of_strict_side_extension
  cases n with
  | zero => exact realizationUnit_strictSideExtensionAt_zero X
  | succ m =>
    exact strict_side_of_geometric_relative_unit X m (X.singularUnit_simplex_class_full m)

/-- For an actual Kan complex the canonical unit from the original
simplicial set to the singular set of its ordinary realization has an
actual simplicial homotopy inverse, in both directions. -/
theorem realizationUnit_ordinary_homotopy_equivalence (X : SSet.{u}) [SSet.KanComplex X] :
    ordinaryHomotopyEquivalence (nnSSetTopAdj.unit.app X) := by
  letI : SSet.KanComplex (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)) :=
    TopCat.singular_kan (SSet.nnToTop.obj X)
  change ordinaryHomotopyEquivalence (K:=X) (L:=TopCat.nnToSSet.obj (SSet.nnToTop.obj X)) (nnSSetTopAdj.unit.app X)
  exact ordinaryHomotopyEquivalence_of_q₁_boundary_lifts (X:=X) (Y:=TopCat.nnToSSet.obj (SSet.nnToTop.obj X)) _ (realizationUnit_q₁_boundary_lifts X)

/-- Independent concrete degree-three test of the adapter: no
all-dimensional approximation theorem is needed for this special case. -/
theorem realizationUnit_q₁_boundary_lift_three (X : SSet.{u}) [SSet.KanComplex X] :
    HasLiftingProperty (SSet.boundary.{u} 3).ι (q₁ (nnSSetTopAdj.unit.app X)) := by
  apply q₁_boundary_lift_of_strict_side_extension
  exact strict_side_of_geometric_relative_unit X 2 X.singularUnit_tetrahedron_class_full

end SSet

namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory SSet.OrdinaryKanMappingPath

/-- Direct §3.3 comparison for the actual realization unit, on the
literal original endpoint pair and its images. The universe-zero
restriction is that of the unchanged native pinched construction. -/
theorem realizationUnit_ordinary_endpoint_fixed_comparison
    (X : SSet.{0}) [SSet.KanComplex X] (a b : X.obj (op (mk 0))) :
    ordinaryHomotopyEquivalence
      ((ordinaryNativeMap (nnSSetTopAdj.unit.app X)).pinched a b).ordinary := by
  let Y := TopCat.nnToSSet.obj (SSet.nnToTop.obj X)
  letI : SSet.KanComplex Y := TopCat.singular_kan (SSet.nnToTop.obj X)
  exact ordinary_endpoint_fixed_comparison (X:=X) (Y:=Y) _
    (SSet.realizationUnit_ordinary_homotopy_equivalence X) a b

end HigherLambdaModel.Lambda.ExtensionalKan
