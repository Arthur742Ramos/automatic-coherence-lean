module

public import Mathlib
public import AutomaticCoherence.GeometricSkeletalTwoGroup
public import AutomaticCoherence.NativeNonuniqueThreeCells

@[expose] public section

open HigherLambdaModel.AutomaticCoherence.SkeletalExample
open HigherLambdaModel.Lambda.ExtensionalKan
#print axioms omega_normalized
#print axioms omega_is_cocycle
#print axioms omega_not_coboundary
#print axioms all_gauges_cocycles
#print axioms no_cross_cells
#print axioms skeletalBicategory
#print axioms all_gauge_pentagons
#print axioms all_gauge_triangles
#print axioms skeletalGauge
#print axioms nonzero_associator
#print axioms NonuniqueThreeCells.distinct_path3_same_boundary
