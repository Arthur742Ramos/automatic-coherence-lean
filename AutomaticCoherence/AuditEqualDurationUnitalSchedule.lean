module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalSchedule

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
#print axioms clock_monotone
#print axioms lambdaClock
#print axioms lambda_monotone
#print axioms lambda_evaluates
#print axioms empty_path_constant
#print axioms empty_reference_constant
#print axioms reference_formula
