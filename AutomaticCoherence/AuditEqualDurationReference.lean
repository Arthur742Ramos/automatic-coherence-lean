module

public import Mathlib
public import AutomaticCoherence.EqualDurationTreeWarp

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
#print axioms TimedPath.append
#print axioms TimedPath.append_assoc_eval
#print axioms timedTree
#print axioms route_timed_eval
#print axioms route_reference_path
#print axioms warpClock
#print axioms warp_evaluates
#print axioms warp_reparam
#print axioms referenceTrack
