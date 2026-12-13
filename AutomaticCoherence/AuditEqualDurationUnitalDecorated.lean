module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalDecoratedTests

@[expose] public section

open HigherLambdaModel.Lambda.ExtensionalKan
open HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
#print axioms ConstructorEquations.path3_iff_class
#print axioms ConstructorEquations.identity
#print axioms ConstructorEquations.vertical
#print axioms ConstructorEquations.inverse
#print axioms ConstructorEquations.inverse_cancel_left_path3
#print axioms ConstructorEquations.inverse_cancel_right_path3
#print axioms ConstructorEquations.comparison
#print axioms ConstructorEquations.comparison_self
#print axioms ConstructorEquations.comparison_trans
#print axioms ConstructorEquations.comparison_swap
#print axioms ConstructorEquations.comparison_trans_path3
#print axioms ConstructorEquations.whiskerLeft
#print axioms ConstructorEquations.whiskerRight
#print axioms ConstructorEquations.associator
#print axioms ConstructorEquations.leftUnitor
#print axioms ConstructorEquations.rightUnitor
#print axioms ConstructorEquations.whiskerLeft_identity
#print axioms ConstructorEquations.whiskerRight_identity
#print axioms ConstructorEquations.whiskerLeft_vertical
#print axioms ConstructorEquations.whiskerRight_vertical
#print axioms ConstructorEquations.interchange_path3
#print axioms moveAction
#print axioms uniform_comp_action
#print axioms uniform_id_action
#print axioms decorated_transport
#print axioms decorated_normal_form
#print axioms decorated_classification
#print axioms decorated_single_leaf_track
#print axioms decorated_single_leaf_path3
#print axioms empty_word_coherent
#print axioms unit_ne_degenerate_leaf
#print axioms structural_insensitive
#print axioms decorated_pentagon
#print axioms decorated_triangle
#print axioms decorated_interchange
#print axioms decorated_leaves_comp
#print axioms decorated_leaves_id
#print axioms Tests.interleaved_path3
#print axioms Tests.loop_comparison
#print axioms Tests.loop_no_path3
