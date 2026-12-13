module

public import Mathlib
public import AutomaticCoherence.NativeGeometricPi2TorsorTests

@[expose] public section

/-! Axiom audit for the `π₂`-torsor of parallel comparison classes
(`NativeGeometricPi2Torsor.lean`, 76 declarations). Each must depend on at most `propext`,
`Classical.choice` and `Quot.sound`. -/

#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.LoopPi2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.V
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.cancelIso
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.cancelIso'
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.postEquivalence
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.postEquivalence_functor
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.horizontal_right_bijective
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.lunit
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.whiskerEnd
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.whiskerEnd_id
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.whiskerEnd_comp
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.whiskerEnd_bijective
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.whisker_natural
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act_def
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act_eq_whisker_left
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act_one
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act_mul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act_comp_left
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.mulAction
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.asHom_injective
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act_free
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.act_transitive
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.existsUnique_act
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.diff
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.diff_act
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.eq_diff_iff
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.diff_act_self
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.diff_eq_one_iff
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.diff_self
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.diff_trans
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.diff_symm
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.refEquiv
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.refEquiv_apply
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.refEquiv_symm_apply
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.refEquiv_change
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.refEquiv_symm_change
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.uniqueNe
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.genLoopHomeoPath
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.genLoopHomeoPath_const
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.genLoopHomeoPath_symm_refl
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.toLoopPi2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.ofLoopPi2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.loopPi2MulEquiv
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.pi2MulEquiv
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.actPi2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.actPi2_one
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.actPi2_mul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.Pi2Torsor.existsUnique_actPi2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.carrierPi2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackGeomEquiv
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackGeomEquiv_apply
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackGeomEquiv_ofPath2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackSmul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackMulAction
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackGeomEquiv_smul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackSmul_ofPath2_iff
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackSmul_compose
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackSmul_free
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackSmul_pretransitive
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.existsUnique_trackSmul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiff
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiff_smul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.eq_trackDiff_iff
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiff_eq_one_iff
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiff_eq_one_iff_path3
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiff_trans
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackRefEquiv
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackRefEquiv_change
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackPi2MulAction
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackPi2_smul_def
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.existsUnique_trackPi2Smul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiffPi2
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiffPi2_smul
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiffPi2_eq_one_iff_path3
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.KanComplex.trackDiffPi2_trans
