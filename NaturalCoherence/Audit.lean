import NaturalCoherence

/-!
# Axiom audit for the natural-coherence tranche

Every exported result below must depend only on `propext`, `Quot.sound` and
`Classical.choice` (no `sorryAx`, no custom axioms).  Run with
`lake env lean NaturalCoherence/Audit.lean`.
-/

#print axioms NaturalCoherence.ChosenKan.kanComplex
#print axioms NaturalCoherence.free
#print axioms NaturalCoherence.Free.fill_new
#print axioms NaturalCoherence.lift
#print axioms NaturalCoherence.lift_unique
#print axioms NaturalCoherence.homEquiv
#print axioms NaturalCoherence.adjunction
#print axioms NaturalCoherence.unit_anodyne
#print axioms NaturalCoherence.mono_unit
#print axioms NaturalCoherence.NatOp.equiv
#print axioms NaturalCoherence.NatOp.ext_iff_universal
#print axioms NaturalCoherence.uniformBoundaryEquiv
#print axioms NaturalCoherence.naturalFillersEquiv
#print axioms NaturalCoherence.naturalFillersEquiv_map
#print axioms NaturalCoherence.fiberSimplexEquiv
#print axioms NaturalCoherence.fiber_kanComplex
#print axioms NaturalCoherence.fiber_contractible
#print axioms NaturalCoherence.exists_naturalFiller
-- Weak contractibility and the general natural-filler theorem
#print axioms NaturalCoherence.nonempty_edge_of_rlp
#print axioms NaturalCoherence.exists_lift_of_π₀_eq
#print axioms NaturalCoherence.mapπ₀_injective_of_rlp
#print axioms NaturalCoherence.pre_app_rlp_of_anodyne
#print axioms NaturalCoherence.isContractibleKan_free_of_surjective
#print axioms NaturalCoherence.isContractibleKan_free
#print axioms NaturalCoherence.fiber_isContractibleKan
#print axioms NaturalCoherence.fiber_extend
#print axioms NaturalCoherence.nonempty_naturalFillers_zero
#print axioms NaturalCoherence.exists_naturalFiller_of_weaklyContractible
#print axioms NaturalCoherence.exists_naturalFillers_one
-- Obstruction
#print axioms NaturalCoherence.weaklyContractible_of_isContractibleKan_free
#print axioms NaturalCoherence.weaklyContractible_iff_isContractibleKan_free
#print axioms NaturalCoherence.exists_naturalFiller_iff
#print axioms NaturalCoherence.exists_naturalFiller_iff_nonempty
#print axioms NaturalCoherence.forall_exists_naturalFiller_iff
#print axioms NaturalCoherence.exists_boundary_without_naturalFiller
#print axioms NaturalCoherence.not_exists_naturalFiller_twoPointBoundary
#print axioms NaturalCoherence.not_weaklyContractible_boundaryOne
#print axioms NaturalCoherence.weaklyContractible_stdSimplex_zero
-- Strict versus ordinary naturality
#print axioms NaturalCoherence.OrdNatOp.exists_factor
#print axioms NaturalCoherence.OrdNatOp.equiv
#print axioms NaturalCoherence.exists_ordinaryHornFiller_iff
#print axioms NaturalCoherence.horn_two_one_not_retract
#print axioms NaturalCoherence.not_exists_ordinaryFiller_horn_two_one
#print axioms NaturalCoherence.strict_not_ordinary_horn_two_one
-- Examples
#print axioms NaturalCoherence.weaklyContractible_of_contraction
#print axioms NaturalCoherence.weaklyContractible_stdSimplex
#print axioms NaturalCoherence.weaklyContractible_horn_two_one
#print axioms NaturalCoherence.horn_two_one_strict_vs_ordinary
