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
