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
-- Boundary gluing (reusable infrastructure)
#print axioms NaturalCoherence.boundary.IsCompatible.ι_desc
#print axioms NaturalCoherence.boundary.isCompatible_of_hom
-- Spheres in Kan complexes and homotopy classes
#print axioms NaturalCoherence.homotopy_extension
#print axioms NaturalCoherence.freelyNull_stdSimplex
#print axioms NaturalCoherence.extends_iff_freelyNull
#print axioms NaturalCoherence.RelStruct₀.trans_const
#print axioms NaturalCoherence.RelStruct₀.const_of_const
#print axioms NaturalCoherence.subsingleton_homotopyClasses_iff
#print axioms NaturalCoherence.nonempty_edge_of_π₀_eq
#print axioms NaturalCoherence.sphere_extends_iff
#print axioms NaturalCoherence.extends_iff_pointed
#print axioms NaturalCoherence.subsingleton_homotopyClasses_of_π₀_eq
#print axioms NaturalCoherence.forall_extends_iff_relStruct₀
#print axioms NaturalCoherence.forall_extends_iff_subsingleton
#print axioms NaturalCoherence.extends_zero_iff
#print axioms NaturalCoherence.extends_one_iff
#print axioms NaturalCoherence.forall_extends_one_iff
-- Bridge with weak contractibility in the homotopy-group sense
#print axioms NaturalCoherence.isContractibleKan_iff_homotopicallyTrivial
#print axioms NaturalCoherence.weaklyContractible_iff_isContractibleKan_of_anodyne
#print axioms NaturalCoherence.weaklyContractible_iff_homotopicallyTrivial_of_anodyne
#print axioms NaturalCoherence.weaklyContractible_iff_isWeakEquivToPoint
#print axioms NaturalCoherence.IsWeakEquivToPoint.homotopicallyTrivial
-- Natural fillers in a fixed dimension
#print axioms NaturalCoherence.exists_naturalFiller_iff_freelyNull
#print axioms NaturalCoherence.forall_exists_naturalFiller_iff_extends
#print axioms NaturalCoherence.exists_naturalFiller_iff_pointed
#print axioms NaturalCoherence.forall_exists_naturalFiller_iff_homotopyClasses
#print axioms NaturalCoherence.exists_naturalFiller_zero_iff
#print axioms NaturalCoherence.exists_naturalFiller_one_iff
#print axioms NaturalCoherence.forall_exists_naturalFiller_one_iff
#print axioms NaturalCoherence.mapπ₀_unit_bijective
#print axioms NaturalCoherence.exists_naturalFiller_unit_one_iff
#print axioms NaturalCoherence.forall_exists_naturalFiller_one_iff_input
#print axioms NaturalCoherence.forall_exists_naturalFiller_iff_homotopyClasses_unit
-- The circle test
#print axioms NaturalCoherence.Cocycle.glue
#print axioms NaturalCoherence.kanComplex_BZ
#print axioms NaturalCoherence.not_exists_naturalFiller_circleBoundary
#print axioms NaturalCoherence.not_weaklyContractible_circle
#print axioms NaturalCoherence.forall_exists_naturalFiller_circle_three_iff
-- The circle: universal cover and natural fillers in dimension at least 3
#print axioms NaturalCoherence.fibration_of_horn
#print axioms NaturalCoherence.Cover.kanComplex_P
#print axioms NaturalCoherence.Cover.isContractibleKan_P
#print axioms NaturalCoherence.Cover.extends_of_isContractibleKan_P
#print axioms NaturalCoherence.subsingleton_homotopyClasses_BZ
#print axioms NaturalCoherence.isContractibleKan_circleCover
#print axioms NaturalCoherence.circle_extends
#print axioms NaturalCoherence.exists_naturalFiller_circle
#print axioms NaturalCoherence.forall_exists_naturalFiller_circle_three
#print axioms NaturalCoherence.subsingleton_homotopyClasses_circle
#print axioms NaturalCoherence.subsingleton_homotopyClasses_two_circle
-- Bridge to the native Kan interface and natural fixed-recipe tetrahedra
#print axioms NaturalCoherence.ChosenKan.toNKan
#print axioms NaturalCoherence.ChosenKan.Hom.toN
#print axioms NaturalCoherence.NKan.Hom.symmPath2_map
#print axioms NaturalCoherence.NKan.Hom.associatorPath2_map
#print axioms NaturalCoherence.NKan.Hom.whiskerRightPath2_map
#print axioms NaturalCoherence.NKan.Hom.whiskerLeftPath2_map
#print axioms NaturalCoherence.NKan.Hom.whiskerLeftWhiskerRightMidPath2_map
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerRightFrontPath2_map
#print axioms NaturalCoherence.NKan.Hom.mixedTet
#print axioms NaturalCoherence.NKan.Hom.pentagonPath3
#print axioms NaturalCoherence.ChosenKan.mixedFiller
#print axioms NaturalCoherence.ChosenKan.mixedFiller_strict
#print axioms NaturalCoherence.ChosenKan.mixedBoundary_naturalFiller
#print axioms NaturalCoherence.ChosenKan.pentagonFiller
#print axioms NaturalCoherence.ChosenKan.pentagonFiller_strict
#print axioms NaturalCoherence.ChosenKan.pentagonBoundary_naturalFiller
-- Representing shapes, glued prescribed boundaries, natural tetrahedra at arbitrary data
#print axioms NaturalCoherence.weaklyContractible_of_anodyne
#print axioms NaturalCoherence.anodyne_δ_zero_one
#print axioms NaturalCoherence.anodyne_δ_zero_two
#print axioms NaturalCoherence.Shape.glueEdge.weaklyContractible
#print axioms NaturalCoherence.Shape.Pinched.weaklyContractible
#print axioms NaturalCoherence.Shape.Pinched.incidence
#print axioms NaturalCoherence.Shape.Mixed.weaklyContractible
#print axioms NaturalCoherence.Shape.Mixed.equiv
#print axioms NaturalCoherence.Shape.Spine.weaklyContractible
#print axioms NaturalCoherence.Shape.Spine.equiv
#print axioms NaturalCoherence.Shape.Spine.toStdSimplex
#print axioms NaturalCoherence.ChosenKan.tetBoundary
#print axioms NaturalCoherence.ChosenKan.ι_tetBoundary
#print axioms NaturalCoherence.ChosenKan.boundary_eq_tetBoundary_iff
#print axioms NaturalCoherence.ChosenKan.nonempty_tetrahedron_iff
#print axioms NaturalCoherence.ChosenKan.tetBoundary_comp
#print axioms NaturalCoherence.ChosenKan.MixedData.ext
#print axioms NaturalCoherence.ChosenKan.PentagonData.ext
#print axioms NaturalCoherence.ChosenKan.mixedEquiv
#print axioms NaturalCoherence.ChosenKan.spineEquiv
#print axioms NaturalCoherence.ChosenKan.mixedUniv_map
#print axioms NaturalCoherence.ChosenKan.spineUniv_map
#print axioms NaturalCoherence.ChosenKan.MixedData.boundary_map
#print axioms NaturalCoherence.ChosenKan.PentagonData.boundary_map
#print axioms NaturalCoherence.ChosenKan.mixedGlued_eval
#print axioms NaturalCoherence.ChosenKan.pentagonGlued_eval
#print axioms NaturalCoherence.ChosenKan.mixedGlued_eq_mixedBoundary
#print axioms NaturalCoherence.ChosenKan.pentagonGlued_eq_pentagonBoundary
#print axioms NaturalCoherence.ChosenKan.exists_naturalFiller_mixedGlued
#print axioms NaturalCoherence.ChosenKan.exists_naturalFiller_pentagonGlued
#print axioms NaturalCoherence.ChosenKan.isNaturalFiller_mixedWitnessOp
#print axioms NaturalCoherence.ChosenKan.isNaturalFiller_pentagonWitnessOp
#print axioms NaturalCoherence.ChosenKan.mixedTetOf
#print axioms NaturalCoherence.ChosenKan.mixedTetOf_strict
#print axioms NaturalCoherence.ChosenKan.pentagonCellOf
#print axioms NaturalCoherence.ChosenKan.pentagonCellOf_strict
#print axioms NaturalCoherence.ChosenKan.mixed_natural_tetrahedra
#print axioms NaturalCoherence.ChosenKan.pentagon_natural_cells
#print axioms NaturalCoherence.ChosenKan.mixedTetOf_witness
#print axioms NaturalCoherence.ChosenKan.pentagonCellOf_witness
-- Composition, inverse and transport of tracks; the track criterion
#print axioms NaturalCoherence.NKan.Hom.transPath2_simplex_map
#print axioms NaturalCoherence.NKan.Hom.invPath_simplex_map
#print axioms NaturalCoherence.NKan.Hom.rightInverseTriangle_simplex_map
#print axioms NaturalCoherence.NKan.Hom.coinvPath_simplex_map
#print axioms NaturalCoherence.NKan.Hom.path3
#print axioms NaturalCoherence.NKan.Hom.vmap
#print axioms NaturalCoherence.NKan.Hom.vmap_identity
#print axioms NaturalCoherence.NKan.Hom.vmap_compose
#print axioms NaturalCoherence.NKan.Hom.vmap_inverse
#print axioms NaturalCoherence.NKan.transportTrack_ofPath2
#print axioms NaturalCoherence.TrackCriterion.transportTetrahedron
#print axioms NaturalCoherence.TrackCriterion.nonempty_tetrahedron_iff_path3
#print axioms NaturalCoherence.TrackCriterion.nonempty_tetrahedron_iff_track
#print axioms NaturalCoherence.ChosenKan.MixedData.track_criterion
#print axioms NaturalCoherence.ChosenKan.MixedData.vmap_track
#print axioms NaturalCoherence.ChosenKan.MixedData.track_criterion_map
#print axioms NaturalCoherence.ChosenKan.PentagonData.front_track
#print axioms NaturalCoherence.ChosenKan.PentagonData.track_criterion
#print axioms NaturalCoherence.ChosenKan.PentagonData.vmap_front_track
#print axioms NaturalCoherence.NKan.transportTrack
#print axioms NaturalCoherence.NKan.transportTrack_injective
#print axioms NaturalCoherence.NKan.Hom.path2_trans
#print axioms NaturalCoherence.NKan.Hom.path2_symm
#print axioms NaturalCoherence.ChosenKan.MixedData.equivSimplices
#print axioms NaturalCoherence.ChosenKan.PentagonData.equivSimplices
#print axioms NaturalCoherence.ChosenKan.tetOfBoundary
#print axioms NaturalCoherence.ChosenKan.MixedData.boundary_face0
#print axioms NaturalCoherence.ChosenKan.MixedData.boundary_face1
#print axioms NaturalCoherence.ChosenKan.MixedData.boundary_face2
#print axioms NaturalCoherence.ChosenKan.MixedData.boundary_face3
#print axioms NaturalCoherence.ChosenKan.PentagonData.boundary_face0
#print axioms NaturalCoherence.ChosenKan.PentagonData.boundary_face1
#print axioms NaturalCoherence.ChosenKan.PentagonData.boundary_face2
#print axioms NaturalCoherence.ChosenKan.PentagonData.boundary_face3
#print axioms NaturalCoherence.ChosenKan.MixedData.nonempty_tet_iff
#print axioms NaturalCoherence.TrackCriterion.outerHorn
#print axioms NaturalCoherence.TrackCriterion.hornTrack
#print axioms NaturalCoherence.TrackCriterion.hornTetrahedron
#print axioms NaturalCoherence.TrackCriterion.nonempty_tetrahedron_iff_hornTrack
#print axioms NaturalCoherence.ChosenKan.MixedData.hornTrack_eq
#print axioms NaturalCoherence.ChosenKan.PentagonData.hornTrack_eq
