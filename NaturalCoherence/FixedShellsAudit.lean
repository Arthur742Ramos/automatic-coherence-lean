import NaturalCoherence.FixedShellsLast

/-!
# Axiom audit for the fixed-shell and fixed-pentagon tranche

Every `#print axioms` below is checked with `#guard_msgs`: this file fails to elaborate if a
listed declaration acquires `sorryAx` or any axiom beyond the recorded subset of `propext`,
`Classical.choice` and `Quot.sound`. Run with `lake env lean NaturalCoherence/FixedShellsAudit.lean`.

Note: `Classical.choice` in the list comes from the proofs (e.g. `simp`, `omega`, `split_ifs`),
as for the existing repository recipes; it does not by itself indicate a data-level choice.
-/

/-- info: 'NaturalCoherence.NKan.Shell.ofSimplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.ofSimplex

/-- info: 'NaturalCoherence.NKan.Shell.isFiller_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.isFiller_iff

/-- info: 'NaturalCoherence.NKan.Shell.facet_parallel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.facet_parallel

/-- info: 'NaturalCoherence.NKan.Shell.horn' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.horn

/-- info: 'NaturalCoherence.NKan.Shell.withDefault' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.withDefault

/-- info: 'NaturalCoherence.NKan.isTrack_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.isTrack_zero_iff

/-- info: 'NaturalCoherence.NKan.Path2.isTrack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Path2.isTrack

/-- info: 'NaturalCoherence.NKan.Shell.hornFiller_facet' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.hornFiller_facet

/-- info: 'NaturalCoherence.NKan.Shell.output_parallel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.output_parallel

/-- info: 'NaturalCoherence.NKan.Shell.trackHorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.trackHorn

/-- info: 'NaturalCoherence.NKan.Shell.fillerOfTrack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillerOfTrack

/-- info: 'NaturalCoherence.NKan.Shell.fillerOfTrack_isFiller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillerOfTrack_isFiller

/-- info: 'NaturalCoherence.NKan.Shell.exists_track_of_isFiller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.exists_track_of_isFiller

/-- info: 'NaturalCoherence.NKan.Shell.fillable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillable_iff

/-- info: 'NaturalCoherence.NKan.Shell.nonempty_track_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.nonempty_track_iff

/-- info: 'NaturalCoherence.NKan.Shell.exists_track_ofSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.exists_track_ofSimplex

/-- info: 'NaturalCoherence.NKan.Shell.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.map

/-- info: 'NaturalCoherence.NKan.Shell.map_ofSimplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.map_ofSimplex

/-- info: 'NaturalCoherence.NKan.Shell.IsFiller.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.IsFiller.map

/-- info: 'NaturalCoherence.NKan.Shell.horn_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.horn_map

/-- info: 'NaturalCoherence.NKan.Shell.output_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.output_map

/-- info: 'NaturalCoherence.NKan.Shell.IsTrack.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.IsTrack.map

/-- info: 'NaturalCoherence.NKan.Shell.isTrack_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.isTrack_map

/-- info: 'NaturalCoherence.NKan.Shell.trackHorn_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.trackHorn_map

/-- info: 'NaturalCoherence.NKan.Shell.fillerOfTrack_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillerOfTrack_map

/-- info: 'NaturalCoherence.NKan.lastPrism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.lastPrism

/-- info: 'NaturalCoherence.NKan.lastPrism_face_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.lastPrism_face_x

/-- info: 'NaturalCoherence.NKan.lastPrism_face_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.lastPrism_face_y

/-- info: 'NaturalCoherence.NKan.lastPrism_face_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.lastPrism_face_lt

/-- info: 'NaturalCoherence.NKan.missingComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.missingComparison

/-- info: 'NaturalCoherence.NKan.missingComparison_face_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.missingComparison_face_x

/-- info: 'NaturalCoherence.NKan.missingComparison_face_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.missingComparison_face_y

/-- info: 'NaturalCoherence.NKan.missingComparison_face_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.missingComparison_face_lt

/-- info: 'NaturalCoherence.NKan.pentagonBackExplicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonBackExplicit

/-- info: 'NaturalCoherence.NKan.pentagonBackContractExplicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonBackContractExplicit

/-- info: 'NaturalCoherence.NKan.pentagonWitnessExplicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonWitnessExplicit

/-- info: 'NaturalCoherence.NKan.frontSeedFS2Explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.frontSeedFS2Explicit

/-- info: 'NaturalCoherence.NKan.pentagonWitness_native_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonWitness_native_eq

/-- info: 'NaturalCoherence.NKan.fixedRecipe_explicitWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.fixedRecipe_explicitWitnesses

/-- info: 'NaturalCoherence.NKan.fillFour_eq_fill_horn' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.fillFour_eq_fill_horn

/-- info: 'NaturalCoherence.NKan.Shell.output_congr' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.output_congr

/-- info: 'NaturalCoherence.NKan.pentagonTransportFirst_eq_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonTransportFirst_eq_output

/-- info: 'NaturalCoherence.NKan.pentagonFirstShell_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonFirstShell_facet

/-- info: 'NaturalCoherence.NKan.pentagonTransportFirst_eq_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonTransportFirst_eq_face

/-- info: 'NaturalCoherence.NKan.pentagonFirst_fillable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.pentagonFirst_fillable_iff

/-- info: 'NaturalCoherence.NKan.Hom.lastPrism_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.lastPrism_map

/-- info: 'NaturalCoherence.NKan.Hom.missingComparison_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.missingComparison_map

/-- info: 'NaturalCoherence.NKan.Hom.symmTetrahedron_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.symmTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.reflTriangleTetrahedron_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.reflTriangleTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.triangleComparisonTetrahedron_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.triangleComparisonTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.triangleComparisonInverseExact_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.triangleComparisonInverseExact_map

/-- info: 'NaturalCoherence.NKan.Hom.duplicatedMiddle_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.duplicatedMiddle_map

/-- info: 'NaturalCoherence.NKan.Hom.assocTriangleFillerTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.assocTriangleFillerTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.whiskerRightTriangleFillerTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.whiskerRightTriangleFillerTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.whiskerLeftCompTriangleExact_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.whiskerLeftCompTriangleExact_map

/-- info: 'NaturalCoherence.NKan.Hom.whiskerLeftCompTriangleFillerTetrahedronExact_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.whiskerLeftCompTriangleFillerTetrahedronExact_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRightBackFillerTetrahedronExact_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRightBackFillerTetrahedronExact_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonInnerBackFillerTetrahedronExact_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerBackFillerTetrahedronExact_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonTransportFirst_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonTransportFirst_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonTransportSecond_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonTransportSecond_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBackSimplex_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBackSimplex_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBackExplicit_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBackExplicit_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonInnerBackComparisonTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerBackComparisonTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.tetrahedronPath3_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.tetrahedronPath3_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBackContractExplicit_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBackContractExplicit_map

/-- info: 'NaturalCoherence.NKan.Shell.fillerOfFirstTrack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillerOfFirstTrack

/-- info: 'NaturalCoherence.NKan.Shell.fillerOfFirstTrack_isFiller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillerOfFirstTrack_isFiller

/-- info: 'NaturalCoherence.NKan.Shell.firstTrackOfFiller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.firstTrackOfFiller

/-- info: 'NaturalCoherence.NKan.Shell.firstTrackOfFiller_isFirstTrack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.firstTrackOfFiller_isFirstTrack

/-- info: 'NaturalCoherence.NKan.Shell.fillable_iff_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillable_iff_last

/-- info: 'NaturalCoherence.NKan.Shell.fillable_iff_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillable_iff_any

/-- info: 'NaturalCoherence.NKan.Shell.IsFirstTrack.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.IsFirstTrack.map

/-- info: 'NaturalCoherence.NKan.Shell.isFirstTrack_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.isFirstTrack_map

/-- info: 'NaturalCoherence.NKan.Shell.fillerOfFirstTrack_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.fillerOfFirstTrack_map

/-- info: 'NaturalCoherence.NKan.Shell.firstTrackOfFiller_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Shell.firstTrackOfFiller_map

/-- info: 'NaturalCoherence.NKan.EdgeShell.fillerOfTrack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.EdgeShell.fillerOfTrack

/-- info: 'NaturalCoherence.NKan.EdgeShell.fillerOfTrack_isFiller' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.EdgeShell.fillerOfTrack_isFiller

/-- info: 'NaturalCoherence.NKan.EdgeShell.exists_track_of_isFiller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.EdgeShell.exists_track_of_isFiller

/-- info: 'NaturalCoherence.NKan.EdgeShell.fillable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.EdgeShell.fillable_iff

/-- info: 'NaturalCoherence.NKan.EdgeShell.fillable_iff_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.EdgeShell.fillable_iff_last

/-- info: 'NaturalCoherence.NKan.EdgeShell.output_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.EdgeShell.output_map

/-- info: 'NaturalCoherence.NKan.EdgeShell.fillerOfTrack_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.EdgeShell.fillerOfTrack_map
