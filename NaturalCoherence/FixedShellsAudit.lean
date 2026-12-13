import NaturalCoherence.GNerveGauge
import NaturalCoherence.AppendixATracks

/-!
# Axiom audit for STATUS sections 17-20 and 22 (fixed shells, native pentagon, gauge, Appendix A)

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

/-- info: 'NaturalCoherence.NKan.Hom.path_simplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.path_simplex

/-- info: 'NaturalCoherence.NKan.Hom.obj_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.obj_eq

/-- info: 'NaturalCoherence.NKan.Hom.transFillerTetrahedron_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.transFillerTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.whiskerLeftTetrahedron_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.whiskerLeftTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.tetrahedronReplaceFace1_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.tetrahedronReplaceFace1_map

/-- info: 'NaturalCoherence.NKan.Hom.tetrahedronComparisonTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.tetrahedronComparisonTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.tetrahedronFace0Path3_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.tetrahedronFace0Path3_map

/-- info: 'NaturalCoherence.NKan.Hom.tetrahedronFace2Path3_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.tetrahedronFace2Path3_map

/-- info: 'NaturalCoherence.NKan.Hom.tetrahedronFace3Path3_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.tetrahedronFace3Path3_map

/-- info: 'NaturalCoherence.NKan.Hom.associatorTetrahedron_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.associatorTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.whiskerRightTetrahedron_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.whiskerRightTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.whiskerLeftCompTriangleFillerTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.whiskerLeftCompTriangleFillerTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRightBackFillerTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRightBackFillerTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonInnerBackFillerTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerBackFillerTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBackComparisonTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBackComparisonTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonFrontComparisonTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonFrontComparisonTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonFrontBridgeTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonFrontBridgeTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonStep1BoundaryCoreTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonStep1BoundaryCoreTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonStep12BoundaryCoreTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonStep12BoundaryCoreTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonStep123BoundaryCoreTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonStep123BoundaryCoreTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRightBoundaryCoreTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRightBoundaryCoreTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRHSRawSimplex_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRHSRawSimplex_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRHSRawPath2_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRHSRawPath2_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRHSRawTetrahedron_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRHSRawTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonInnerRightReflCandidateTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerRightReflCandidateTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonInnerBackComparisonTetrahedron_mapPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerBackComparisonTetrahedron_mapPath

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRawBigComparisonTetrahedron_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRawBigComparisonTetrahedron_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRawLeftComparisonPath3_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRawLeftComparisonPath3_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonRawAlternativePath3_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonRawAlternativePath3_map

/-- info: 'NaturalCoherence.NKan.Hom.BackContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.BackContract

/-- info: 'NaturalCoherence.NKan.Hom.PentagonCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.PentagonCell

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBackNormalizationTetrahedronFromBackContract_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBackNormalizationTetrahedronFromBackContract_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBoundaryTetrahedronFromMiddleComparison_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBoundaryTetrahedronFromMiddleComparison_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonPath3OfBackComparisonReflPath3_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonPath3OfBackComparisonReflPath3_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBackComparisonFromLoopContraction_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBackComparisonFromLoopContraction_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonInnerRightFrontReflPath3OfBackPath3_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerRightFrontReflPath3OfBackPath3_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonBackComparisonReflPath3OfPentagonPath3_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonBackComparisonReflPath3OfPentagonPath3_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonInnerRightFrontReflPath3OfPentagonPath3_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonInnerRightFrontReflPath3OfPentagonPath3_map

/-- info: 'NaturalCoherence.NKan.Hom.pentagonWitnessExplicit_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.pentagonWitnessExplicit_map

/-- info: 'NaturalCoherence.NKan.Hom.frontSeedFS2Explicit_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.frontSeedFS2Explicit_map

/-- info: 'NaturalCoherence.GA.fst_eq_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GA.fst_eq_of_face

/-- info: 'NaturalCoherence.GA.snd_eq_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GA.snd_eq_of_face

/-- info: 'NaturalCoherence.exists_fin_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.exists_fin_avoid

/-- info: 'NaturalCoherence.GA.eq_of_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GA.eq_of_faces

/-- info: 'NaturalCoherence.GAKan.eq_of_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.eq_of_faces

/-- info: 'NaturalCoherence.GAKan.fill_eq_of_isFiller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.fill_eq_of_isFiller

/-- info: 'NaturalCoherence.GAKan.path3_simplex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.path3_simplex_eq

/-- info: 'NaturalCoherence.GAKan.lab_leftUnitorPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.lab_leftUnitorPath2

/-- info: 'NaturalCoherence.GAKan.lab_rightUnitorPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.lab_rightUnitorPath2

/-- info: 'NaturalCoherence.GAKan.triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.triangle

/-- info: 'NaturalCoherence.GAKan.eqPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.eqPath2

/-- info: 'NaturalCoherence.GAKan.lab_eqPath2_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.lab_eqPath2_def

/-- info: 'NaturalCoherence.GAKan.compPath_reflPath_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.compPath_reflPath_left

/-- info: 'NaturalCoherence.GAKan.compPath_reflPath_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.compPath_reflPath_right

/-- info: 'NaturalCoherence.GAKan.leftUnitor_trivial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.leftUnitor_trivial_iff

/-- info: 'NaturalCoherence.GAKan.rightUnitor_trivial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.rightUnitor_trivial_iff

/-- info: 'NaturalCoherence.GAKan.canonicalPentagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.canonicalPentagon

/-- info: 'NaturalCoherence.GAKan.canonicalPentagon_eq_path3OfLab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.canonicalPentagon_eq_path3OfLab

/-- info: 'NaturalCoherence.GaugeCochain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.GaugeCochain

/-- info: 'NaturalCoherence.GaugeCochain.neg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.GaugeCochain.neg

/-- info: 'NaturalCoherence.GaugeCochain.delta' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.GaugeCochain.delta

/-- info: 'NaturalCoherence.gaugeCochain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.gaugeCochain

/-- info: 'NaturalCoherence.coboundary_gaugeCochain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.coboundary_gaugeCochain

/-- info: 'NaturalCoherence.Cocycle1G.C.swap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.Cocycle1G.C.swap

/-- info: 'NaturalCoherence.gaugeTerm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.gaugeTerm

/-- info: 'NaturalCoherence.gaugeLabel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.gaugeLabel

/-- info: 'NaturalCoherence.gaugeSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.gaugeSimplex

/-- info: 'NaturalCoherence.gaugeHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.gaugeHom

/-- info: 'NaturalCoherence.gaugeSimplex_gaugeSimplex_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.gaugeSimplex_gaugeSimplex_neg

/-- info: 'NaturalCoherence.gaugeIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.gaugeIso

/-- info: 'NaturalCoherence.GAKan.gmap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gmap

/-- info: 'NaturalCoherence.GAKan.gmap_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gmap_face

/-- info: 'NaturalCoherence.GAKan.gmap_degen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gmap_degen

/-- info: 'NaturalCoherence.GAKan.gmap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gmap_one

/-- info: 'NaturalCoherence.GAKan.gmap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gmap_zero

/-- info: 'NaturalCoherence.GAKan.tObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.tObj

/-- info: 'NaturalCoherence.GAKan.tPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.tPath

/-- info: 'NaturalCoherence.GAKan.gv_tPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gv_tPath

/-- info: 'NaturalCoherence.GAKan.lab_gmap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.lab_gmap

/-- info: 'NaturalCoherence.GAKan.gauge_compSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_compSimplex

/-- info: 'NaturalCoherence.GAKan.gaugeHorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gaugeHorn

/-- info: 'NaturalCoherence.GAKan.gauge_fill_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_fill_inner

/-- info: 'NaturalCoherence.GAKan.gauge_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_fill

/-- info: 'NaturalCoherence.GAKan.gaugePath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gaugePath2

/-- info: 'NaturalCoherence.GAKan.lab_gaugePath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.lab_gaugePath2

/-- info: 'NaturalCoherence.GAKan.nonempty_path3_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.nonempty_path3_gauge_iff

/-- info: 'NaturalCoherence.GAKan.gmap_path2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gmap_path2_eq

/-- info: 'NaturalCoherence.GAKan.gmap_path3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gmap_path3_eq

/-- info: 'NaturalCoherence.GAKan.gauge_associatorPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_associatorPath2

/-- info: 'NaturalCoherence.GAKan.gauge_leftUnitorPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_leftUnitorPath2

/-- info: 'NaturalCoherence.GAKan.gauge_rightUnitorPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_rightUnitorPath2

/-- info: 'NaturalCoherence.GAKan.lab_pentagonLong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.lab_pentagonLong

/-- info: 'NaturalCoherence.GAKan.lab_pentagonShort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.lab_pentagonShort

/-- info: 'NaturalCoherence.GAKan.gauge_pentagonLong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_pentagonLong

/-- info: 'NaturalCoherence.GAKan.gauge_pentagonShort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_pentagonShort

/-- info: 'NaturalCoherence.GAKan.gauge_canonicalPentagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.GAKan.gauge_canonicalPentagon

/-! ### Section 22: Appendix A track calculation (`AppendixATracks.lean`) -/

/-- info: 'NaturalCoherence.AppendixA.whiskerLeft_injective_of_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.whiskerLeft_injective_of_reversal

/-- info: 'NaturalCoherence.AppendixA.backTracks_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.backTracks_agree

/-- info: 'NaturalCoherence.AppendixA.front_eq_id_of_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.front_eq_id_of_cancellation

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.warpClass_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.warpClass_unique

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.toId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.toId

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.toBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.toBase

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transport

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.warpTrack_eq_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.warpTrack_eq_transport

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.warpTrack_eq_transport'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.warpTrack_eq_transport'

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transport_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transport_self

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transport_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transport_trans

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.defect

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.defect_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.defect_eq_id

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.defect_of_warpTracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.defect_of_warpTracks

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.defect_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.defect_cocycle

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.splitConcat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.splitConcat

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.splitTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.splitTransport

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.splitTransport_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.splitTransport_trans

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.splitConcat_toBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.splitConcat_toBase

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.assocWarp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.assocWarp

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transAssoc_eq_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transAssoc_eq_transport

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transReflWarp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transReflWarp

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transRefl_eq_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transRefl_eq_transport

/-- info: 'NaturalCoherence.AppendixA.horizontal_left_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.horizontal_left_injective

/-- info: 'NaturalCoherence.AppendixA.tetClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.tetClasses

/-- info: 'NaturalCoherence.AppendixA.tri_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.tri_isIso

/-- info: 'NaturalCoherence.AppendixA.whiskerRightTriangle_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.whiskerRightTriangle_class

/-- info: 'NaturalCoherence.AppendixA.assocTriangle_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.assocTriangle_class

/-- info: 'NaturalCoherence.AppendixA.whiskerLeftCompTriangle_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.whiskerLeftCompTriangle_class

/-- info: 'NaturalCoherence.AppendixA.rightBack_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.rightBack_class

/-- info: 'NaturalCoherence.AppendixA.innerBack_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.innerBack_class

/-- info: 'NaturalCoherence.AppendixA.realized_innerBack_eq_rightBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.realized_innerBack_eq_rightBack

/-- info: 'NaturalCoherence.AppendixA.realized_innerBack_eq_whisker_front' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.realized_innerBack_eq_whisker_front

/-- info: 'NaturalCoherence.AppendixA.realized_front_class_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.realized_front_class_eq_id

/-- info: 'NaturalCoherence.AppendixA.innerRightFront_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.innerRightFront_refl

/-- info: 'NaturalCoherence.AppendixA.backComparison_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.backComparison_refl

/-- info: 'NaturalCoherence.AppendixA.pentagon_path3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.pentagon_path3
