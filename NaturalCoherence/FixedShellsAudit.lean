import NaturalCoherence.LambdaRouteWeights
import NaturalCoherence.FaithfulWhisker
import NaturalCoherence.CoinverseNaturality
import NaturalCoherence.BareOrdinary
import NaturalCoherence.CircleGroup
import NaturalCoherence.SpineMono
import NaturalCoherence.NativeDecoratedExample
import NaturalCoherence.DecoratedSmallObject
import NaturalCoherence.AppendixATracks
import NaturalCoherence.AppendixAWordPentagon
import NaturalCoherence.DecoratedFree
import NaturalCoherence.NativeDecoratedFree
import NaturalCoherence.FreePointComparison
import NaturalCoherence.NaturalLoopComparison

/-!
# Axiom audit for STATUS sections 17-27, 29, 30, 32, 33, 35 and 38 (fixed shells, native pentagon, gauge, route weights, faithful whiskering, coinverse recipes, bare ordinary naturality, loop composition, spine embedding, decorated horns, Appendix A, Appendix A word pentagon, free decorated chosen Kan complex, its native universal property, the universal comparison class on `Δ[0]`, natural pointed loops and their comparison coherence)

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

/-- info: 'NaturalCoherence.LambdaKan.classicalChoice_eq_zero_of_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.classicalChoice_eq_zero_of_subsingleton

/-- info: 'NaturalCoherence.LambdaKan.KA2c_compSimplex_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.KA2c_compSimplex_val

/-- info: 'NaturalCoherence.LambdaKan.routeWeight' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.routeWeight

/-- info: 'NaturalCoherence.LambdaKan.routeWeight_concat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.routeWeight_concat

/-- info: 'NaturalCoherence.LambdaKan.lengthWeight' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.lengthWeight

/-- info: 'NaturalCoherence.LambdaKan.signedLength' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.signedLength

/-- info: 'NaturalCoherence.LambdaKan.routeWeight_lengthWeight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.routeWeight_lengthWeight

/-- info: 'NaturalCoherence.LambdaKan.gaVtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.gaVtx

/-- info: 'NaturalCoherence.LambdaKan.gaEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.gaEdge

/-- info: 'NaturalCoherence.LambdaKan.gv_gaEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.gv_gaEdge

/-- info: 'NaturalCoherence.LambdaKan.WKan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.WKan

/-- info: 'NaturalCoherence.LambdaKan.wVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.wVertex

/-- info: 'NaturalCoherence.LambdaKan.wVertexEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.wVertexEquiv

/-- info: 'NaturalCoherence.LambdaKan.wVertex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.wVertex_eq

/-- info: 'NaturalCoherence.LambdaKan.fibrePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.fibrePath

/-- info: 'NaturalCoherence.LambdaKan.fibrePath_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.fibrePath_refl

/-- info: 'NaturalCoherence.LambdaKan.fibrePath_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.fibrePath_concat

/-- info: 'NaturalCoherence.LambdaKan.routePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.routePath

/-- info: 'NaturalCoherence.LambdaKan.nonempty_path2_routePath_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.nonempty_path2_routePath_iff

/-- info: 'NaturalCoherence.LambdaKan.diffPos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.diffPos

/-- info: 'NaturalCoherence.LambdaKan.posWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.posWord

/-- info: 'NaturalCoherence.LambdaKan.redexWeight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.redexWeight

/-- info: 'NaturalCoherence.LambdaKan.Diamond.redexWeight_s₁' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.redexWeight_s₁

/-- info: 'NaturalCoherence.LambdaKan.Diamond.redexWeight_t₁' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.redexWeight_t₁

/-- info: 'NaturalCoherence.LambdaKan.Diamond.redexWeight_s₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.redexWeight_s₂

/-- info: 'NaturalCoherence.LambdaKan.Diamond.redexWeight_t₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.redexWeight_t₂

/-- info: 'NaturalCoherence.LambdaKan.Diamond.routeWeight_route₁' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.routeWeight_route₁

/-- info: 'NaturalCoherence.LambdaKan.Diamond.routeWeight_route₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.routeWeight_route₂

/-- info: 'NaturalCoherence.LambdaKan.Diamond.routeWeight_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.routeWeight_ne

/-- info: 'NaturalCoherence.LambdaKan.Diamond.not_path2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.not_path2

/-- info: 'NaturalCoherence.LambdaKan.Diamond.path2_lengthWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.LambdaKan.Diamond.path2_lengthWeight

/-- info: 'CategoryTheory.Bicategory.whiskerLeft_injective_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CategoryTheory.Bicategory.whiskerLeft_injective_of_iso

/-- info: 'CategoryTheory.Bicategory.whiskerRight_injective_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CategoryTheory.Bicategory.whiskerRight_injective_of_iso

/-- info: 'HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses.whiskerLeft_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses.whiskerLeft_injective

/-- info: 'HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses.whiskerRight_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.VerticalClasses.whiskerRight_injective

/-- info: 'NaturalCoherence.nonempty_path3_whiskerLeft_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.nonempty_path3_whiskerLeft_iff

/-- info: 'NaturalCoherence.nonempty_path3_whiskerRight_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.nonempty_path3_whiskerRight_iff

/-- info: 'NaturalCoherence.nonempty_path3_of_whiskerLeft_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.nonempty_path3_of_whiskerLeft_trans

/-- info: 'NaturalCoherence.NKan.Hom.coinvSimplex_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.coinvSimplex_map

/-- info: 'NaturalCoherence.NKan.Hom.coinvPath_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.coinvPath_map

/-- info: 'NaturalCoherence.NKan.Hom.leftInverseTriangleCandidate_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.leftInverseTriangleCandidate_map

/-- info: 'NaturalCoherence.NKan.Hom.leftInverseCandidatePath2_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.leftInverseCandidatePath2_map

/-- info: 'NaturalCoherence.NKan.Hom.coinvToInvPath2_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.coinvToInvPath2_map

/-- info: 'NaturalCoherence.NKan.Hom.leftInversePath2_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.leftInversePath2_map

/-- info: 'NaturalCoherence.NKan.Hom.invPath_mapPath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.invPath_mapPath

/-- info: 'NaturalCoherence.NKan.Hom.coinvPath_mapPath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.coinvPath_mapPath

/-- info: 'NaturalCoherence.NKan.Hom.rightInversePath2_mapPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.rightInversePath2_mapPath

/-- info: 'NaturalCoherence.NKan.Hom.leftInverseCandidatePath2_mapPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.leftInverseCandidatePath2_mapPath

/-- info: 'NaturalCoherence.NKan.Hom.coinvToInvPath2_mapPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.coinvToInvPath2_mapPath

/-- info: 'NaturalCoherence.NKan.Hom.leftInversePath2_mapPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NKan.Hom.leftInversePath2_mapPath

/-- info: 'NaturalCoherence.BareOrdNatOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp

/-- info: 'NaturalCoherence.BareOrdNatOp.toOrd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.toOrd

/-- info: 'NaturalCoherence.BareOrdNatOp.ofOrd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.ofOrd

/-- info: 'NaturalCoherence.BareOrdNatOp.equivOrd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.equivOrd

/-- info: 'NaturalCoherence.BareOrdNatOp.ofHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.ofHom

/-- info: 'NaturalCoherence.BareOrdNatOp.exists_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.exists_factor

/-- info: 'NaturalCoherence.BareOrdNatOp.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.equiv

/-- info: 'NaturalCoherence.BareOrdNatOp.equiv_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.equiv_symm_apply

/-- info: 'NaturalCoherence.BareOrdNatOp.exists_hornFiller_iff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.BareOrdNatOp.exists_hornFiller_iff_eq_zero

/-- info: 'NaturalCoherence.Cover.wind_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.wind_mul

/-- info: 'NaturalCoherence.Cover.wind_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.wind_const

/-- info: 'NaturalCoherence.Cover.windClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.windClass_one

/-- info: 'NaturalCoherence.Cover.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.comp

/-- info: 'NaturalCoherence.Cover.wind_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.wind_comp

/-- info: 'NaturalCoherence.Cover.mulClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.mulClass

/-- info: 'NaturalCoherence.Cover.mulClass_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.mulClass_mk

/-- info: 'NaturalCoherence.Cover.windClass_mulClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.windClass_mulClass

/-- info: 'NaturalCoherence.Cover.windEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.windEquiv

/-- info: 'NaturalCoherence.Cover.π₁Group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.π₁Group

/-- info: 'NaturalCoherence.Cover.π₁Group_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.π₁Group_mul

/-- info: 'NaturalCoherence.Cover.π₁Group_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.π₁Group_one

/-- info: 'NaturalCoherence.Cover.windMulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Cover.windMulEquiv

/-- info: 'NaturalCoherence.windMulEquiv_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.windMulEquiv_circle

/-- info: 'NaturalCoherence.windMulEquiv_BZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.windMulEquiv_BZ

/-- info: 'NaturalCoherence.windClass_circle_mulStruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.windClass_circle_mulStruct

/-- info: 'NaturalCoherence.Shape.glueEdge.desc_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.glueEdge.desc_mono

/-- info: 'NaturalCoherence.Shape.glueEdge.desc_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.glueEdge.desc_comp_eq

/-- info: 'NaturalCoherence.Shape.Spine.retr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.retr

/-- info: 'NaturalCoherence.Shape.Spine.edge_retr₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.edge_retr₀

/-- info: 'NaturalCoherence.Shape.Spine.edge_retr₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.edge_retr₁

/-- info: 'NaturalCoherence.Shape.Spine.edge_retr₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.edge_retr₂

/-- info: 'NaturalCoherence.Shape.Spine.edge_retr₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.edge_retr₃

/-- info: 'NaturalCoherence.Shape.Spine.toStdSimplex_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.toStdSimplex_mono

/-- info: 'NaturalCoherence.Shape.Spine.isoRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.isoRange

/-- info: 'NaturalCoherence.Shape.Spine.isoRange_hom_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Shape.Spine.isoRange_hom_ι

-- Section 27: countably decorated horns and native extra-dependent choices

/-- info: 'NaturalCoherence.Decorated.hornι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.hornι

/-- info: 'NaturalCoherence.Decorated.isPushout_hornι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.isPushout_hornι

/-- info: 'NaturalCoherence.Decorated.mono_hornι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.mono_hornι

/-- info: 'NaturalCoherence.Decorated.anodyne_hornι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.anodyne_hornι

/-- info: 'NaturalCoherence.Decorated.anodyne_of_isPushout_hornι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.anodyne_of_isPushout_hornι

/-- info: 'NaturalCoherence.Decorated.domEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.domEquiv

/-- info: 'NaturalCoherence.Decorated.extensionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.extensionEquiv

/-- info: 'NaturalCoherence.Decorated.extensionEquiv_symm_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.extensionEquiv_symm_inr

/-- info: 'NaturalCoherence.Decorated.exists_factor_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.exists_factor_dom

/-- info: 'NaturalCoherence.Decorated.exists_factor_dom_aleph_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.exists_factor_dom_aleph_one

/-- info: 'NaturalCoherence.NativeDecorated.horn_ext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.horn_ext

/-- info: 'NaturalCoherence.NativeDecorated.toNativeHorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.toNativeHorn

/-- info: 'NaturalCoherence.NativeDecorated.toOrd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.toOrd

/-- info: 'NaturalCoherence.NativeDecorated.nativeHornEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.nativeHornEquiv

/-- info: 'NaturalCoherence.NativeDecorated.nativeHornDomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.nativeHornDomEquiv

/-- info: 'NaturalCoherence.NativeDecorated.inl_nativeHornDomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.inl_nativeHornDomEquiv

/-- info: 'NaturalCoherence.NativeDecorated.isNativeFiller_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.isNativeFiller_iff

/-- info: 'NaturalCoherence.NativeDecorated.nativeFillerEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.nativeFillerEquiv

/-- info: 'NaturalCoherence.NativeDecorated.NativeFill.toDecorated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.NativeFill.toDecorated

/-- info: 'NaturalCoherence.NativeDecorated.DecoratedFill.toNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.DecoratedFill.toNative

/-- info: 'NaturalCoherence.NativeDecorated.fillEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.fillEquiv

/-- info: 'NaturalCoherence.NativeDecorated.hornMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.hornMap

/-- info: 'NaturalCoherence.NativeDecorated.toOrd_hornMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.toOrd_hornMap

/-- info: 'NaturalCoherence.NativeDecorated.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.strict_iff

/-- info: 'NaturalCoherence.NativeDecorated.twist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.twist

/-- info: 'NaturalCoherence.NativeDecorated.twist_face_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.twist_face_missing

/-- info: 'NaturalCoherence.NativeDecorated.twist_fill_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.twist_fill_ne

/-- info: 'NaturalCoherence.NativeDecorated.indiscEdgeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.indiscEdgeData

/-- info: 'NaturalCoherence.NativeDecorated.indiscTwisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.indiscTwisted

/-- info: 'NaturalCoherence.NativeDecorated.indisc_fill_depends_on_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.indisc_fill_depends_on_extra

/-- info: 'NaturalCoherence.NativeDecorated.indisc_decorated_fill_depends_on_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.indisc_decorated_fill_depends_on_extra

/-- info: 'NaturalCoherence.Decorated.decoratedHorns_le_anodyne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.decoratedHorns_le_anodyne

/-- info: 'NaturalCoherence.Decorated.decoratedHorns_rlp_llp_le_anodyne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.decoratedHorns_rlp_llp_le_anodyne

/-- info: 'NaturalCoherence.Decorated.isCardinalPresentable_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.isCardinalPresentable_dom

/-- info: 'NaturalCoherence.Decorated.instIsCardinalForSmallObjectArgument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.instIsCardinalForSmallObjectArgument

/-- info: 'NaturalCoherence.Decorated.instHasSmallObjectArgument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.instHasSmallObjectArgument

/-- info: 'NaturalCoherence.Decorated.DecoratedFill.ofRlp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.DecoratedFill.ofRlp

/-- info: 'NaturalCoherence.Decorated.replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.replacement

/-- info: 'NaturalCoherence.Decorated.replacementι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.replacementι

/-- info: 'NaturalCoherence.Decorated.anodyne_replacementι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.anodyne_replacementι

/-- info: 'NaturalCoherence.Decorated.transfiniteCompositions_replacementι' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.transfiniteCompositions_replacementι

/-- info: 'NaturalCoherence.Decorated.replacement_rlp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.replacement_rlp

/-- info: 'NaturalCoherence.Decorated.replacementFill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.replacementFill

/-- info: 'NaturalCoherence.Decorated.kanComplex_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.kanComplex_replacement

/-- info: 'NaturalCoherence.Decorated.replacementMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.replacementMap

/-- info: 'NaturalCoherence.Decorated.replacementι_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.replacementι_naturality

/-- info: 'NaturalCoherence.NativeDecorated.DecoratedFill.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeDecorated.DecoratedFill.transport

/-- info: 'NaturalCoherence.Decorated.nativeReplacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.nativeReplacement

/-- info: 'NaturalCoherence.Decorated.nativeReplacementUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.Decorated.nativeReplacementUnit
/-! ### Section 29: Appendix A track calculation (`AppendixATracks.lean`) -/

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

/-! ### Section 30: Appendix A word pentagon (`AppendixAWordPentagon.lean`) -/

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.along_reflTransWarp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.along_reflTransWarp

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.reflTrans_warp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.reflTrans_warp

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.reflTrans_eq_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.reflTrans_eq_transport

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transport_cancel_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transport_cancel_assoc

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.transport_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.transport_cancel

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.pentagonLoop_eq_defects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.pentagonLoop_eq_defects

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.pentagonLoop_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.pentagonLoop_eq_id

/-- info: 'NaturalCoherence.AppendixA.SplitDuration.pentagon_of_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.SplitDuration.pentagon_of_faces

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.along₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.along₁

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.along₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.along₂

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.along₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.along₃

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.along₄' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.along₄

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.along₅' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.along₅

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.face₁₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.face₁₂

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.face₂₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.face₂₃

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.face₃₄' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.face₃₄

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.face₁₅' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.face₁₅

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.face₅₄' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.face₅₄

/-- info: 'NaturalCoherence.AppendixA.WordPentagon.pentagon_classes_of_wordTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.WordPentagon.pentagon_classes_of_wordTransport

/-- info: 'NaturalCoherence.AppendixA.wordPathBicategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.wordPathBicategory

/-- info: 'NaturalCoherence.AppendixA.horizontal_left_injective_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.horizontal_left_injective_word

/-- info: 'NaturalCoherence.AppendixA.realized_innerBack_eq_rightBack_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.realized_innerBack_eq_rightBack_word

/-- info: 'NaturalCoherence.AppendixA.realized_front_class_eq_id_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.realized_front_class_eq_id_word

/-- info: 'NaturalCoherence.AppendixA.innerRightFront_refl_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.innerRightFront_refl_word

/-- info: 'NaturalCoherence.AppendixA.backComparison_refl_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.backComparison_refl_word

/-- info: 'NaturalCoherence.AppendixA.pentagon_path3_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.AppendixA.pentagon_path3_word

/-! ### Section 32: the free decorated chosen Kan complex (`DecoratedFree.lean`) -/

/-- info: 'NaturalCoherence.DecoratedFree.Step.horn_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.Step.horn_cell

/-- info: 'NaturalCoherence.DecoratedFree.Step.anodyne_toNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.Step.anodyne_toNext

/-- info: 'NaturalCoherence.DecoratedFree.mem_range_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.mem_range_of_lt

/-- info: 'NaturalCoherence.DecoratedFree.exists_lt_of_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.exists_lt_of_mem_range

/-- info: 'NaturalCoherence.DecoratedFree.mono_ιs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.mono_ιs

/-- info: 'NaturalCoherence.DecoratedFree.mono_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.mono_unit

/-- info: 'NaturalCoherence.DecoratedFree.anodyne_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.anodyne_unit

/-- info: 'NaturalCoherence.DecoratedFree.least_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.least_le

/-- info: 'NaturalCoherence.DecoratedFree.atLeast_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.atLeast_new

/-- info: 'NaturalCoherence.DecoratedFree.freeFill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.freeFill

/-- info: 'NaturalCoherence.DecoratedFree.cell_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.cell_unique

/-- info: 'NaturalCoherence.DecoratedFree.cellEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.cellEquiv

/-- info: 'NaturalCoherence.DecoratedFree.fill_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.fill_cell

/-- info: 'NaturalCoherence.DecoratedFree.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.lift

/-- info: 'NaturalCoherence.DecoratedFree.unit_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.unit_lift

/-- info: 'NaturalCoherence.DecoratedFree.lift_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.lift_strict

/-- info: 'NaturalCoherence.DecoratedFree.cellObj_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.cellObj_strict

/-- info: 'NaturalCoherence.DecoratedFree.hom_ext_of_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.hom_ext_of_strict

/-- info: 'NaturalCoherence.DecoratedFree.lift_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.lift_unique

/-- info: 'NaturalCoherence.DecoratedFree.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.homEquiv

/-- info: 'NaturalCoherence.DecoratedFree.kanComplex_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.kanComplex_obj

/-- info: 'NaturalCoherence.DecoratedFree.toReplacement_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.toReplacement_strict

/-- info: 'NaturalCoherence.DecoratedFree.nativeFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.nativeFree

/-- info: 'NaturalCoherence.DecoratedFree.free_fill_depends_on_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.DecoratedFree.free_fill_depends_on_extra

/-! ### Section 33: the native universal property of the free decorated chosen Kan complex (`NativeDecoratedFree.lean`) -/

/-- info: 'NaturalCoherence.NativeFree.nativeMap_ext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeMap_ext

/-- info: 'NaturalCoherence.NativeFree.ofOrdinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.ofOrdinary

/-- info: 'NaturalCoherence.NativeFree.ordinary_ofOrdinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.ordinary_ofOrdinary

/-- info: 'NaturalCoherence.NativeFree.ofOrdinary_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.ofOrdinary_ordinary

/-- info: 'NaturalCoherence.NativeFree.mapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.mapEquiv

/-- info: 'NaturalCoherence.NativeFree.ofOrdinary_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.ofOrdinary_id

/-- info: 'NaturalCoherence.NativeFree.ofOrdinary_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.ofOrdinary_comp

/-- info: 'NaturalCoherence.NativeFree.nativeStrict_ofOrdinary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeStrict_ofOrdinary_iff

/-- info: 'NaturalCoherence.NativeFree.strictMapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.strictMapEquiv

/-- info: 'NaturalCoherence.NativeFree.nativeStrict_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeStrict_comp

/-- info: 'NaturalCoherence.NativeFree.decoratedStrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.decoratedStrict_comp

/-- info: 'NaturalCoherence.NativeFree.decoratedStrict_transport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.decoratedStrict_transport_iff

/-- info: 'NaturalCoherence.NativeFree.fromOrdinaryNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.fromOrdinaryNative

/-- info: 'NaturalCoherence.NativeFree.fromOrdinaryNative_comp_ordinaryNativeMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.fromOrdinaryNative_comp_ordinaryNativeMap

/-- info: 'NaturalCoherence.NativeFree.fromOrdinaryNative_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.fromOrdinaryNative_comp

/-- info: 'NaturalCoherence.NativeFree.ordinaryNativeMapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.ordinaryNativeMapEquiv

/-- info: 'NaturalCoherence.NativeFree.nativeStrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeStrict_iff

/-- info: 'NaturalCoherence.NativeFree.nativeLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeLift

/-- info: 'NaturalCoherence.NativeFree.nativeLift_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeLift_strict

/-- info: 'NaturalCoherence.NativeFree.nativeLift_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeLift_unit

/-- info: 'NaturalCoherence.NativeFree.nativeLift_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeLift_unique

/-- info: 'NaturalCoherence.NativeFree.nativeHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeHom_ext

/-- info: 'NaturalCoherence.NativeFree.nativeHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeHomEquiv

/-- info: 'NaturalCoherence.NativeFree.nativeFreeHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeFreeHomEquiv

/-- info: 'NaturalCoherence.NativeFree.nativeLift_comp_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeLift_comp_strict

/-- info: 'NaturalCoherence.NativeFree.nativeLift_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeLift_self

/-- info: 'NaturalCoherence.NativeFree.NativeNatOp.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.NativeNatOp.equiv

/-- info: 'NaturalCoherence.NativeFree.NativeNatOp.op_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.NativeNatOp.op_eq

/-- info: 'NaturalCoherence.NativeFree.isNativeNaturalFiller_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.isNativeNaturalFiller_iff

/-- info: 'NaturalCoherence.NativeFree.nativeNaturalFillerEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeNaturalFillerEquiv

/-- info: 'NaturalCoherence.NativeFree.exists_nativeNaturalFiller_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.exists_nativeNaturalFiller_iff

/-- info: 'NaturalCoherence.NativeFree.exists_nativeNaturalFiller_iff_forall_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.exists_nativeNaturalFiller_iff_forall_eval

/-- info: 'NaturalCoherence.NativeFree.isContractibleKan_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.isContractibleKan_obj

/-- info: 'NaturalCoherence.NativeFree.nativeUniformNaturalFilling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeUniformNaturalFilling

/-- info: 'NaturalCoherence.NativeFree.forall_exists_nativeNaturalFiller_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.forall_exists_nativeNaturalFiller_iff

/-- info: 'NaturalCoherence.NativeFree.decoratedStrict_toDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.decoratedStrict_toDisc

/-- info: 'NaturalCoherence.NativeFree.mapπ₀_unit_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.mapπ₀_unit_injective

/-- info: 'NaturalCoherence.NativeFree.mapπ₀_unit_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.mapπ₀_unit_surjective

/-- info: 'NaturalCoherence.NativeFree.mapπ₀_unit_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.mapπ₀_unit_bijective

/-- info: 'NaturalCoherence.NativeFree.exists_unit_vertex_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.exists_unit_vertex_component

/-- info: 'NaturalCoherence.NativeFree.ptPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.ptPush

/-- info: 'NaturalCoherence.NativeFree.relStructPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.relStructPush

/-- info: 'NaturalCoherence.NativeFree.HomotopyClasses.mapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.HomotopyClasses.mapOf

/-- info: 'NaturalCoherence.NativeFree.HomotopyClasses.mapOf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.HomotopyClasses.mapOf_one

/-- info: 'NaturalCoherence.NativeFree.HomotopyClasses.mapOf_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.HomotopyClasses.mapOf_comp

/-- info: 'NaturalCoherence.NativeFree.HomotopyClasses.mk_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.HomotopyClasses.mk_eq_one_iff

/-- info: 'NaturalCoherence.NativeFree.nativeNaturalFiller_iff_pointed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativeNaturalFiller_iff_pointed

/-- info: 'NaturalCoherence.NativeFree.nativePointedComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.nativePointedComparison

/-- info: 'NaturalCoherence.NativeFree.evalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.evalClass

/-- info: 'NaturalCoherence.NativeFree.evalClass_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.evalClass_natural

/-- info: 'NaturalCoherence.NativeFree.evalMap_app_comp_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.evalMap_app_comp_strict

/-- info: 'NaturalCoherence.NativeFree.evalClass_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.evalClass_eq_one

/-- info: 'NaturalCoherence.NativeFree.evalMap_app_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.NativeFree.evalMap_app_unit

/-! ### Section 35: the universal comparison class on the free chosen Kan complex on `Δ[0]` (`FreePointComparison.lean`) -/

/-- info: 'NaturalCoherence.FreePoint.mapPath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapPath

/-- info: 'NaturalCoherence.FreePoint.mapPath_reflPath_simplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapPath_reflPath_simplex

/-- info: 'NaturalCoherence.FreePoint.map_reflPath2_simplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.map_reflPath2_simplex

/-- info: 'NaturalCoherence.FreePoint.mapPath2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapPath2

/-- info: 'NaturalCoherence.FreePoint.mapPath3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapPath3

/-- info: 'NaturalCoherence.FreePoint.mapHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom

/-- info: 'NaturalCoherence.FreePoint.mapHom_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom_comp

/-- info: 'NaturalCoherence.FreePoint.mapHom_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom_id

/-- info: 'NaturalCoherence.FreePoint.mapHom_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom_heq

/-- info: 'NaturalCoherence.FreePoint.face_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.face_eq

/-- info: 'NaturalCoherence.FreePoint.isContractibleKan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.isContractibleKan

/-- info: 'NaturalCoherence.FreePoint.exists_native_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.exists_native_simplex

/-- info: 'NaturalCoherence.FreePoint.exists_native_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.exists_native_edge

/-- info: 'NaturalCoherence.FreePoint.nonempty_path2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.nonempty_path2

/-- info: 'NaturalCoherence.FreePoint.nonempty_path3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.nonempty_path3

/-- info: 'NaturalCoherence.FreePoint.uniqueHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.uniqueHom

/-- info: 'NaturalCoherence.FreePoint.hom_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.hom_subsingleton

/-- info: 'NaturalCoherence.FreePoint.carrierPi2_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.carrierPi2_subsingleton

/-- info: 'NaturalCoherence.FreePoint.pi2_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pi2_subsingleton

/-- info: 'NaturalCoherence.FreePoint.trackDiffPi2_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.trackDiffPi2_eq_one

/-- info: 'NaturalCoherence.FreePoint.Pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Pt

/-- info: 'NaturalCoherence.FreePoint.weaklyContractible_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.weaklyContractible_pt

/-- info: 'NaturalCoherence.FreePoint.K0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.K0

/-- info: 'NaturalCoherence.FreePoint.K0_eq_nativeFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.K0_eq_nativeFree

/-- info: 'NaturalCoherence.FreePoint.pt0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pt0

/-- info: 'NaturalCoherence.FreePoint.pt0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pt0_eq

/-- info: 'NaturalCoherence.FreePoint.gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.gen

/-- info: 'NaturalCoherence.FreePoint.UniformLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.UniformLoop

/-- info: 'NaturalCoherence.FreePoint.exists_path_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.exists_path_gen

/-- info: 'NaturalCoherence.FreePoint.universalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.universalClass

/-- info: 'NaturalCoherence.FreePoint.universalClass_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.universalClass_unique

/-- info: 'NaturalCoherence.FreePoint.universalClass_eq_ofPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.universalClass_eq_ofPath2

/-- info: 'NaturalCoherence.FreePoint.exists_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.exists_witness

/-- info: 'NaturalCoherence.FreePoint.witnesses_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.witnesses_joined

/-- info: 'NaturalCoherence.FreePoint.pi2_gen_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pi2_gen_subsingleton

/-- info: 'NaturalCoherence.FreePoint.Pointing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Pointing

/-- info: 'NaturalCoherence.FreePoint.basept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.basept

/-- info: 'NaturalCoherence.FreePoint.ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.ev

/-- info: 'NaturalCoherence.FreePoint.ev_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.ev_strict

/-- info: 'NaturalCoherence.FreePoint.ev_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.ev_gen

/-- info: 'NaturalCoherence.FreePoint.ev_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.ev_unique

/-- info: 'NaturalCoherence.FreePoint.ev_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.ev_natural

/-- info: 'NaturalCoherence.FreePoint.basept_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.basept_natural

/-- info: 'NaturalCoherence.FreePoint.evClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evClass

/-- info: 'NaturalCoherence.FreePoint.evClass_eq_mapHom_ofPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evClass_eq_mapHom_ofPath2

/-- info: 'NaturalCoherence.FreePoint.evWitnesses_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evWitnesses_joined

/-- info: 'NaturalCoherence.FreePoint.evClass_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evClass_natural

/-- info: 'NaturalCoherence.FreePoint.evClass_unique_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evClass_unique_strict

/-- info: 'NaturalCoherence.FreePoint.ev_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.ev_self

/-! ### Section 38: natural pointed loops, natural comparison families and their coherence (`NaturalLoopComparison.lean`) -/

/-- info: 'NaturalCoherence.FreePoint.PathSpace.ext'' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.PathSpace.ext'

/-- info: 'NaturalCoherence.FreePoint.Path2.ext'' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Path2.ext'

/-- info: 'NaturalCoherence.FreePoint.mapPath_reflPath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapPath_reflPath

/-- info: 'NaturalCoherence.FreePoint.map_reflPath2_reflPath_simplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.map_reflPath2_reflPath_simplex

/-- info: 'NaturalCoherence.FreePoint.mapHom_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom_identity

/-- info: 'NaturalCoherence.FreePoint.mapPath2_transPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapPath2_transPath2

/-- info: 'NaturalCoherence.FreePoint.mapPath2_symmPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapPath2_symmPath2

/-- info: 'NaturalCoherence.FreePoint.mapHom_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom_compose

/-- info: 'NaturalCoherence.FreePoint.mapHom_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom_inverse

/-- info: 'NaturalCoherence.FreePoint.source_eq_of_simplex' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.source_eq_of_simplex

/-- info: 'NaturalCoherence.FreePoint.target_eq_of_simplex' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.target_eq_of_simplex

/-- info: 'NaturalCoherence.FreePoint.Path2.recast' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Path2.recast

/-- info: 'NaturalCoherence.FreePoint.Path3.recast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Path3.recast

/-- info: 'NaturalCoherence.FreePoint.Hom.recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Hom.recast

/-- info: 'NaturalCoherence.FreePoint.Hom.recast_ofPath2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Hom.recast_ofPath2

/-- info: 'NaturalCoherence.FreePoint.Hom.recast_rfl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Hom.recast_rfl

/-- info: 'NaturalCoherence.FreePoint.Hom.recast_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Hom.recast_recast

/-- info: 'NaturalCoherence.FreePoint.Hom.recast_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Hom.recast_identity

/-- info: 'NaturalCoherence.FreePoint.mapHom_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.mapHom_recast

/-- info: 'NaturalCoherence.FreePoint.Hom.recast_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Hom.recast_compose

/-- info: 'NaturalCoherence.FreePoint.Hom.recast_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.Hom.recast_inverse

/-- info: 'NaturalCoherence.FreePoint.unitN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.unitN

/-- info: 'NaturalCoherence.FreePoint.basept_unitN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.basept_unitN

/-- info: 'NaturalCoherence.FreePoint.pointEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pointEquiv

/-- info: 'NaturalCoherence.FreePoint.pointEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pointEquiv_apply

/-- info: 'NaturalCoherence.FreePoint.pointInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pointInput

/-- info: 'NaturalCoherence.FreePoint.basept_pointInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.basept_pointInput

/-- info: 'NaturalCoherence.FreePoint.comp_pointInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.comp_pointInput

/-- info: 'NaturalCoherence.FreePoint.NaturalLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.NaturalLoop

/-- info: 'NaturalCoherence.FreePoint.NaturalLoop.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.NaturalLoop.ext

/-- info: 'NaturalCoherence.FreePoint.recastPath' does not depend on any axioms -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.recastPath

/-- info: 'NaturalCoherence.FreePoint.evalLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evalLoop

/-- info: 'NaturalCoherence.FreePoint.ev_comp_unitN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.ev_comp_unitN

/-- info: 'NaturalCoherence.FreePoint.loop_simplex_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.loop_simplex_congr

/-- info: 'NaturalCoherence.FreePoint.NaturalLoop.loop_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.NaturalLoop.loop_simplex

/-- info: 'NaturalCoherence.FreePoint.NaturalLoop.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.NaturalLoop.equiv

/-- info: 'NaturalCoherence.FreePoint.NaturalLoop.equiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.NaturalLoop.equiv_apply

/-- info: 'NaturalCoherence.FreePoint.NaturalLoop.equiv_symm_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.NaturalLoop.equiv_symm_loop

/-- info: 'NaturalCoherence.FreePoint.classAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.classAt

/-- info: 'NaturalCoherence.FreePoint.classAt_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.classAt_universal

/-- info: 'NaturalCoherence.FreePoint.classAt_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.classAt_self

/-- info: 'NaturalCoherence.FreePoint.pushAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pushAt

/-- info: 'NaturalCoherence.FreePoint.classAt_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.classAt_natural

/-- info: 'NaturalCoherence.FreePoint.natural_family_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.natural_family_unique

/-- info: 'NaturalCoherence.FreePoint.universalClass_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.universalClass_compose

/-- info: 'NaturalCoherence.FreePoint.universalClass_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.universalClass_inverse

/-- info: 'NaturalCoherence.FreePoint.evClass_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evClass_compose

/-- info: 'NaturalCoherence.FreePoint.evClass_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.evClass_inverse

/-- info: 'NaturalCoherence.FreePoint.classAt_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.classAt_compose

/-- info: 'NaturalCoherence.FreePoint.classAt_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.classAt_inverse

/-- info: 'NaturalCoherence.FreePoint.pushAt_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pushAt_compose

/-- info: 'NaturalCoherence.FreePoint.pushAt_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NaturalCoherence.FreePoint.pushAt_inverse

