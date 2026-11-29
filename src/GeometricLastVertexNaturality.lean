import SecondFlagLastVertexGeometricTrack

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval
universe u

open private monoTermLabel from MonicFlagBarycentricRealization
open private interpolateInTerminal from MonicFlagLastVertexGeometricTrack
open private regularSecondFullInclusion_square from NativeLastVertexNaturality
open private secondFlagInclude from SecondFlagChartGeometry

/-- Natural pointwise throughout the first-stage homotopy, not just
at its endpoints. The underlying ordinal coordinates are untouched. -/
theorem monicLastVertexTrack_natural {X Y : SSet.{u}} (F : X ⟶ Y)
    (p : SSet.toTop.obj (FirstFlagNerve X)) (t : I) :
    Y.monicLastVertexTrack (t,SSet.toTop.map (monicFlagNerveMap F) p) =
      SSet.toTop.map F (X.monicLastVertexTrack (t,p)) := by
  obtain ⟨d,G,q,rfl⟩ := (FirstFlagNerve X).exists_characteristic_preimage p
  rw [characteristicMapAt_map,monicLastVertexTrack_chart,monicLastVertexTrack_chart,
    characteristicMapAt_map]
  rfl

/-- Pointwise naturality of the two genuine geometric last-vertex
tracks; no assumption of injectivity or nondegeneracy of (F). -/
theorem secondFlagLastVertexHomotopy_natural {X Y : SSet.{u}} (F : X ⟶ Y)
    (p : SSet.toTop.obj (RegularSecondFlagNerve X)) (t : I) :
    Y.secondFlagLastVertexHomotopy (t,SSet.toTop.map (regularSecondNerveMap F) p) =
      SSet.toTop.map F (X.secondFlagLastVertexHomotopy (t,p)) := by
  change Y.monicLastVertexTrack (t,(FirstFlagNerve Y).monicLastVertexTrack
      (t,SSet.toTop.map (secondFlagInclude Y) (SSet.toTop.map (regularSecondNerveMap F) p))) =
    SSet.toTop.map F (X.monicLastVertexTrack (t,(FirstFlagNerve X).monicLastVertexTrack
      (t,SSet.toTop.map (secondFlagInclude X) p)))
  have e : regularSecondNerveMap F ≫ secondFlagInclude Y =
      secondFlagInclude X ≫ monicFlagNerveMap (monicFlagNerveMap F) := by
    unfold secondFlagInclude
    rw [←Category.assoc]
    exact regularSecondFullInclusion_square F
  have pointE := congrArg (fun f => SSet.toTop.map f p) e
  simp only [SSet.toTop.map_comp] at pointE
  change SSet.toTop.map (secondFlagInclude Y) (SSet.toTop.map (regularSecondNerveMap F) p) =
    SSet.toTop.map (monicFlagNerveMap (monicFlagNerveMap F)) (SSet.toTop.map (secondFlagInclude X) p) at pointE
  rw [pointE, monicLastVertexTrack_natural (monicFlagNerveMap F),monicLastVertexTrack_natural F]

end SSet
