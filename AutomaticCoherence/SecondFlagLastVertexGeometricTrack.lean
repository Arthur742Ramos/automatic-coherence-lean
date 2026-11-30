module

public import Mathlib
public import AutomaticCoherence.MonicFlagLastVertexGeometricTrack
public import AutomaticCoherence.RegularFlagOriginalCarriers

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
universe u
open SimplexCategory unitInterval
open private secondFlagInclude secondFlag_image_formula from SecondFlagChartGeometry
open private monoTermDim monoTermLabel from MonicFlagBarycentricRealization

private noncomputable def rawSecondTrack (X : SSet.{u}) :=
  (X.monicLastVertexHomotopy).comp
    (((FirstFlagNerve X).monicLastVertexHomotopy).compContinuousMap
      (SSet.nnToTop.map (secondFlagInclude X)).hom)

/-- The genuine projection of the second flag geometric model is
homotopic to realization of the two literal last-vertex maps. The
homotopy does not yet fix arbitrary marked faces pointwise. -/
noncomputable def secondFlagLastVertexHomotopy (X : SSet.{u}) :
    (X.fatToOrdinary.comp
      ⟨X.secondFlagOrderComplexHomeomorph,X.secondFlagOrderComplexHomeomorph.continuous⟩).Homotopy
      (SSet.nnToTop.map X.secondFlagOriginalLastVertex).hom := by
  apply (rawSecondTrack X).cast
  · apply ContinuousMap.ext
    intro z
    change X.fatToOrdinary (X.monicFlagFatHomeomorph ((FirstFlagNerve X).fatToOrdinary
      ((FirstFlagNerve X).monicFlagFatHomeomorph (SSet.nnToTop.map (secondFlagInclude X) z)))) =
      X.fatToOrdinary (X.secondFlagOrderComplexHomeomorph z)
    rw [secondFlag_image_formula]
  · apply ContinuousMap.ext
    intro z
    change SSet.nnToTop.map X.monicCarrierLastVertex (SSet.nnToTop.map
        (FirstFlagNerve X).monicCarrierLastVertex (SSet.nnToTop.map (secondFlagInclude X) z)) =
      SSet.nnToTop.map X.secondFlagOriginalLastVertex z
    have e : X.secondFlagOriginalLastVertex =
        secondFlagInclude X ≫ (FirstFlagNerve X).monicCarrierLastVertex ≫ X.monicCarrierLastVertex := by
      unfold secondFlagOriginalLastVertex secondFlagInclude
      rw [Category.assoc]
    rw [e,SSet.nnToTop.map_comp,SSet.nnToTop.map_comp]
    rfl

/-- Along the checked two-stage geometric comparison, each original
point stays in the characteristic of its actual terminal original
carrier; no other incidence position is substituted. -/
theorem secondFlagLastVertexHomotopy_carrier (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (RegularFlagFace X) n) (p : (mk n).toTopObj) (t : I) :
    X.secondFlagLastVertexHomotopy
        (t,(RegularSecondFlagNerve X).characteristicMapAt (mk n) F p) ∈
      Set.range (X.characteristicMapAt (mk (F.obj (Fin.last n)).originalCell.1)
        (F.obj (Fin.last n)).originalCell.2) := by
  let Z := F ⋙ X.regularFlagFaceInclusion
  let L := (FirstFlagNerve X).monicLastVertexTrack
    (t,(FullSecondFlagNerve X).characteristicMapAt (mk n) Z p)
  have range : L∈Set.range ((FirstFlagNerve X).characteristicMapAt _ (monoTermLabel Z)) :=
    (FirstFlagNerve X).monicLastVertexTrack_in_carrier Z p t
  obtain ⟨q,eq⟩ := range
  change X.monicLastVertexTrack (t,(FirstFlagNerve X).monicLastVertexTrack
    (t,SSet.nnToTop.map (secondFlagInclude X)
      ((RegularSecondFlagNerve X).characteristicMapAt (mk n) F p))) ∈ _
  rw [characteristicMapAt_map]
  change X.monicLastVertexTrack (t,L) ∈ _
  rw [←eq]
  let l := monoTermLabel Z
  obtain ⟨a,e⟩ : ∃ a : Nat, monoTermDim Z=mk a := ⟨(monoTermDim Z).len,(mk_len _).symm⟩
  have q' := q
  have l' := l
  -- The characteristic carrier is literal; changing from an arbitrary
  -- simplex object to mk(len) is harmless but all coordinates are retained.
  have eqdom : monoTermDim Z=mk (F.obj (Fin.last n)).val.dimension :=
    (mk_len _).symm
  let Q : (mk (F.obj (Fin.last n)).val.dimension).toTopObj := eqdom ▸ q
  have h : (FirstFlagNerve X).characteristicMapAt _ l q =
    (FirstFlagNerve X).characteristicMapAt (mk (F.obj (Fin.last n)).val.dimension)
      (F.obj (Fin.last n)).val.occurrence.unop.2 Q := by
    cases eqdom
    rfl
  rw [h]
  exact X.monicLastVertexTrack_in_carrier _ Q t

end SSet
