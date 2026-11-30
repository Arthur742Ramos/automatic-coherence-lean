module

public import Mathlib
public import AutomaticCoherence.SecondFlagChartGeometry
public import AutomaticCoherence.NativeLastVertexNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
universe u
open SimplexCategory unitInterval
open private monoTermDim monoTermLabel monoFlagArrow monoRestrict terminalChange terminalChange_label
  nestedCoordinates_agree from MonicFlagBarycentricRealization
open private flagVertexMap_naturality from SimplicialCarrierFlagLabelling
open private fatToOrdinary_characteristicAt from SecondFlagChartGeometry

private def lastOrd {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n) :
    mk n ⟶ monoTermDim F :=
  flagVertexMap (F ⋙ X.monicCarrierInclusion)

private theorem lastOrd_change {X : SSet.{u}} {a b : SimplexCategory} (φ : a ⟶ b)
    (F : ComposableArrows (MonicCarrier X) b.len) :
    lastOrd (monoRestrict φ F) ≫ terminalChange φ F = φ ≫ lastOrd F :=
  flagVertexMap_naturality φ (F ⋙ X.monicCarrierInclusion)

private noncomputable def interpolateInTerminal {X : SSet.{u}} {a : SimplexCategory}
    (F : ComposableArrows (MonicCarrier X) a.len) : C(I×a.toTopObj,(monoTermDim F).toTopObj) :=
  ⟨fun p => mix (monoTermDim F) p.1 (monicFlagNestedCoordinates F p.2)
    (toTopMap (lastOrd F) p.2),
    (continuous_mix _).comp (continuous_fst.prodMk
      (((continuous_affineBlend _).comp continuous_snd).prodMk
        ((continuous_toTopMap _).comp continuous_snd)))⟩

private noncomputable def chartData (X : SSet.{u}) :
    RealizationChartMap (FirstFlagNerve X) C(I,SSet.nnToTop.obj X) where
  chart a F := (((X.characteristicMapAt _ (monoTermLabel F)).comp
    (interpolateInTerminal F)).comp ⟨Prod.swap,continuous_swap⟩).curry
  agree {a b} φ F p := by
    apply ContinuousMap.ext
    intro t
    change X.characteristicMapAt _ (monoTermLabel (monoRestrict φ F))
          (mix _ t (monicFlagNestedCoordinates (monoRestrict φ F) p)
            (toTopMap (lastOrd (monoRestrict φ F)) p)) =
      X.characteristicMapAt _ (monoTermLabel F)
        (mix _ t (monicFlagNestedCoordinates F (toTopMap φ p))
          (toTopMap (lastOrd F) (toTopMap φ p)))
    rw [←terminalChange_label φ F,X.characteristicMapAt_naturality,toTopMap_mix,
      nestedCoordinates_agree,←toTopMap_comp_point,lastOrd_change,toTopMap_comp_point]

/-- A genuine geometric comparison between barycentric occurrence
realization and the original ordinal last-vertex map. It stays in the
actual terminal characteristic cell at every point and time. -/
noncomputable def monicLastVertexTrack (X : SSet.{u}) :
    C(I×SSet.nnToTop.obj (FirstFlagNerve X),SSet.nnToTop.obj X) :=
  (chartData X).descend.uncurry.comp ⟨Prod.swap,continuous_swap⟩

theorem monicLastVertexTrack_chart (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) (p : (mk n).toTopObj) (t : I) :
    X.monicLastVertexTrack (t,(FirstFlagNerve X).characteristicMapAt (mk n) F p) =
      X.characteristicMapAt _ (monoTermLabel F) (interpolateInTerminal F (t,p)) := by
  change (chartData X).descend ((FirstFlagNerve X).characteristicMapAt (mk n) F p) t=_
  rw [RealizationChartMap.descend_characteristic]
  rfl

theorem monicLastVertexTrack_in_carrier (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) (p : (mk n).toTopObj) (t : I) :
    X.monicLastVertexTrack (t,(FirstFlagNerve X).characteristicMapAt (mk n) F p) ∈
      Set.range (X.characteristicMapAt _ (monoTermLabel F)) := by
  rw [X.monicLastVertexTrack_chart]
  exact Set.mem_range_self _

theorem monicLastVertexTrack_zero (X : SSet.{u}) (z : SSet.nnToTop.obj (FirstFlagNerve X)) :
    X.monicLastVertexTrack (0,z)=X.fatToOrdinary (X.monicFlagFatHomeomorph z) := by
  obtain ⟨n,F,p,rfl⟩ := (FirstFlagNerve X).exists_characteristic_preimage z
  rw [monicLastVertexTrack_chart,monicFlagFatHomeomorph_apply,monicFlagToFat_characteristic,
    fatToOrdinary_characteristicAt]
  change X.characteristicMapAt _ (monoTermLabel F) (mix _ 0 (monicFlagNestedCoordinates F p) _)=_
  rw [mix_zero]

theorem monicLastVertexTrack_one (X : SSet.{u}) (z : SSet.nnToTop.obj (FirstFlagNerve X)) :
    X.monicLastVertexTrack (1,z)=SSet.nnToTop.map X.monicCarrierLastVertex z := by
  obtain ⟨n,F,p,rfl⟩ := (FirstFlagNerve X).exists_characteristic_preimage z
  rw [monicLastVertexTrack_chart,characteristicMapAt_map]
  change X.characteristicMapAt _ (monoTermLabel F) (mix _ 1 (monicFlagNestedCoordinates F p)
      (toTopMap (lastOrd F) p)) =
    X.characteristicMapAt _ (X.map (lastOrd F).op (monoTermLabel F)) p
  rw [mix_one,X.characteristicMapAt_naturality]

noncomputable def monicLastVertexHomotopy (X : SSet.{u}) :
    (X.fatToOrdinary.comp ⟨X.monicFlagFatHomeomorph,X.monicFlagFatHomeomorph.continuous⟩).Homotopy
      (SSet.nnToTop.map X.monicCarrierLastVertex).hom :=
  ⟨X.monicLastVertexTrack,X.monicLastVertexTrack_zero,X.monicLastVertexTrack_one⟩

end SSet
