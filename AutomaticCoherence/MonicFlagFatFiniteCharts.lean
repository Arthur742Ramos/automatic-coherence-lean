module

public import Mathlib
public import AutomaticCoherence.MonicFlagFatCover

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
namespace SSet
open SimplexCategory

/-- Every original carrier is covered by a finite collection of closed
barycentric flag chambers, indexed by literal ordered chains of its
nonempty faces, after sorting by cardinality. -/
def FlagFaceChartIndex {X : SSet.{u}} (z : MonicCarrier X) :=
  {C : Finset (Finset (Fin (((MonicCarrier.ordinalFunctor X).obj z).len+1))) //
    FaceChain Finset.univ C}

instance {X : SSet.{u}} (z : MonicCarrier X) : Finite (FlagFaceChartIndex z) := by
  unfold FlagFaceChartIndex
  infer_instance

theorem faceChartRangeData {X : SSet.{u}} {z : MonicCarrier X} (C : FlagFaceChartIndex z) :
    ∃ (F : ComposableArrows (MonicCarrier X) (faceChainSteps C.val))
      (u : F.obj (Fin.last (faceChainSteps C.val)) ⟶ z),
      ∀ i : Fin (faceChainSteps C.val+1), Set.range ((MonicCarrier.ordinalFunctor X).map
        (F.map (homOfLE (Fin.le_last i)) ≫ u)).toOrderHom = ↑(orderedFaces C.property i) :=
  MonicCarrier.exists_flag_of_nested_ranges z (orderedFaces C.property)
    (fun i => (C.property.2.1 _ (orderedFaces_mem C.property i)).1)
    (orderedFaces_strict C.property).monotone

noncomputable def faceChartFlag {X : SSet.{u}} {z : MonicCarrier X} (C : FlagFaceChartIndex z) :
    ComposableArrows (MonicCarrier X) (faceChainSteps C.val) :=
  (faceChartRangeData C).choose

noncomputable def faceChartArrow {X : SSet.{u}} {z : MonicCarrier X} (C : FlagFaceChartIndex z) :
    (faceChartFlag C).obj (Fin.last (faceChainSteps C.val)) ⟶ z :=
  (faceChartRangeData C).choose_spec.choose

theorem faceChartRange {X : SSet.{u}} {z : MonicCarrier X} (C : FlagFaceChartIndex z)
    (i : Fin (faceChainSteps C.val+1)) :
    Set.range ((MonicCarrier.ordinalFunctor X).map
        ((faceChartFlag C).map (homOfLE (Fin.le_last i)) ≫ faceChartArrow C)).toOrderHom =
      ↑(orderedFaces C.property i) :=
  (faceChartRangeData C).choose_spec.choose_spec i

noncomputable def faceChart {X : SSet.{u}} {z : MonicCarrier X} (C : FlagFaceChartIndex z) :
    C((mk (faceChainSteps C.val)).toTopObj,((MonicCarrier.ordinalFunctor X).obj z).toTopObj) :=
  ⟨monicFlagAffineChart (faceChartFlag C) (faceChartArrow C),
    continuous_monicFlagAffineChart (faceChartFlag C) (faceChartArrow C)⟩

theorem faceCharts_cover {X : SSet.{u}} (z : MonicCarrier X)
    (p : ((MonicCarrier.ordinalFunctor X).obj z).toTopObj) :
    ∃ (C : FlagFaceChartIndex z) (t : (mk (faceChainSteps C.val)).toTopObj), faceChart C t = p := by
  classical
  let n := ((MonicCarrier.ordinalFunctor X).obj z).len
  obtain ⟨wp,hBase⟩ := standard_initial_weights n p Finset.univ (by simp)
  obtain ⟨K,l,hK,wl,sumEq⟩ := cover_by_face_chain (e n) Finset.univ (fun i => (p.val i : ℝ)) wp
  let C : FlagFaceChartIndex z := ⟨K,hK⟩
  let t : (mk (faceChainSteps K)).toTopObj := ⟨fun i => ⟨l (orderedFaces hK i),
    wl.1 _ (orderedFaces_mem hK i)⟩,by
      change (∑ i : Fin (faceChainSteps K+1), (⟨l (orderedFaces hK i),
         wl.1 _ (orderedFaces_mem hK i)⟩ : NNReal)) = 1
      apply NNReal.coe_injective
      erw [NNReal.coe_sum]
      change (∑ i, l (orderedFaces hK i)) = 1
      rw [orderedFaces_sum hK l,wl.2]⟩
  refine ⟨C,t,?_⟩
  apply toTopObj.ext
  funext j
  apply NNReal.coe_injective
  have E := congrFun (hBase.symm.trans sumEq) j
  rw [Finset.sum_apply] at E
  change (p.val j : ℝ) = ∑ A ∈ K, l A * center (e n) A j at E
  change ((monicFlagAffineChart (faceChartFlag C) (faceChartArrow C) t).val j : ℝ) = _
  rw [monicFlagAffineChart_coord _ _ _ (faceChartRange C)]
  change (∑ i, l (orderedFaces hK i) * center (e n) (orderedFaces hK i) j) = _
  rw [orderedFaces_sum hK (fun A => l A * center (e n) A j)]
  exact E.symm

/-- Actual onto statement for the geometric monic flag comparison,
not only density of the flag barycenters. -/
theorem monicFlagToFat_surjective (X : SSet.{u}) :
    Function.Surjective X.monicFlagToFat := by
  intro q
  rcases (X.fatInteriorEquiv).surjective q with ⟨⟨⟨n,x⟩,p⟩,rfl⟩
  let z : MonicCarrier X := ⟨op (X.elementsMk (op (mk n)) x)⟩
  obtain ⟨C,t,e⟩ := faceCharts_cover z p.val
  refine ⟨(CategoryTheory.nerve (MonicCarrier X)).characteristicMapAt (mk (faceChainSteps C.val))
      (faceChartFlag C) t,?_⟩
  rw [monicFlagToFat_chart_factor (faceChartFlag C) (faceChartArrow C)]
  change X.fatCharacteristicAt _ z.occurrence.unop.2 (faceChart C t) =
    X.fatCharacteristic x p.val
  rw [e]
  rfl

end SSet
