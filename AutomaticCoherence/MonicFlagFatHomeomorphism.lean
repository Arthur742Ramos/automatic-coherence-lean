module

public import Mathlib
public import AutomaticCoherence.MonicFlagFatFiniteCharts

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

noncomputable def monicFlagFatEquiv (X : SSet.{u}) :
    SSet.nnToTop.obj (CategoryTheory.nerve (MonicCarrier X)) ≃ X.fatRealization :=
  Equiv.ofBijective X.monicFlagToFat ⟨X.monicFlagToFat_injective,X.monicFlagToFat_surjective⟩

private theorem continuous_monicFlagFatInverse_cell {X : SSet.{u}} (z : MonicCarrier X) :
    Continuous (fun p : ((MonicCarrier.ordinalFunctor X).obj z).toTopObj =>
      X.monicFlagFatEquiv.symm (X.fatCharacteristicAt _ z.occurrence.unop.2 p)) := by
  let S (i : FlagFaceChartIndex z) := Set.range (faceChart i)
  have cover : (⋃ i, S i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨i,t,ht⟩ := faceCharts_cover z p
    exact Set.mem_iUnion.mpr ⟨i,t,ht⟩
  have closed (i : FlagFaceChartIndex z) : IsClosed (S i) := by
    letI := toTopObj_compact (mk (HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision.faceChainSteps i.val))
    exact (isCompact_range (faceChart i).continuous).isClosed
  apply (locallyFinite_of_finite (f:=S)).continuous cover closed
  intro i
  rw [continuousOn_iff_continuous_restrict]
  letI := toTopObj_compact (mk (HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision.faceChainSteps i.val))
  let r := Set.rangeFactorization (faceChart i)
  have rc : Continuous r := continuous_rangeFactorization_iff.mpr (faceChart i).continuous
  have qr : Topology.IsQuotientMap r :=
    rc.isClosedMap.isQuotientMap rc Set.rangeFactorization_surjective
  apply qr.continuous_iff.mpr
  let f := (CategoryTheory.nerve (MonicCarrier X)).characteristicMapAt (mk (HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision.faceChainSteps i.val))
    (faceChartFlag i)
  convert f.continuous using 1
  funext t
  change X.monicFlagFatEquiv.symm (X.fatCharacteristicAt _ z.occurrence.unop.2 (monicFlagAffineChart (faceChartFlag i) (faceChartArrow i) t)) = _
  rw [←monicFlagToFat_chart_factor (faceChartFlag i) (faceChartArrow i)]
  exact (X.monicFlagFatEquiv).symm_apply_apply _

/-- The source is the realization of the actual occurrence-flag nerve.
The target is the face-only (fat) quotient. The inverse is continuous
by gluing finitely many closed chart ranges on every original simplex
and descending through the actual fat quotient. -/
noncomputable def monicFlagFatHomeomorph (X : SSet.{u}) :
    SSet.nnToTop.obj (CategoryTheory.nerve (MonicCarrier X)) ≃ₜ X.fatRealization where
  toEquiv := X.monicFlagFatEquiv
  continuous_toFun := X.monicFlagToFat.continuous
  continuous_invFun := by
    let q : FatPrepoint X → X.fatRealization := Quot.mk (FatRel X)
    have qQuot : Topology.IsQuotientMap q := isQuotientMap_quot_mk
    apply qQuot.continuous_iff.mpr
    apply continuous_sigma
    rintro ⟨n,x⟩
    exact continuous_monicFlagFatInverse_cell (⟨op (X.elementsMk (op (mk n)) x)⟩ : MonicCarrier X)

theorem monicFlagFatHomeomorph_apply (X : SSet.{u}) (p) :
    X.monicFlagFatHomeomorph p = X.monicFlagToFat p := rfl

end SSet
