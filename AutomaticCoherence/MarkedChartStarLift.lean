module

public import Mathlib
public import AutomaticCoherence.SecondFlagStarLifts

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

/-- The exact actual thin coordinates of a named original standard
simplex, viewed in its own second flag order complex before applying
any original labelling map. -/
noncomputable def standardChartFlagLift (m : Nat) :
    C((mk m).toTopObj,SSet.nnToTop.obj (RegularSecondFlagNerve (StdBlockSimplex.{u} m))) :=
  let B := (StdBlockSimplex.{u} m).secondFlagOrderComplexHomeomorph
  (⟨B.symm,B.symm.continuous⟩ : C((StdBlockSimplex.{u} m).fatRealization,
      SSet.nnToTop.obj (RegularSecondFlagNerve (StdBlockSimplex.{u} m)))).comp (standardFatSection m)

private theorem standardFatSection_naturality_mono {i j : Nat} (f : mk i ⟶ mk j) [Mono f]
    (p : (mk i).toTopObj) :
    fatRealizationMap (SSet.stdSimplex.{u}.map f) (standardFatSection.{u} i p) =
      standardFatSection.{u} j (toTopMap f p) := by
  change fatRealizationMap (SSet.stdSimplex.{u}.map f)
    ((StdBlockSimplex.{u} i).fatCharacteristic (stdBlockLabel (𝟙 _)) p)=_
  rw [fatRealizationMap_chart]
  change (StdBlockSimplex.{u} j).fatCharacteristic (stdBlockLabel ((𝟙 (mk i))≫f)) p =
    (StdBlockSimplex.{u} j).fatCharacteristic (stdBlockLabel (𝟙 (mk j))) (toTopMap f p)
  rw [Category.id_comp,←(StdBlockSimplex.{u} j).fatCharacteristic_mono_naturality f]
  have h : (StdBlockSimplex.{u} j).map f.op (stdBlockLabel (𝟙 (mk j)))=stdBlockLabel f := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id f
  rw [h]

theorem standardChartFlagLift_natural_mono {i j : Nat} (f : mk i ⟶ mk j) [Mono f]
    (p : (mk i).toTopObj) :
    SSet.nnToTop.map (regularSecondNerveMap (SSet.stdSimplex.{u}.map f)) (standardChartFlagLift.{u} i p) =
      standardChartFlagLift.{u} j (toTopMap f p) := by
  let X := StdBlockSimplex.{u} i
  let Y := StdBlockSimplex.{u} j
  let F := SSet.stdSimplex.{u}.map f
  apply Y.secondFlagOrderComplexHomeomorph.injective
  rw [secondFlagOrderComplexHomeomorph_natural]
  have H (m : Nat) (q : (mk m).toTopObj) :
      (StdBlockSimplex.{u} m).secondFlagOrderComplexHomeomorph (standardChartFlagLift.{u} m q) =
        standardFatSection.{u} m q :=
    ((StdBlockSimplex.{u} m).secondFlagOrderComplexHomeomorph).apply_symm_apply _
  exact (congrArg (fatRealizationMap F) (H i p)).trans
    ((standardFatSection_naturality_mono f p).trans (H j (toTopMap f p)).symm)

/-- If a connected source piece is physically contained in a named
original chart and globally carried by one selected target star,
its selected star has one unique literal lift in that named chart.
In particular distinguishable occurrences of the same label cannot
switch across a single connected source piece. -/
theorem markedChart_has_unique_star_lift (X : SSet.{u}) {m : Nat}
    (F : StdBlockSimplex.{u} m ⟶ X) (tag : RegularFlagFace X)
    {T : Type*} [TopologicalSpace T] (S : Set T) (non : S.Nonempty) (conn : IsPreconnected S)
    (p : C(T,(mk m).toTopObj)) (G : C(T,X.fatRealization))
    (geo : ∀ t∈S, G t=fatRealizationMap F (standardFatSection.{u} m (p t)))
    (stars : ∀ t∈S, X.secondFlagOrderComplexHomeomorph.symm (G t) ∈
      nerveCoordinateOpenStar (RegularFlagFace X) tag) :
    ∃! v : RegularFlagFace (StdBlockSimplex.{u} m), regularFlagFaceMap F v=tag ∧
      ∀ t∈S, standardChartFlagLift.{u} m (p t) ∈
        nerveCoordinateOpenStar (RegularFlagFace (StdBlockSimplex.{u} m)) v := by
  let H := (standardChartFlagLift.{u} m).comp p
  apply regularSecondStar_connected_unique_lift F tag H S non conn
  intro t ht
  have E : SSet.nnToTop.map (regularSecondNerveMap F) (H t) =
    X.secondFlagOrderComplexHomeomorph.symm (G t) := by
    apply X.secondFlagOrderComplexHomeomorph.injective
    rw [secondFlagOrderComplexHomeomorph_natural,
      X.secondFlagOrderComplexHomeomorph.apply_symm_apply,geo t ht]
    apply congrArg (fatRealizationMap F)
    exact ((StdBlockSimplex.{u} m).secondFlagOrderComplexHomeomorph).apply_symm_apply _
  rw [E]
  exact stars t ht

end SSet
