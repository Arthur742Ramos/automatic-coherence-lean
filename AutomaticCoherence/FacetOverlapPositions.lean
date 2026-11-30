module

public import Mathlib
public import AutomaticCoherence.ExactFacetNativeGrid

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

open private standardFatSection_naturality_mono from MarkedChartStarLift
open private flagLift_facetEvaluation from ExactFacetSubdivisionTags

private theorem standardFatChart_injective {X : SSet.{u}} {m : Nat}
    (F G : StdBlockSimplex.{u} m ⟶ X)
    (h : ∀ p, fatRealizationMap F (standardFatSection.{u} m p)=
          fatRealizationMap G (standardFatSection.{u} m p)) : F=G := by
  apply SSet.yonedaEquiv.injective
  apply X.characteristicMapAt_injective m
  apply ContinuousMap.ext
  intro p
  have H := congrArg X.fatToOrdinary (h p)
  exact H

private theorem missing_of_positive_mapped_zero {n m : Nat}
    (f : mk n ⟶ mk (m+1)) (p : (SimplexCategory.mk n).toTopObj) (pos : ∀ i, 0<p.val i)
    (i : Fin (m+2)) (h : (toTopMap f p).val i=0) :
    ∀ j, f.toOrderHom j≠i := by
  intro j hj
  have H : i∈ (↑(barycentricSupport (toTopMap f p)) : Set (Fin ((SimplexCategory.mk (m+1)).len+1))) := by
    rw [barycentricSupport_range_of_positive f p pos]
    exact ⟨j,hj⟩
  have E := (mem_barycentricSupport (toTopMap f p) i).mp H
  rw [h] at E
  exact lt_irrefl _ E

private theorem mono_of_factor_δ {n m : Nat} (f : mk n ⟶ mk (m+1)) [Mono f]
    (i : Fin (m+2)) (h : ∀ j, f.toOrderHom j≠i) : Mono (factor_δ f i) := by
  apply mono_iff_injective.mpr
  intro a b he
  apply (mono_iff_injective.mp (inferInstance : Mono f))
  rw [←factor_δ_spec f i h]
  exact congrArg (δ i).toOrderHom he

/-- Two physically intersecting original face charts may use the same
label more than once. Their two selected lifts nevertheless give the
same concrete vertex in the ambient standard order complex. -/
theorem ExactFacetSubdivisionTags.facetTag_ambient_overlap
    {X : SSet.{u}} {m k : Nat}
    {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
    {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)}
    (D : ExactFacetSubdivisionTags X m k G F)
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (i j : Fin (m+2)) (v : ActiveVertex (m+1) (k+1))
    (hi : v.coord.val i=0) (hj : v.coord.val j=0)
    (si : standardChartFlagLift.{u} m (pullbackDeletedVertex i ⟨v.coord,hi⟩) ∈
      nerveCoordinateOpenStar _ (D.facetTag i v hi))
    (sj : standardChartFlagLift.{u} m (pullbackDeletedVertex j ⟨v.coord,hj⟩) ∈
      nerveCoordinateOpenStar _ (D.facetTag j v hj))
    (star : X.secondFlagOrderComplexHomeomorph.symm (G v.coord) ∈ nerveCoordinateOpenStar _ (D.tag v)) :
    regularFlagFaceMap (SSet.stdSimplex.{u}.map (δ i)) (D.facetTag i v hi) =
      regularFlagFaceMap (SSet.stdSimplex.{u}.map (δ j)) (D.facetTag j v hj) := by
  obtain ⟨d,r,rm,p,rp,pos,_⟩ := barycentricPositiveFace v.coord
  letI : Mono r := rm
  have mi := missing_of_positive_mapped_zero r p pos i (rp.symm ▸ hi)
  have mj := missing_of_positive_mapped_zero r p pos j (rp.symm ▸ hj)
  let fi := factor_δ r i
  let fj := factor_δ r j
  letI : Mono fi := mono_of_factor_δ r i mi
  letI : Mono fj := mono_of_factor_δ r j mj
  have fir : fi≫δ i=r := factor_δ_spec r i mi
  have fjr : fj≫δ j=r := factor_δ_spec r j mj
  let I := SSet.stdSimplex.{u}.map fi ≫ F i
  let J := SSet.stdSimplex.{u}.map fj ≫ F j
  have chartEq : I=J := by
    apply standardFatChart_injective I J
    intro q
    change fatRealizationMap (SSet.stdSimplex.{u}.map fi ≫ F i) (standardFatSection d q) =
      fatRealizationMap (SSet.stdSimplex.{u}.map fj ≫ F j) (standardFatSection d q)
    rw [fatRealizationMap_comp,fatRealizationMap_comp,standardFatSection_naturality_mono,
      standardFatSection_naturality_mono,←geom i,←geom j,←toTopMap_comp_point,←toTopMap_comp_point,fir,fjr]
  have pi : toTopMap fi p=pullbackDeletedVertex i ⟨v.coord,hi⟩ := by
    apply toTopMap_injective_of_mono (δ i)
    rw [push_pullbackDeletedVertex,←toTopMap_comp_point,fir,rp]
  have pj : toTopMap fj p=pullbackDeletedVertex j ⟨v.coord,hj⟩ := by
    apply toTopMap_injective_of_mono (δ j)
    rw [push_pullbackDeletedVertex,←toTopMap_comp_point,fjr,rp]
  have hs : SSet.nnToTop.map (regularSecondNerveMap (SSet.stdSimplex.{u}.map fi ≫ F i))
    (standardChartFlagLift.{u} d p) ∈ nerveCoordinateOpenStar _ (D.tag v) := by
    let A := regularSecondNerveMap (SSet.stdSimplex.{u}.map fi ≫ F i)
    let B := regularSecondNerveMap (SSet.stdSimplex.{u}.map fi) ≫ regularSecondNerveMap (F i)
    have e : A=B := by
      apply NatTrans.ext
      funext u J
      apply Functor.ext_of_iso (NatIso.ofComponents (fun _ => eqToIso rfl) (fun _ => Subsingleton.elim _ _))
      exact fun _ => rfl
    change SSet.nnToTop.map A _ ∈ _
    rw [e,SSet.nnToTop.map_comp]
    change SSet.nnToTop.map (regularSecondNerveMap (F i))
      (SSet.nnToTop.map (regularSecondNerveMap (SSet.stdSimplex.{u}.map fi)) (standardChartFlagLift d p)) ∈ _
    rw [standardChartFlagLift_natural_mono,pi,flagLift_facetEvaluation G i (F i) (geom i) ⟨v.coord,hi⟩]
    exact star
  obtain ⟨a,_,ai,aj⟩ := markedChart_starLift_overlap fi fj (F i) (F j) chartEq p
    (D.facetTag_map i v hi) (D.facetTag_map j v hj) hs
    (by rw [pi]; exact si) (by rw [pj]; exact sj)
  rw [←ai,←aj,regularFlagFaceMap_comp,regularFlagFaceMap_comp,←SSet.stdSimplex.map_comp,
    ←SSet.stdSimplex.map_comp,fir,fjr]

end SSet
