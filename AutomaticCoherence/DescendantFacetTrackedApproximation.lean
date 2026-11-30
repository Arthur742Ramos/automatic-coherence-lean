module

public import Mathlib
public import AutomaticCoherence.OrderedDescendantFacetHomeomorphism
public import AutomaticCoherence.DescendantBoundaryCoordinateTrack
public import AutomaticCoherence.FacetTrackedHomotopy

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Topology
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval FacetTracked
universe u

noncomputable def realizedShellMap {X : SSet.{u}} {n : Nat} (B : (SSet.boundary.{u} n).toSSet ⟶ X) :
    C(simplexCoordinateBoundary n,SSet.nnToTop.obj X) :=
  (SSet.nnToTop.map B).hom.comp
    ⟨(standardThinBoundaryHomeomorph.{u} n).symm,(standardThinBoundaryHomeomorph.{u} n).symm.continuous⟩

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

noncomputable def boundaryCoordinateHomeomorph :
    SSet.nnToTop.obj D.sourceBoundary.toSSet ≃ₜ simplexCoordinateBoundary (m+1) := by
  let B := D.boundaryInclusion
  let H := D.coordinateHomeomorph
  let f (x : SSet.nnToTop.obj D.sourceBoundary.toSSet) : simplexCoordinateBoundary (m+1) :=
    ⟨H (B x),(D.coordinate_boundary_iff (B x)).mpr (Set.mem_range_self x)⟩
  have emb := D.sourceBoundary.realization_closedEmbedding.isEmbedding
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact emb.injective (H.injective (congrArg Subtype.val h))
    · intro q
      have h : D.coordinateMap (H.symm q.val)∈simplexCoordinateBoundary (m+1) := by
        erw [←D.coordinateHomeomorph_apply,H.apply_symm_apply]
        exact q.property
      obtain ⟨x,hx⟩ := (D.coordinate_boundary_iff (H.symm q.val)).mp h
      refine ⟨x,Subtype.ext ?_⟩
      change H (B x)=q.val
      rw [hx,H.apply_symm_apply]
  let E := Equiv.ofBijective f bij
  refine ⟨E,(H.continuous.comp B.continuous).subtype_mk _,?_⟩
  apply emb.isInducing.continuous_iff.mpr
  convert H.symm.continuous.comp continuous_subtype_val using 1
  funext q
  have eq := congrArg Subtype.val (E.apply_symm_apply q)
  exact H.injective (eq.trans (H.apply_symm_apply _).symm)

theorem boundaryCoordinateHomeomorph_comm (x : simplexCoordinateBoundary (m+1)) :
    D.boundaryInclusion (D.boundaryCoordinateHomeomorph.symm x) = D.coordinateHomeomorph.symm x.val := by
  apply D.coordinateHomeomorph.injective
  rw [D.coordinateHomeomorph.apply_symm_apply]
  exact congrArg Subtype.val (D.boundaryCoordinateHomeomorph.apply_symm_apply x)

noncomputable def projectedFatMap (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (faced : ∀ i, standardCofaceToBoundary.{u} i≫shell=F i) :
    FacetTracked.Map (realizedShellMap shell) where
  whole := X.fatToOrdinary.comp G
  boundary := ContinuousMap.id _
  marked x := by
    obtain ⟨i,hi⟩ := x.property
    obtain ⟨p,eq⟩ := topFace_image i x.val hi
    let q := standardThinSection.{u} m p
    have coface : (standardThinBoundaryHomeomorph.{u} (m+1)).symm x =
        SSet.nnToTop.map (standardCofaceToBoundary.{u} i) q := by
      apply (standardThinBoundaryHomeomorph.{u} (m+1)).injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext
      change x.val = standardThinProjection.{u} (m+1)
        (SSet.nnToTop.map (SSet.boundary.{u} (m+1)).ι (SSet.nnToTop.map (standardCofaceToBoundary.{u} i) q))
      have e := congrArg (fun v => SSet.nnToTop.map v q) (standardCofaceToBoundary_inclusion i)
      simp only [Functor.map_comp] at e
      change SSet.nnToTop.map (SSet.boundary.{u} (m+1)).ι
        (SSet.nnToTop.map (standardCofaceToBoundary.{u} i) q) =
        SSet.nnToTop.map (SSet.stdSimplex.{u}.map (δ i)) q at e
      rw [e,standardThinProjection_map,standardThinProjection_section,eq]
    change X.fatToOrdinary (G x.val) = SSet.nnToTop.map shell ((standardThinBoundaryHomeomorph.{u} (m+1)).symm x)
    rw [coface,←eq,geom,fatToOrdinary_map,←faced i,Functor.map_comp]
    rfl
  facetwise := fun _ _ h => h

/-- The geometric approximation is now a facet-tracked comparison
on the original domain, with the native labelled grid reparametrized
by its checked actual triangulation homeomorphism. -/
theorem approximate_facet_track
    (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (faced : ∀ i, standardCofaceToBoundary.{u} i≫shell=F i) :
    ∃ out : FacetTracked.Map (realizedShellMap shell),
      Nonempty (FacetTracked.Track (projectedFatMap shell geom faced) out) ∧
      (∀ x, out.whole x=SSet.nnToTop.map D.nativeLabels (D.coordinateHomeomorph.symm x)) ∧
      (∀ x, out.boundary x=(standardThinBoundaryHomeomorph.{u} (m+1))
        (SSet.nnToTop.map (D.shellLabels geom) (D.boundaryCoordinateHomeomorph.symm x))) := by
  obtain ⟨H,L,start,finish,legal,facet,factor⟩ := D.native_approximation_with_lifted_boundary geom
  let P := (SimplexCategory.mk (m+1)).toTopObj
  let A := simplexCoordinateBoundary (m+1)
  let geo := D.coordinateHomeomorph
  let bd := D.boundaryCoordinateHomeomorph
  let wholeParam : C(I×P,I×SSet.nnToTop.obj D.source) :=
    ⟨fun p => (p.1,geo.symm p.2),continuous_fst.prodMk (geo.symm.continuous.comp continuous_snd)⟩
  let boundaryParam : C(I×A,I×SSet.nnToTop.obj D.sourceBoundary.toSSet) :=
    ⟨fun p => (p.1,bd.symm p.2),continuous_fst.prodMk (bd.symm.continuous.comp continuous_snd)⟩
  let T := H.toContinuousMap.comp wholeParam
  let B : C(I×A,A) := ⟨fun p => ⟨L (boundaryParam p),legal _ _⟩,
    (L.continuous.comp boundaryParam.continuous).subtype_mk _⟩
  have starts (x : A) : B (0,x)=x := by
    apply Subtype.ext
    change L (0,bd.symm x)=x.val
    erw [start,D.boundaryCoordinateHomeomorph_comm,←D.coordinateHomeomorph_apply,geo.apply_symm_apply]
  have facetwise (t : I) (x : A) (i : Fin (m+2)) (hx : x.val.val i=0) :
      (B (t,x)).val.val i=0 := by
    have s : (D.coordinateMap (D.coordinateHomeomorph.symm x.val)).val i=0 := by
      erw [←D.coordinateHomeomorph_apply,D.coordinateHomeomorph.apply_symm_apply]
      exact hx
    obtain ⟨q,hq⟩ := (D.coordinate_facet_iff _ i).mp s
    have r : D.facetToBoundary i q=bd.symm x := by
      apply D.sourceBoundary.realization_closedEmbedding.isEmbedding.injective
      change D.boundaryInclusion (D.facetToBoundary i q)=D.boundaryInclusion (bd.symm x)
      rw [D.facetToBoundary_comp,D.boundaryCoordinateHomeomorph_comm,hq]
    change (L (t,bd.symm x)).val i=0
    rw [←r]
    exact facet i t q
  have factorization (t : I) (x : A) : T (t,x.val)=realizedShellMap shell (B (t,x)) := by
    change H (t,D.coordinateHomeomorph.symm x.val)=_
    rw [←D.boundaryCoordinateHomeomorph_comm]
    exact factor shell faced t (bd.symm x) _
  let out : FacetTracked.Map (realizedShellMap shell) :=
    ⟨T.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩,
      B.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩,
      factorization 1,fun x => facetwise 1 x⟩
  refine ⟨out,⟨⟨⟨T,?_,fun x => rfl⟩,⟨B,starts,fun x => rfl⟩,
    factorization,facetwise⟩⟩,?_,?_⟩
  · intro x
    change H (0,D.coordinateHomeomorph.symm x)=X.fatToOrdinary (G x)
    rw [H.apply_zero]
    change X.fatToOrdinary (X.secondFlagOrderComplexHomeomorph
      (X.secondFlagOrderComplexHomeomorph.symm
        (G (D.coordinateMap (D.coordinateHomeomorph.symm x)))))=_
    erw [X.secondFlagOrderComplexHomeomorph.apply_symm_apply,←D.coordinateHomeomorph_apply,
      D.coordinateHomeomorph.apply_symm_apply]
  · intro x
    change H (1,D.coordinateHomeomorph.symm x) = _
    rw [H.apply_one]
    change SSet.nnToTop.map X.secondFlagOriginalLastVertex
      (SSet.nnToTop.map D.globalLabels (D.coordinateHomeomorph.symm x)) = SSet.nnToTop.map D.nativeLabels _
    rw [nativeLabels,Functor.map_comp]
    rfl
  · intro x
    apply Subtype.ext
    exact finish (bd.symm x)

end ExactFacetSubdivisionTags
end SSet
