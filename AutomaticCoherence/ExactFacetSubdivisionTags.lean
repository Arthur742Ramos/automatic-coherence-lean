module

public import Mathlib
public import AutomaticCoherence.SubdivisionLiteralFacets

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

/-- Exact global and pulled-back facet star labels on the same
geometric domain subdivision. Facet tags are chosen once per
physical source vertex and per named original coface. -/
structure ExactFacetSubdivisionTags (X : SSet.{u}) (m k : Nat)
    (G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization))
    (F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)) where
  tag : ActiveVertex (m+1) (k+1) → RegularFlagFace X
  star : ∀ (s : Finset (Fin (m+2))) (t : Finset (Label (Fin (m+2)) (k+1))),
    Descendant s (k+1) t → ∀ (v : ActiveVertex (m+1) (k+1)), v.val∈t →
    ∀ z∈standardCell (m+1) (k+1) t,
      X.secondFlagOrderComplexHomeomorph.symm (G z) ∈ nerveCoordinateOpenStar _ (tag v)
  facetTag : ∀ (i : Fin (m+2)) (v : ActiveVertex (m+1) (k+1)),
    v.coord.val i=0 → RegularFlagFace (StdBlockSimplex.{u} m)
  facetTag_map : ∀ i v h, regularFlagFaceMap (F i) (facetTag i v h)=tag v
  facetStar : ∀ (i : Fin (m+2)) (t : Finset (Label (Fin (m+2)) (k+1)))
      (D : Descendant ({i}ᶜ : Finset (Fin (m+2))) (k+1) t)
      (v : ActiveVertex (m+1) (k+1)) (hv : v.val∈t)
      (z : (SimplexCategory.mk (m+1)).toTopObj) (hz : z∈standardCell (m+1) (k+1) t),
    standardChartFlagLift.{u} m (pullbackDeletedVertex i ⟨z,standardCell_on_deleted_vertex i D hz⟩) ∈
      nerveCoordinateOpenStar _ (facetTag i v (standardCell_on_deleted_vertex i D (v.coord_mem hv)))

private theorem flagLift_facetEvaluation {X : SSet.{u}} {m : Nat}
    (G : C((mk (m+1)).toTopObj,X.fatRealization)) (i : Fin (m+2))
    (F : StdBlockSimplex.{u} m ⟶ X)
    (geo : ∀ p : (mk m).toTopObj, G (toTopMap (δ i) p)=fatRealizationMap F (standardFatSection.{u} m p))
    (q : {z : (mk (m+1)).toTopObj // z.val i=0}) :
    SSet.nnToTop.map (regularSecondNerveMap F)
       (standardChartFlagLift.{u} m (pullbackDeletedVertex i q)) =
      X.secondFlagOrderComplexHomeomorph.symm (G q.val) := by
  apply X.secondFlagOrderComplexHomeomorph.injective
  rw [secondFlagOrderComplexHomeomorph_natural,X.secondFlagOrderComplexHomeomorph.apply_symm_apply,
    ←push_pullbackDeletedVertex i q,geo]
  apply congrArg (fatRealizationMap F)
  exact ((StdBlockSimplex.{u} m).secondFlagOrderComplexHomeomorph).apply_symm_apply _

/-- Exact boundary carrier tagging for an actual fat filling and all
its named original facets. On each closed descendant the same facet
tag survives throughout; repeated images of labels do not switch
the chosen ordinal positions inside the face. -/
theorem exact_facet_subdivision_tags (X : SSet.{u}) (m : Nat)
    (G : C((mk (m+1)).toTopObj,X.fatRealization))
    (F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X))
    (geom : ∀ (i : Fin (m+2)) (p : (mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    ∃ k : Nat, Nonempty (ExactFacetSubdivisionTags X m k G F) := by
  classical
  let S := X.secondFlagOrderComplexHomeomorph
  let GG : C((mk (m+1)).toTopObj,SSet.nnToTop.obj (RegularSecondFlagNerve X)) :=
    (⟨S.symm,S.symm.continuous⟩ : C(X.fatRealization,SSet.nnToTop.obj (RegularSecondFlagNerve X))).comp G
  obtain ⟨k,tag,star⟩ := exists_uniform_vertex_star_cover (m+1) GG
    (nerveCoordinateOpenStar (RegularFlagFace X)) (nerveCoordinateOpenStar_isOpen (RegularFlagFace X))
    (fun z => nerveCoordinateOpenStar_cover (RegularFlagFace X) (GG z))
  have atVertex (v : ActiveVertex (m+1) (k+1)) : GG v.coord ∈ nerveCoordinateOpenStar _ (tag v) := by
    obtain ⟨t,D,hv⟩ := v.property
    exact star Finset.univ t D v hv v.coord (v.coord_mem hv)
  have lift (i : Fin (m+2)) (v : ActiveVertex (m+1) (k+1)) (h : v.coord.val i=0) :
      ∃ b : RegularFlagFace (StdBlockSimplex.{u} m), regularFlagFaceMap (F i) b=tag v ∧
      standardChartFlagLift.{u} m (pullbackDeletedVertex i ⟨v.coord,h⟩) ∈ nerveCoordinateOpenStar _ b := by
    let a := standardChartFlagLift.{u} m (pullbackDeletedVertex i ⟨v.coord,h⟩)
    apply (regularSecondStar_preimage (F i) (tag v) a).mp
    rw [flagLift_facetEvaluation G i (F i) (geom i) ⟨v.coord,h⟩]
    exact atVertex v
  let b (i : Fin (m+2)) (v : ActiveVertex (m+1) (k+1)) (h : v.coord.val i=0) := (lift i v h).choose
  have bs i v h := (lift i v h).choose_spec
  refine ⟨k,⟨tag,star,b,(fun i v h => (bs i v h).1),?_⟩⟩
  intro i t D v hv z hz
  let Y := standardCell (m+1) (k+1) t
  let p : C(Y,(mk m).toTopObj) := (pullbackDeletedVertex i).comp
    ⟨fun q => ⟨q.val,standardCell_on_deleted_vertex i D q.property⟩,
      continuous_subtype_val.subtype_mk (fun q : Y => standardCell_on_deleted_vertex i D q.property)⟩
  let H : C(Y,SSet.nnToTop.obj (RegularSecondFlagNerve (StdBlockSimplex.{u} m))) :=
    (standardChartFlagLift.{u} m).comp p
  let vv : Y := ⟨v.coord,v.coord_mem hv⟩
  have con : _root_.IsPreconnected (Set.univ : Set Y) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Set.image_univ,Subtype.range_val]
    exact standardCell_preconnected (m+1) (k+1) t
  have hall (q : Y) (_ : q∈(Set.univ : Set Y)) :
      SSet.nnToTop.map (regularSecondNerveMap (F i)) (H q) ∈ nerveCoordinateOpenStar _ (tag v) := by
    change SSet.nnToTop.map (regularSecondNerveMap (F i)) (standardChartFlagLift.{u} m
      (pullbackDeletedVertex i ⟨q.val,standardCell_on_deleted_vertex i D q.property⟩)) ∈ _
    rw [flagLift_facetEvaluation G i (F i) (geom i) ⟨q.val,standardCell_on_deleted_vertex i D q.property⟩]
    exact star ({i}ᶜ) t D v hv q.val q.property
  obtain ⟨c,⟨ctag,cs⟩,_⟩ := regularSecondStar_connected_unique_lift
    (F i) (tag v) H Set.univ ⟨vv,Set.mem_univ _⟩ con hall
  have eq : c=b i v (standardCell_on_deleted_vertex i D vv.property) := by
    by_contra ne
    have cm := ctag.trans (bs i v (standardCell_on_deleted_vertex i D vv.property)).1.symm
    exact (Set.disjoint_left.mp (regularSecondStar_lifts_disjoint (F i) ne cm))
      (cs vv (Set.mem_univ _)) (bs i v (standardCell_on_deleted_vertex i D vv.property)).2
  rw [←eq]
  exact cs ⟨z,hz⟩ (Set.mem_univ _)

end SSet
