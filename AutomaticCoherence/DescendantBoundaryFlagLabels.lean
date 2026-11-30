module

public import Mathlib
public import AutomaticCoherence.DescendantFacetTracksAssembly

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet.ExactFacetSubdivisionTags
open SimplexCategory RegularFlagCommonCarrier
universe u

variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)


noncomputable def facetAmbientLabels (i : Fin (m+2)) :
    (D.sourceFacet i).toSSet ⟶ RegularSecondFlagNerve (StdBlockSimplex.{u} (m+1)) :=
  D.facetLabels i ≫ regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ i))

noncomputable def ambientApp (a : SimplexCategoryᵒᵖ)
    (p : D.sourceBoundary.toSSet.obj a) :
    (RegularSecondFlagNerve (StdBlockSimplex.{u} (m+1))).obj a :=
  (D.facetAmbientLabels p.property.choose).app a ⟨p.val,p.property.choose_spec⟩

theorem ambientApp_eq
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    {a : SimplexCategoryᵒᵖ} (p : D.sourceBoundary.toSSet.obj a) (i : Fin (m+2))
    (hi : p.val∈(D.sourceFacet i).obj a) :
    D.ambientApp a p=(D.facetAmbientLabels i).app a ⟨p.val,hi⟩ :=
  sourceFacet_common_ambient_flags D geom p.val p.property.choose i p.property.choose_spec hi

/-- The marked source labels already glue before applying last-vertex,
in the actual ambient second-flag complex of the standard domain. -/
noncomputable def boundaryAmbientLabels
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    D.sourceBoundary.toSSet ⟶ RegularSecondFlagNerve (StdBlockSimplex.{u} (m+1)) where
  app a := ↾D.ambientApp a
  naturality a b f := by
    ext p : 3
    obtain ⟨i,hi⟩ := p.property
    have hm : (D.sourceBoundary.toSSet.map f p).val∈(D.sourceFacet i).obj b :=
      (D.sourceFacet i).map f hi
    change D.ambientApp b (D.sourceBoundary.toSSet.map f p) =
      (RegularSecondFlagNerve (StdBlockSimplex.{u} (m+1))).map f (D.ambientApp a p)
    rw [D.ambientApp_eq geom _ i hm,D.ambientApp_eq geom _ i hi]
    have := NatTrans.naturality_apply (D.facetAmbientLabels i) f ⟨p.val,hi⟩
    exact (congrArg _ (Subtype.ext rfl)).trans this
theorem boundaryAmbientLabels_facet
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (i : Fin (m+2)) :
    D.sourceFacetBoundaryInc i ≫ D.boundaryAmbientLabels geom = D.facetAmbientLabels i := by
  apply NatTrans.ext
  funext a
  ext p : 3
  change D.ambientApp a ((D.sourceFacetBoundaryInc i).app a p) = (D.facetAmbientLabels i).app a p
  exact D.ambientApp_eq geom ((D.sourceFacetBoundaryInc i).app a p) i p.property

theorem boundaryAmbientLabels_lastVertex
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    D.boundaryAmbientLabels geom ≫ (StdBlockSimplex.{u} (m+1)).secondFlagOriginalLastVertex =
      D.shellLabels geom ≫ (SSet.boundary.{u} (m+1)).ι := by
  apply NatTrans.ext
  funext a
  ext p : 3
  obtain ⟨i,hi⟩ := p.property
  let q : (D.sourceFacet i).toSSet.obj a := ⟨p.val,hi⟩
  change (StdBlockSimplex.{u} (m+1)).secondFlagOriginalLastVertex.app a (D.ambientApp a p) = _
  rw [D.ambientApp_eq geom p i hi]
  have h := ConcreteCategory.congr_hom (congrArg (fun v => v.app a)
    (secondFlagOriginalLastVertex_natural (SSet.stdSimplex.{u}.map (δ i))))
    ((D.facetLabels i).app a q)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (D.shellLabels_facet geom i) a) q
  change (D.shellLabels geom).app a ((D.sourceFacetBoundaryInc i).app a q) = _ at h'
  have qp : (D.sourceFacetBoundaryInc i).app a q = p := Subtype.ext rfl
  rw [qp] at h'
  change _ = (SSet.boundary.{u} (m+1)).ι.app a ((D.shellLabels geom).app a p)
  rw [h']
  exact h

end SSet.ExactFacetSubdivisionTags
