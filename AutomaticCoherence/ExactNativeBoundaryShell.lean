module

public import Mathlib
public import AutomaticCoherence.FacetOverlapPositions

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

/-- The genuine ordinary coface viewed as a map into the true
simplicial boundary. Its literal ordinal never collapses. -/
def standardCofaceToBoundary {m : Nat} (i : Fin (m+2)) :
    StdBlockSimplex.{u} m ⟶ (SSet.boundary.{u} (m+1)).toSSet where
  app a := ↾fun x => ⟨(SSet.stdSimplex.{u}.map (δ i)).app a x,fun h => by
    obtain ⟨j,hj⟩ := h i
    exact Fin.succAbove_ne i _ hj⟩
  naturality _ _ _ := rfl

theorem standardCofaceToBoundary_inclusion {m : Nat} (i : Fin (m+2)) :
    standardCofaceToBoundary.{u} i ≫ (SSet.boundary.{u} (m+1)).ι = SSet.stdSimplex.{u}.map (δ i) :=
  rfl

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

theorem geomEq (i : Fin (m+2)) {a : SimplexCategoryᵒᵖ}
    (p : (D.sourceFacet i).toSSet.obj a) (j : Fin (a.unop.len+1)) :
    ∃ t, ∃ _ : Descendant ({i}ᶜ : Finset (Fin (m+2))) (k+1) t,
      (p.val.down.val j).val∈t := by
  obtain ⟨t,dt,mem⟩ := p.property
  exact ⟨t,dt,mem j⟩


theorem sourceFacet_common_ambient_flags
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    {a : SimplexCategoryᵒᵖ} (p : D.source.obj a) (i j : Fin (m+2))
    (hi : p∈(D.sourceFacet i).obj a) (hj : p∈(D.sourceFacet j).obj a) :
    (regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ i))).app a
      ((D.facetLabels i).app a ⟨p,hi⟩) =
    (regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ j))).app a
      ((D.facetLabels j).app a ⟨p,hj⟩) := by
  let U := (regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ i))).app a
      ((D.facetLabels i).app a ⟨p,hi⟩)
  let V := (regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ j))).app a
      ((D.facetLabels j).app a ⟨p,hj⟩)
  have E (w : Fin (a.unop.len+1)) : U.obj w=V.obj w := by
    let v := p.down.val w
    obtain ⟨ti,di,vi⟩ := D.geomEq i ⟨p,hi⟩ w
    obtain ⟨tj,dj,vj⟩ := D.geomEq j ⟨p,hj⟩ w
    have zi : v.coord.val i=0 := standardCell_on_deleted_vertex i di (v.coord_mem vi)
    have zj : v.coord.val j=0 := standardCell_on_deleted_vertex j dj (v.coord_mem vj)
    change regularFlagFaceMap (SSet.stdSimplex.{u}.map (δ i)) (D.facetTag i v zi) =
      regularFlagFaceMap (SSet.stdSimplex.{u}.map (δ j)) (D.facetTag j v zj)
    exact D.facetTag_ambient_overlap geom i j v zi zj
      (D.facetStar i ti di v vi v.coord (v.coord_mem vi))
      (D.facetStar j tj dj v vj v.coord (v.coord_mem vj))
      (D.star _ ti di v vi v.coord (v.coord_mem vi))
  let I : U ≅ V := NatIso.ofComponents (fun w => eqToIso (E w)) (fun _ => Subsingleton.elim _ _)
  exact Functor.ext_of_iso I E

/-- Boundary subcomplex on the same ordered grid, containing exactly
the union of true original facet descendants. -/
def sourceBoundary : D.source.Subcomplex where
  obj a := {p | ∃ i : Fin (m+2), p ∈ (D.sourceFacet i).obj a}
  map g := by
    rintro p ⟨i,hi⟩
    exact ⟨i,(D.sourceFacet i).map g hi⟩

def sourceFacetBoundaryInc (i : Fin (m+2)) :
    (D.sourceFacet i).toSSet ⟶ D.sourceBoundary.toSSet where
  app _ := ↾fun p => ⟨p.val,⟨i,p.property⟩⟩
  naturality _ _ _ := rfl

noncomputable def localBoundary (i : Fin (m+2)) :
    (D.sourceFacet i).toSSet ⟶ (SSet.boundary.{u} (m+1)).toSSet :=
  D.facetLabels i ≫ (StdBlockSimplex.{u} m).secondFlagOriginalLastVertex ≫ standardCofaceToBoundary i

theorem localBoundary_agree
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    {a : SimplexCategoryᵒᵖ} (p : D.source.obj a) (i j : Fin (m+2))
    (hi : p∈(D.sourceFacet i).obj a) (hj : p∈(D.sourceFacet j).obj a) :
    (D.localBoundary i).app a ⟨p,hi⟩ = (D.localBoundary j).app a ⟨p,hj⟩ := by
  apply Subtype.ext
  have L (x : Fin (m+2)) :
      D.localBoundary x ≫ (SSet.boundary.{u} (m+1)).ι =
      D.facetLabels x ≫ regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ x)) ≫
        (StdBlockSimplex.{u} (m+1)).secondFlagOriginalLastVertex := by
    unfold localBoundary
    simp only [Category.assoc,standardCofaceToBoundary_inclusion,secondFlagOriginalLastVertex_natural]
  let Li := ConcreteCategory.congr_hom (NatTrans.congr_app (L i) a) ⟨p,hi⟩
  let Lj := ConcreteCategory.congr_hom (NatTrans.congr_app (L j) a) ⟨p,hj⟩
  change ((D.localBoundary i ≫ (SSet.boundary.{u} (m+1)).ι).app a ⟨p,hi⟩) =
    ((D.localBoundary j ≫ (SSet.boundary.{u} (m+1)).ι).app a ⟨p,hj⟩)
  have eq := congrArg ((StdBlockSimplex.{u} (m+1)).secondFlagOriginalLastVertex.app a)
    (D.sourceFacet_common_ambient_flags geom p i j hi hj)
  exact Li.trans (eq.trans Lj.symm)

noncomputable def shellApp (a : SimplexCategoryᵒᵖ) (p : D.sourceBoundary.toSSet.obj a) :
    (SSet.boundary.{u} (m+1)).toSSet.obj a :=
  (D.localBoundary p.property.choose).app a ⟨p.val,p.property.choose_spec⟩

theorem shellApp_eq
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    {a : SimplexCategoryᵒᵖ} (p : D.sourceBoundary.toSSet.obj a) (i : Fin (m+2))
    (hi : p.val∈(D.sourceFacet i).obj a) :
    D.shellApp a p=(D.localBoundary i).app a ⟨p.val,hi⟩ :=
  D.localBoundary_agree geom p.val p.property.choose i p.property.choose_spec hi

/-- The marked facet lifts glue strictly into the TRUE unrefined
standard simplex boundary. This comparison retains the actual
coface inclusions, including when the original target chart labels
coincide or themselves degenerate. -/
noncomputable def shellLabels
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    D.sourceBoundary.toSSet ⟶ (SSet.boundary.{u} (m+1)).toSSet where
  app a := ↾D.shellApp a
  naturality a b f := by
    ext p : 3
    obtain ⟨i,hi⟩ := p.property
    have hm : (D.sourceBoundary.toSSet.map f p).val∈(D.sourceFacet i).obj b :=
      (D.sourceFacet i).map f hi
    change D.shellApp b (D.sourceBoundary.toSSet.map f p) =
      (SSet.boundary.{u} (m+1)).toSSet.map f (D.shellApp a p)
    rw [D.shellApp_eq geom _ i hm,D.shellApp_eq geom _ i hi]
    have := NatTrans.naturality_apply (D.localBoundary i) f ⟨p.val,hi⟩
    exact (congrArg _ (Subtype.ext rfl)).trans this

theorem shellLabels_facet
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (i : Fin (m+2)) :
    D.sourceFacetBoundaryInc i ≫ D.shellLabels geom = D.localBoundary i := by
  apply NatTrans.ext
  funext a
  ext p
  change D.shellApp a ((D.sourceFacetBoundaryInc i).app a p) = (D.localBoundary i).app a p
  exact D.shellApp_eq geom _ i p.property

/-- If the specified original facets form one native shell, then the
native labelled grid has that exact shell as its boundary *after the
checked standard boundary comparison*. This still does not erase the
subdivision or claim one original native simplex. -/
theorem nativeLabels_factor_shell
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))
    (orig : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (faced : ∀ i, standardCofaceToBoundary.{u} i≫orig=F i) :
    D.sourceBoundary.ι ≫ D.nativeLabels = D.shellLabels geom ≫ orig := by
  apply NatTrans.ext
  funext a
  ext p
  obtain ⟨i,hi⟩ := p.property
  change D.nativeLabels.app a p.val=orig.app a (D.shellApp a p)
  rw [D.shellApp_eq geom _ i hi]
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (D.nativeLabels_factor_facet i) a) ⟨p.val,hi⟩
  change D.nativeLabels.app a p.val =
    (D.facetLabels i ≫ (StdBlockSimplex.{u} m).secondFlagOriginalLastVertex ≫ F i).app a ⟨p.val,hi⟩ at h1
  rw [h1]
  change (D.facetLabels i ≫ (StdBlockSimplex.{u} m).secondFlagOriginalLastVertex ≫ F i).app a ⟨p.val,hi⟩ =
    (D.localBoundary i ≫ orig).app a ⟨p.val,hi⟩
  unfold localBoundary
  simp only [Category.assoc,faced]

end ExactFacetSubdivisionTags
end SSet
