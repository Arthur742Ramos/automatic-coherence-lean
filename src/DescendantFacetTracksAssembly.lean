import DescendantFacetGeometricTrack
import FatBoundaryAttachmentHomeomorphism

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval RegularFlagCommonCarrier
universe u v

namespace RegularFlagCommonCarrier
noncomputable def projection (X : SSet.{u}) : C(Real X,SSet.toTop.obj X) :=
  X.fatToOrdinary.comp
    ⟨X.secondFlagOrderComplexHomeomorph,X.secondFlagOrderComplexHomeomorph.continuous⟩

noncomputable def projectionTrack {X : SSet.{u}} {P : Type v} [TopologicalSpace P]
    {L M : C(P,Real X)} (H : L.Homotopy M) :
    ((projection X).comp L).Homotopy
      ((SSet.toTop.map X.secondFlagOriginalLastVertex).hom.comp M) :=
  ((ContinuousMap.Homotopy.refl (projection X)).comp H).trans
    (X.secondFlagLastVertexHomotopy.compContinuousMap M)

theorem projection_natural {X Y : SSet.{u}} (f : X ⟶ Y) (p : Real X) :
    projection Y (SSet.toTop.map (regularSecondNerveMap f) p) =
      SSet.toTop.map f (projection X p) := by
  change Y.fatToOrdinary (Y.secondFlagOrderComplexHomeomorph (SSet.toTop.map (regularSecondNerveMap f) p)) =
    SSet.toTop.map f (X.fatToOrdinary (X.secondFlagOrderComplexHomeomorph p))
  rw [secondFlagOrderComplexHomeomorph_natural]
  exact fatToOrdinary_map f _

theorem projectionTrack_natural {X Y : SSet.{u}} {P Q : Type v}
    [TopologicalSpace P] [TopologicalSpace Q]
    {L M : C(P,Real X)} {L' M' : C(Q,Real Y)}
    (H : L.Homotopy M) (K : L'.Homotopy M') (f : X ⟶ Y) (x : P) (y : Q)
    (first : ∀ t : I, SSet.toTop.map (regularSecondNerveMap f) (H (t,x))=K (t,y))
    (last : SSet.toTop.map (regularSecondNerveMap f) (M x)=M' y) (t : I) :
    SSet.toTop.map f (projectionTrack H (t,x))=projectionTrack K (t,y) := by
  unfold projectionTrack
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · change SSet.toTop.map f (projection X (H (_,x)))=projection Y (K (_,y))
    rw [←first,projection_natural]
  · change SSet.toTop.map f (X.secondFlagLastVertexHomotopy (_,M x)) =
      Y.secondFlagLastVertexHomotopy (_,M' y)
    rw [←last,secondFlagLastVertexHomotopy_natural]

end RegularFlagCommonCarrier

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

noncomputable def globalStart :
    C(SSet.toTop.obj D.source,Real X) := (continuousLabels (X:=X) (G:=G)).comp D.coordinateMap
noncomputable def globalEnd :
    C(SSet.toTop.obj D.source,Real X) := (SSet.toTop.map D.globalLabels).hom
noncomputable def facetStart (i : Fin (m+2)) :
    C(SSet.toTop.obj (D.sourceFacet i).toSSet,Real (StdBlockSimplex.{u} m)) :=
  (standardChartFlagLift.{u} m).comp (D.facetCoordinates i)
noncomputable def facetEnd (i : Fin (m+2)) :
    C(SSet.toTop.obj (D.sourceFacet i).toSSet,Real (StdBlockSimplex.{u} m)) :=
  (SSet.toTop.map (D.facetLabels i)).hom

/-- There is a single global approximation track whose restriction
to each literal facet is the image of a track in the exact original
standard facet, with its original coface coordinates retained.
The boundary still moves within those facets at this stage. -/
theorem projected_tracks_factor_facets
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    ∃ (H : ((projection X).comp D.globalStart).Homotopy
        ((SSet.toTop.map X.secondFlagOriginalLastVertex).hom.comp D.globalEnd))
       (K : ∀ i : Fin (m+2),
        ((projection (StdBlockSimplex.{u} m)).comp (D.facetStart i)).Homotopy
          ((SSet.toTop.map (StdBlockSimplex.{u} m).secondFlagOriginalLastVertex).hom.comp (D.facetEnd i))),
      ∀ (i : Fin (m+2)) (t : I) (p : SSet.toTop.obj (D.sourceFacet i).toSSet),
        H (t,D.facetInclusion i p)=SSet.toTop.map (F i) (K i (t,p)) := by
  classical
  let L := continuousLabels (X:=X) (G:=G)
  letI := toTopObj_compact (SimplexCategory.mk (m+1))
  obtain ⟨h,hm⟩ := relative_blend_of_compact_stock D.globalStart D.globalEnd ∅
    (Set.range L) (isCompact_range L.continuous) (fun _ ⟨z,h⟩ => ⟨D.coordinateMap z,h⟩)
    D.common_carrier (by simp)
  letI := toTopObj_compact (SimplexCategory.mk m)
  have exists_k (i : Fin (m+2)) := relative_blend_of_compact_stock (D.facetStart i) (D.facetEnd i) ∅
    (Set.range (standardChartFlagLift.{u} m)) (isCompact_range (standardChartFlagLift.{u} m).continuous)
    (fun _ ⟨z,h⟩ => ⟨D.facetCoordinates i z,h⟩) (D.local_common_carrier i) (by simp)
  choose ks km using exists_k
  refine ⟨projectionTrack h.toHomotopy,fun i => projectionTrack (ks i).toHomotopy,?_⟩
  intro i t p
  apply (projectionTrack_natural (ks i).toHomotopy h.toHomotopy (F i) p (D.facetInclusion i p)
    ?_ (D.facet_label_track_end i p) t).symm
  intro s
  obtain ⟨w⟩ := D.local_common_carrier i p
  exact blend_natural (ks i) h (km i) hm (F i) p (D.facetInclusion i p)
    (D.facet_label_track_start geom i p) (D.facet_label_track_end i p) w s

end ExactFacetSubdivisionTags
end SSet
