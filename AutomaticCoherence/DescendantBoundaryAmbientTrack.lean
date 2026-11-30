module

public import Mathlib
public import AutomaticCoherence.DescendantBoundaryFlagLabels
public import AutomaticCoherence.ThinStandardBoundary

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet.ExactFacetSubdivisionTags
open SimplexCategory unitInterval RegularFlagCommonCarrier
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
universe u

variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

variable (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
  G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p))

noncomputable def boundaryInclusion :
    C(SSet.nnToTop.obj D.sourceBoundary.toSSet,SSet.nnToTop.obj D.source) :=
  (SSet.nnToTop.map D.sourceBoundary.ι).hom

noncomputable def facetToBoundary (i : Fin (m+2)) :
    C(SSet.nnToTop.obj (D.sourceFacet i).toSSet,SSet.nnToTop.obj D.sourceBoundary.toSSet) :=
  (SSet.nnToTop.map (D.sourceFacetBoundaryInc i)).hom

theorem facetToBoundary_comp (i : Fin (m+2)) (x : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
    D.boundaryInclusion (D.facetToBoundary i x)=D.facetInclusion i x := by
  have E : D.sourceFacetBoundaryInc i ≫ D.sourceBoundary.ι = (D.sourceFacet i).ι := rfl
  have eq := congrArg (fun f => SSet.nnToTop.map f x) E
  dsimp only at eq
  rw [Functor.map_comp] at eq
  exact eq

theorem facetToBoundary_cover (x : SSet.nnToTop.obj D.sourceBoundary.toSSet) :
    ∃ (i : Fin (m+2)) (y : SSet.nnToTop.obj (D.sourceFacet i).toSSet), D.facetToBoundary i y=x := by
  obtain ⟨d,C,w,rfl⟩ := D.sourceBoundary.toSSet.exists_characteristic_preimage x
  obtain ⟨i,hi⟩ := C.property
  refine ⟨i,(D.sourceFacet i).toSSet.characteristicMapAt (SimplexCategory.mk d) ⟨C.val,hi⟩ w,?_⟩
  unfold facetToBoundary
  exact (characteristicMapAt_map (D.sourceFacetBoundaryInc i) _ _ _).trans (by
    congr 1)

noncomputable def ambientStart :
    C(SSet.nnToTop.obj D.sourceBoundary.toSSet,Real (StdBlockSimplex.{u} (m+1))) :=
  (standardChartFlagLift.{u} (m+1)).comp (D.coordinateMap.comp D.boundaryInclusion)

noncomputable def ambientEnd :
    C(SSet.nnToTop.obj D.sourceBoundary.toSSet,Real (StdBlockSimplex.{u} (m+1))) :=
  (SSet.nnToTop.map (D.boundaryAmbientLabels geom)).hom

theorem facet_ambient_start (i : Fin (m+2)) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
    SSet.nnToTop.map (regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ i))) (D.facetStart i z) =
      D.ambientStart (D.facetToBoundary i z) := by
  change SSet.nnToTop.map (regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ i)))
      (standardChartFlagLift.{u} m (D.facetCoordinates i z)) =
    standardChartFlagLift.{u} (m+1) (D.coordinateMap (D.boundaryInclusion (D.facetToBoundary i z)))
  rw [standardChartFlagLift_natural_mono, D.facetToBoundary_comp i z]
  apply congrArg (standardChartFlagLift.{u} (m+1))
  exact push_pullbackDeletedVertex i ⟨D.coordinateMap (D.facetInclusion i z),D.facet_coordinate_zero i z⟩

theorem facet_ambient_end (i : Fin (m+2)) (z : SSet.nnToTop.obj (D.sourceFacet i).toSSet) :
    SSet.nnToTop.map (regularSecondNerveMap (SSet.stdSimplex.{u}.map (δ i))) (D.facetEnd i z) =
      D.ambientEnd geom (D.facetToBoundary i z) := by
  have h := congrArg (fun f => SSet.nnToTop.map f z) (D.boundaryAmbientLabels_facet geom i)
  unfold facetAmbientLabels at h
  simp only [Functor.map_comp] at h
  exact h.symm

private theorem witness_relabel {Y Z : SSet.{u}} {a b : Real Y} (f : Y ⟶ Z)
    (W : Witness Y a b) :
    Nonempty (Witness Z (SSet.nnToTop.map (regularSecondNerveMap f) a)
      (SSet.nnToTop.map (regularSecondNerveMap f) b)) := by
  let C := (regularSecondNerveMap f).app (op (SimplexCategory.mk W.carrier.1)) W.carrier.2.val
  have SC : StrictMono (fun i : Fin (W.carrier.1+1) => C.obj i) := by
    intro i j h
    have h1 := (nondegenerate_regularFlag_order_strict Y W.carrier.2) h
    have D1 := RegularFlagFace.strict_dimension _ h1
    change regularFlagFaceMap f (W.carrier.2.val.obj i) < regularFlagFaceMap f (W.carrier.2.val.obj j)
    apply lt_of_le_of_ne ((regularFlagFaceMap f).monotone h1.le)
    intro e
    exact D1.ne (congrArg (fun p => (p : RegularFlagFace Z).val.dimension) e)
  have fromStrict (n : Nat) : ∀ (E : ComposableArrows (RegularFlagFace Z) n),
      StrictMono (fun i : Fin (n+1) => E.obj i) →
      E ∈ (RegularSecondFlagNerve Z).nonDegenerate n := by
    cases n with
    | zero => intro E _; erw [SSet.nonDegenerate_zero]; trivial
    | succ n =>
      intro C SC
      erw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
      intro he
      obtain ⟨i,j,h⟩ := Set.mem_iUnion.mp he
      have hi := congrArg (fun (x : ComposableArrows (RegularFlagFace Z) (n+1)) => x.obj i.castSucc) h
      have hs := congrArg (fun (x : ComposableArrows (RegularFlagFace Z) (n+1)) => x.obj i.succ) h
      change j.obj (i.predAbove i.castSucc)=C.obj i.castSucc at hi
      change j.obj (i.predAbove i.succ)=C.obj i.succ at hs
      rw [Fin.predAbove_castSucc_self] at hi
      rw [Fin.predAbove_succ_self] at hs
      exact (SC i.castSucc_lt_succ).ne (hi.symm.trans hs)
  let d : Label Z := ⟨W.carrier.1,⟨C,fromStrict W.carrier.1 C SC⟩⟩
  have e (q : (SimplexCategory.mk W.carrier.1).toTopObj) :
      SSet.nnToTop.map (regularSecondNerveMap f) (char W.carrier q)=char d q :=
    characteristicMapAt_map _ _ _ _
  exact ⟨⟨d,W.first,W.second,(e _).symm.trans (congrArg _ W.first_exact),
    (e _).symm.trans (congrArg _ W.second_exact),W.first_positive⟩⟩

theorem ambient_common_carrier (x : SSet.nnToTop.obj D.sourceBoundary.toSSet) :
    Nonempty (Witness (StdBlockSimplex.{u} (m+1)) (D.ambientStart x) (D.ambientEnd geom x)) := by
  obtain ⟨i,z,rfl⟩ := D.facetToBoundary_cover x
  obtain ⟨W⟩ := D.local_common_carrier i z
  rw [←D.facet_ambient_start i z,←D.facet_ambient_end geom i z]
  exact witness_relabel (SSet.stdSimplex.{u}.map (δ i)) W

/-- The single global interpolation has one globally continuous
boundary track in the ambient standard simplex, coherent across all
facet intersections. At every time it factors through each literal
standard coface separately. -/
theorem coherent_ambient_boundary_track :
    ∃ (H : ((projection X).comp D.globalStart).Homotopy
        ((SSet.nnToTop.map X.secondFlagOriginalLastVertex).hom.comp D.globalEnd))
       (B : ((projection (StdBlockSimplex.{u} (m+1))).comp D.ambientStart).Homotopy
        ((SSet.nnToTop.map (StdBlockSimplex.{u} (m+1)).secondFlagOriginalLastVertex).hom.comp
          (D.ambientEnd geom)))
       (K : ∀ i : Fin (m+2),
        ((projection (StdBlockSimplex.{u} m)).comp (D.facetStart i)).Homotopy
          ((SSet.nnToTop.map (StdBlockSimplex.{u} m).secondFlagOriginalLastVertex).hom.comp (D.facetEnd i))),
      ∀ (i : Fin (m+2)) (t : I) (p : SSet.nnToTop.obj (D.sourceFacet i).toSSet),
        H (t,D.facetInclusion i p)=SSet.nnToTop.map (F i) (K i (t,p)) ∧
        B (t,D.facetToBoundary i p)=SSet.nnToTop.map (SSet.stdSimplex.{u}.map (δ i)) (K i (t,p)) := by
  classical
  let L := continuousLabels (X:=X) (G:=G)
  letI := toTopObj_compact (SimplexCategory.mk (m+1))
  obtain ⟨h,hm⟩ := relative_blend_of_compact_stock D.globalStart D.globalEnd ∅
    (Set.range L) (isCompact_range L.continuous) (fun _ ⟨z,h⟩ => ⟨D.coordinateMap z,h⟩)
    D.common_carrier (by simp)
  let A := standardChartFlagLift.{u} (m+1)
  obtain ⟨b,bm⟩ := relative_blend_of_compact_stock D.ambientStart (D.ambientEnd geom) ∅
    (Set.range A) (isCompact_range A.continuous)
    (fun _ ⟨z,h⟩ => ⟨D.coordinateMap (D.boundaryInclusion z),h⟩)
    (D.ambient_common_carrier geom) (by simp)
  letI := toTopObj_compact (SimplexCategory.mk m)
  have exists_k (i : Fin (m+2)) := relative_blend_of_compact_stock (D.facetStart i) (D.facetEnd i) ∅
    (Set.range (standardChartFlagLift.{u} m)) (isCompact_range (standardChartFlagLift.{u} m).continuous)
    (fun _ ⟨z,h⟩ => ⟨D.facetCoordinates i z,h⟩) (D.local_common_carrier i) (by simp)
  choose ks km using exists_k
  refine ⟨projectionTrack h.toHomotopy,projectionTrack b.toHomotopy,
    fun i => projectionTrack (ks i).toHomotopy,?_⟩
  intro i t p
  obtain ⟨w⟩ := D.local_common_carrier i p
  constructor
  · apply (projectionTrack_natural (ks i).toHomotopy h.toHomotopy (F i) p (D.facetInclusion i p)
      ?_ (D.facet_label_track_end i p) t).symm
    intro s
    exact blend_natural (ks i) h (km i) hm (F i) p (D.facetInclusion i p)
      (D.facet_label_track_start geom i p) (D.facet_label_track_end i p) w s
  · let f := SSet.stdSimplex.{u}.map (δ i)
    apply (projectionTrack_natural (ks i).toHomotopy b.toHomotopy f p (D.facetToBoundary i p)
      ?_ (D.facet_ambient_end geom i p) t).symm
    intro s
    exact blend_natural (ks i) b (km i) bm f p (D.facetToBoundary i p)
      (D.facet_ambient_start i p) (D.facet_ambient_end geom i p) w s

end SSet.ExactFacetSubdivisionTags
