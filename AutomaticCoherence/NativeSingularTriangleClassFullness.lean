module

public import Mathlib
public import AutomaticCoherence.NativeTriangleFatDiskClass
public import AutomaticCoherence.SingularUnitFatClassLift
public import AutomaticCoherence.NativeOrdinaryKan
public import AutomaticCoherence.NativeRealizedTrackReflection

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval
universe u

theorem realizedStandardMap_chart {X : SSet.{u}} {n : Nat}
    (F : StdBlockSimplex.{u} n ⟶ X) :
    realizedStandardMap F =
      X.characteristicMapAt (mk n) (F.app (op (mk n)) (stdBlockLabel (𝟙 _))) := by
  apply ContinuousMap.ext
  intro p
  change SSet.nnToTop.map F ((StdBlockSimplex.{u} n).characteristicMapAt _ (stdBlockLabel (𝟙 _)) p)=_
  erw [characteristicMapAt_map]

/-- A singular disk with three literal original native faces is
homotopic RELATIVE TO THE WHOLE STANDARD BOUNDARY to one actual
native Kan triangle with precisely those original faces. -/
theorem singularUnit_triangle_class_full (X : SSet.{u}) [SSet.KanComplex X]
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk 2)))
    (label : Fin 3 → X.obj (op (mk 1)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ N : X.obj (op (mk 2)), (∀ i, X.map (δ i).op N=label i) ∧
      Nonempty (((SSet.nnToTop.obj X).nnToSSetObjEquiv _ T).HomotopyRel
        (X.characteristicMapAt (mk 2) N) (simplexCoordinateBoundary 2)) := by
  obtain ⟨G,geom,⟨rel⟩⟩ := X.singularUnit_has_exact_fat_track_lift T label faces
  let shell := X.singularUnitBoundaryLift T label faces
  let F (i : Fin 3) : StdBlockSimplex.{u} 1 ⟶ X := standardCofaceToBoundary i ≫ shell
  have geom' (i : Fin 3) (p : (mk 1).toTopObj) :
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} 1 p) := by
    change G (toTopMap (δ i) p)=fatRealizationMap (F i)
      ((StdBlockSimplex.{u} 1).fatCharacteristic (stdBlockLabel (𝟙 _)) p)
    erw [geom,fatRealizationMap_chart]
    have app : (F i).app (op (mk 1)) (stdBlockLabel (𝟙 _)) = label i := by
      have coface_eval : (standardCofaceToBoundary.{u} i).app (op (mk 1)) (stdBlockLabel (𝟙 _)) =
          standardBoundaryFacet i := by
        apply Subtype.ext
        apply stdSimplex.objEquiv.injective
        exact Category.id_comp (δ i)
      change shell.app _ ((standardCofaceToBoundary.{u} i).app _ (stdBlockLabel (𝟙 _)))=_
      rw [coface_eval]
      exact X.singularUnitBoundaryLift_facet T label faces i
    rw [app]
  obtain ⟨N,eq,⟨h⟩⟩ := NativeTriangleDescendants.fat_disk_class_full G F geom' shell (fun _ => rfl)
  let top := stdBlockLabel.{u} (𝟙 (mk 2))
  refine ⟨N.app _ top,?_,⟨(rel.trans h).cast rfl (realizedStandardMap_chart N)⟩⟩
  intro i
  have nat := ConcreteCategory.congr_hom (N.naturality (δ i).op) top
  have fac : (Δ[2] : SSet.{u}).map (δ i).op top=(standardBoundaryFacet i).val := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id (δ i)
  have edge := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op (mk 1))) (standardBoundaryFacet i)
  change N.app _ (standardBoundaryFacet i).val=shell.app _ (standardBoundaryFacet i) at edge
  change N.app _ ((Δ[2] : SSet.{u}).map (δ i).op top)=X.map (δ i).op (N.app _ top) at nat
  rw [←nat,fac,edge]
  exact X.singularUnitBoundaryLift_facet T label faces i

end SSet

namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory unitInterval

theorem path2Cone_maps_trackBoundary (z : I×I) (h : z∈trackBoundary) :
    path2Cone z ∈ SSet.simplexCoordinateBoundary 2 := by
  obtain ⟨s,t⟩ := z
  change s=0 ∨ s=1 ∨ t=0 ∨ t=1 at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨2,(congrArg (fun p : (SimplexCategory.mk 2).toTopObj => p.val 2) (path2Cone_atSource t)).trans
      (topFace_omitted 2 (edgeParameter t))⟩
  · exact ⟨1,(congrArg (fun p : (SimplexCategory.mk 2).toTopObj => p.val 1) (path2Cone_atTarget t)).trans
      (topFace_omitted 1 (edgeParameter t))⟩
  · refine ⟨1,?_⟩
    rw [path2Cone_atStart,path2Cone_atTarget]
    exact topFace_omitted 1 _
  · exact ⟨0,path2Cone_atEnd s⟩

/-- Every genuine topological track between the two *literal original
realized edges* is represented by an actual original native Path2,
up to a genuine homotopy fixed on all four sides of the track square. -/
theorem KanComplex.realizedPath2_class_full (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b}
    (H : Path.Homotopy (K.realizedEdge p) (K.realizedEdge q)) :
    ∃ η : K.Path2 p q, Nonempty (H.toContinuousMap.HomotopyRel
      (K.realizedPath2 η).toContinuousMap trackBoundary) := by
  let S := K.toSimplicialSet
  let X := S.ordinary
  letI : SSet.KanComplex X := K.ordinary_kan
  obtain ⟨T,h2,h1,h0,eval⟩ := K.singularUnit_has_triangle_of_realized_track H
  let native : Fin 3 → S.Simplex 1 := ![K.degen 0 0 b,q.simplex,p.simplex]
  let label (i : Fin 3) := (S.ordinaryDegree 1).symm (native i)
  have faces (i : Fin 3) : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨N,nn,⟨R⟩⟩ := X.singularUnit_triangle_class_full T label faces
  have nativeFaces (i : Fin 3) : K.face 1 i.val (S.ordinaryDegree 2 N)=native i := by
    change S.face 1 i.val (S.ordinaryDegree 2 N)=native i
    rw [←S.ordinary_face,nn]
    exact (S.ordinaryDegree 1).apply_symm_apply _
  let η : K.Path2 p q := ⟨S.ordinaryDegree 2 N,nativeFaces 0,nativeFaces 1,nativeFaces 2⟩
  let B := R.toHomotopy.compContinuousMap path2Cone
  have first : ((S.realization.nnToSSetObjEquiv _ T).comp path2Cone)=H.toContinuousMap := by
    apply ContinuousMap.ext
    exact eval
  have last : (X.characteristicMapAt (SimplexCategory.mk 2) N).comp path2Cone=(K.realizedPath2 η).toContinuousMap := by
    apply ContinuousMap.ext
    intro z
    change X.characteristicMapAt (SimplexCategory.mk 2) N (path2Cone z)=K.realizedPath2 η z
    rw [K.realizedPath2_apply]
    have e : (S.ordinaryDegree 2).symm η.simplex=N := (S.ordinaryDegree 2).symm_apply_apply N
    have rep := (X.realizationUnit_characteristic 2 N).symm.trans (by
      change S.realization.nnToSSetObjEquiv _ ((nnSSetTopAdj.unit.app S.ordinary).app
        (op (SimplexCategory.mk 2)) N)=S.characteristicMap 2 η.simplex
      erw [←e,S.singularUnit_characteristic])
    exact congrFun (congrArg DFunLike.coe rep) (path2Cone z)
  refine ⟨η,⟨⟨B.cast first last,?_⟩⟩⟩
  intro t z hz
  change R (t,path2Cone z)=H z
  rw [R.eq_fst t (path2Cone_maps_trackBoundary z hz)]
  exact eval z

/-- The *actual* fixed-edge class map is surjective, without changing
either geometric edge or passing to singular edge representatives. -/
theorem KanComplex.realizedTrackClass_surjective (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} :
    Function.Surjective (@KanComplex.realizedTrackClass K a b p q) := by
  intro h
  refine Quotient.inductionOn h ?_
  intro H
  obtain ⟨η,R⟩ := K.realizedPath2_class_full H
  refine ⟨VerticalClasses.ofPath2 K η,?_⟩
  change GeometricTrackClasses.ofSquare (K.realizedPath2 η)=GeometricTrackClasses.ofSquare H
  exact ((GeometricTrackClasses.equal_iff_relative _ _).mpr R).symm

/-- Genuine native/geometric fixed-edge class bijection, i.e. both
fullness and reflection for the same literal edge representatives. -/
noncomputable def KanComplex.realizedTrackClassEquiv (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} :
    VerticalClasses.Hom K p q ≃ GeometricTrackClasses.Track (K.realizedEdge p) (K.realizedEdge q) :=
  Equiv.ofBijective _ ⟨K.realizedTrackClass_injective,K.realizedTrackClass_surjective⟩

end HigherLambdaModel.Lambda.ExtensionalKan
