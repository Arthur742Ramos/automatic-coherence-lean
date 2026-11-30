module

public import Mathlib
public import AutomaticCoherence.NativeIntervalFatDiskClass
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

theorem realizedIntervalStandardMap_chart {X : SSet.{u}} {n : Nat}
    (F : StdBlockSimplex.{u} n ⟶ X) :
    realizedIntervalStandardMap F =
      X.characteristicMapAt (mk n) (F.app (op (mk n)) (stdBlockLabel (𝟙 _))) := by
  apply ContinuousMap.ext
  intro p
  change SSet.nnToTop.map F ((StdBlockSimplex.{u} n).characteristicMapAt _ (stdBlockLabel (𝟙 _)) p)=_
  erw [characteristicMapAt_map]

/-- A singular interval with two literal original native faces is
homotopic RELATIVE TO THE WHOLE STANDARD BOUNDARY to one actual
native Kan edge with precisely those original faces. -/
theorem singularUnit_interval_class_full (X : SSet.{u}) [SSet.KanComplex X]
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk 1)))
    (label : Fin 2 → X.obj (op (mk 0)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ N : X.obj (op (mk 1)), (∀ i, X.map (δ i).op N=label i) ∧
      Nonempty (((SSet.nnToTop.obj X).nnToSSetObjEquiv _ T).HomotopyRel
        (X.characteristicMapAt (mk 1) N) (simplexCoordinateBoundary 1)) := by
  obtain ⟨G,geom,⟨rel⟩⟩ := X.singularUnit_has_exact_fat_track_lift T label faces
  let shell := X.singularUnitBoundaryLift T label faces
  let F (i : Fin 2) : StdBlockSimplex.{u} 0 ⟶ X := standardCofaceToBoundary i ≫ shell
  have geom' (i : Fin 2) (p : (mk 0).toTopObj) :
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} 0 p) := by
    change G (toTopMap (δ i) p)=fatRealizationMap (F i)
      ((StdBlockSimplex.{u} 0).fatCharacteristic (stdBlockLabel (𝟙 _)) p)
    erw [geom,fatRealizationMap_chart]
    have app : (F i).app (op (mk 0)) (stdBlockLabel (𝟙 _)) = label i := by
      have coface_eval : (standardCofaceToBoundary.{u} i).app (op (mk 0)) (stdBlockLabel (𝟙 _)) =
          standardBoundaryFacet i := by
        apply Subtype.ext
        apply stdSimplex.objEquiv.injective
        exact Category.id_comp (δ i)
      change shell.app _ ((standardCofaceToBoundary.{u} i).app _ (stdBlockLabel (𝟙 _)))=_
      rw [coface_eval]
      exact X.singularUnitBoundaryLift_facet T label faces i
    rw [app]
  obtain ⟨N,eq,⟨h⟩⟩ := NativeIntervalDescendants.fat_interval_class_full G F geom' shell (fun _ => rfl)
  let top := stdBlockLabel.{u} (𝟙 (mk 1))
  refine ⟨N.app _ top,?_,⟨(rel.trans h).cast rfl (realizedIntervalStandardMap_chart N)⟩⟩
  intro i
  have nat := ConcreteCategory.congr_hom (N.naturality (δ i).op) top
  have fac : (Δ[1] : SSet.{u}).map (δ i).op top=(standardBoundaryFacet i).val := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id (δ i)
  have edge := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op (mk 0))) (standardBoundaryFacet i)
  change N.app _ (standardBoundaryFacet i).val=shell.app _ (standardBoundaryFacet i) at edge
  change N.app _ ((Δ[1] : SSet.{u}).map (δ i).op top)=X.map (δ i).op (N.app _ top) at nat
  rw [←nat,fac,edge]
  exact X.singularUnitBoundaryLift_facet T label faces i

end SSet


namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory unitInterval SSet

private theorem edgeParameter_boundary (s : I) (h : s∈({0,1} : Set I)) :
    edgeParameter s ∈ simplexCoordinateBoundary 1 := by
  rcases h with h|h
  · have e : s=0 := h
    rw [e,edgeParameter_zero]
    exact ⟨1,topFace_omitted _ _⟩
  · have e : s=1 := h
    rw [e,edgeParameter_one]
    exact ⟨0,topFace_omitted _ _⟩

/-- A path in the actual realization between any two specified
original native vertices is homotopic fixing both endpoints to the
realization of a single original native edge. -/
theorem KanComplex.realizedEdge_class_full (K : KanComplex) {a b : K.Obj}
    (H : _root_.Path (K.toSimplicialSet.realizedVertex a) (K.toSimplicialSet.realizedVertex b)) :
    ∃ p : K.PathSpace a b, Nonempty (Path.Homotopy H (K.realizedEdge p)) := by
  let S := K.toSimplicialSet
  let X := S.ordinary
  letI : SSet.KanComplex X := K.ordinary_kan
  let T := singularEdge S.realization H
  let native : Fin 2 → S.Obj := ![b,a]
  let label (i : Fin 2) := (S.ordinaryDegree 0).symm (native i)
  have eval (t : I) : S.realization.nnToSSetObjEquiv _ T (edgeParameter t)=H t := by
    unfold T singularEdge
    rw [Equiv.apply_symm_apply]
    change H (symm (SimplexCategory.toTopObjOneHomeo (edgeParameter t)))=H t
    rw [edgeParameter,Homeomorph.apply_symm_apply,symm_symm]
  have faces (i : Fin 2) : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i) := by
    apply (S.realization.nnToSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro z
    let zz := (default : (SimplexCategory.mk 0).toTopObj)
    have one : z=zz := Subsingleton.elim _ _
    rw [one]
    change S.realization.nnToSSetObjEquiv _ T (toTopMap (δ i) zz) =
      S.realization.nnToSSetObjEquiv _ ((nnSSetTopAdj.unit.app S.ordinary).app _
        ((S.ordinaryDegree 0).symm (native i))) zz
    erw [S.singularUnit_characteristic]
    fin_cases i
    · change S.realization.nnToSSetObjEquiv _ T (toTopMap (δ (0 : Fin 2)) zz) = S.realizedVertex b
      rw [←edgeParameter_one,eval,H.target]
    · change S.realization.nnToSSetObjEquiv _ T (toTopMap (δ (1 : Fin 2)) zz) = S.realizedVertex a
      rw [←edgeParameter_zero,eval,H.source]
  obtain ⟨N,nn,⟨R⟩⟩ := X.singularUnit_interval_class_full T label faces
  have nf (i : Fin 2) : K.face 0 i.val (S.ordinaryDegree 1 N)=native i := by
    change S.face 0 i.val (S.ordinaryDegree 1 N)=native i
    rw [←S.ordinary_face,nn]
    exact (S.ordinaryDegree 0).apply_symm_apply _
  let p : K.PathSpace a b := ⟨S.ordinaryDegree 1 N,nf 1,nf 0⟩
  let edge : C(I,(SimplexCategory.mk 1).toTopObj) := ⟨edgeParameter,SimplexCategory.toTopObjOneHomeo.symm.continuous.comp continuous_symm⟩
  let B := R.toHomotopy.compContinuousMap edge
  have first : ((S.realization.nnToSSetObjEquiv _ T).comp edge)=H.toContinuousMap := by
    apply ContinuousMap.ext
    exact eval
  have last : (X.characteristicMapAt (SimplexCategory.mk 1) N).comp edge=(K.realizedEdge p).toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    change X.characteristicMapAt (SimplexCategory.mk 1) N (edgeParameter t) =
      X.characteristicMapAt (SimplexCategory.mk 1) ((S.ordinaryDegree 1).symm (S.ordinaryDegree 1 N)) (edgeParameter t)
    rw [Equiv.symm_apply_apply]
  refine ⟨p,⟨⟨B.cast first last,?_⟩⟩⟩
  intro t z hz
  change R (t,edgeParameter z)=H z
  rw [R.eq_fst t (edgeParameter_boundary z hz)]
  exact eval z

end HigherLambdaModel.Lambda.ExtensionalKan
