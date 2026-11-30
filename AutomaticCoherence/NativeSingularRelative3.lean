module

public import Mathlib
public import AutomaticCoherence.SingularRelativeTetrahedra

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

private theorem singular_map_point {Y : TopCat.{u}} {a b : SimplexCategory} (f : a ⟶ b)
    (u : (TopCat.nnToSSet.obj Y).obj (op b)) (z : a.toTopObj) :
    Y.nnToSSetObjEquiv (op a) ((TopCat.nnToSSet.obj Y).map f.op u) z =
      Y.nnToSSetObjEquiv (op b) u (SimplexCategory.toTopMap f z) := rfl

theorem KanComplex.triangleOfTrack_realizedPath2 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    triangleOfTrack (K.realizedPath2 η) =
      K.toSimplicialSet.characteristicMap 2 η.simplex :=
  (triangleOfTrack_unique _ _ (fun z => (K.realizedPath2_apply η z).symm)).symm

private theorem fullyDegenerate2_characteristic (K : KanComplex) (b : K.Obj)
    (z : (SimplexCategory.mk 2).toTopObj) :
    K.toSimplicialSet.characteristicMap 2 (K.reflPath2 (K.reflPath b)).simplex z =
      K.toSimplicialSet.realizedVertex b := by
  let S := K.toSimplicialSet
  have h := S.characteristicMap_degen 1 (1 : Fin 2) (K.degen 0 0 b) z
  change S.characteristicMap 2 (K.reflPath2 (K.reflPath b)).simplex z = _ at h
  rw [h]
  have h' := S.characteristicMap_degen 0 (0 : Fin 1) b
    (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) z)
  change S.characteristicMap 1 (K.degen 0 0 b)
    (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) z) = _ at h'
  rw [h']
  apply congrArg (S.characteristicMap 0 b)
  apply Subsingleton.elim

/-- The exact reverse geometry lives in the singular complex: a relative
continuous homotopy between two original realized tracks yields one
genuine singular tetrahedron with the four exact Path3 unit-image faces. -/
theorem KanComplex.singularUnit_has_tetrahedron_of_relative_tracks (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} {η θ : K.Path2 p q}
    (R : (K.realizedPath2 η).toContinuousMap.HomotopyRel
      (K.realizedPath2 θ).toContinuousMap trackBoundary) :
    let S := K.toSimplicialSet
    let U := nnSSetTopAdj.unit.app S.ordinary
    ∃ T : (TopCat.nnToSSet.obj S.realization).obj (op (SimplexCategory.mk 3)),
      (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ (2 : Fin 4)).op T =
        U.app _ ((S.ordinaryDegree 2).symm η.simplex) ∧
      (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ (1 : Fin 4)).op T =
        U.app _ ((S.ordinaryDegree 2).symm θ.simplex) ∧
      (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ (3 : Fin 4)).op T =
        U.app _ ((S.ordinaryDegree 2).symm (K.reflPath2 p).simplex) ∧
      (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ (0 : Fin 4)).op T =
        U.app _ ((S.ordinaryDegree 2).symm (K.reflPath2 (K.reflPath b)).simplex) ∧
      ∀ z, S.realization.nnToSSetObjEquiv _ T (tetraTrackCone z) = R z := by
  let S := K.toSimplicialSet
  let T := (S.realization.nnToSSetObjEquiv (op (SimplexCategory.mk 3))).symm
    (tetrahedronOfRelativeTrack R)
  have hT : S.realization.nnToSSetObjEquiv (op (SimplexCategory.mk 3)) T =
      tetrahedronOfRelativeTrack R := Equiv.apply_symm_apply _ _
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · apply (S.realization.nnToSSetObjEquiv _).injective
    ext x
    rw [singular_map_point,hT,S.singularUnit_characteristic,
      tetrahedronOfRelativeTrack_face2,K.triangleOfTrack_realizedPath2]
  · apply (S.realization.nnToSSetObjEquiv _).injective
    ext x
    rw [singular_map_point,hT,S.singularUnit_characteristic,
      tetrahedronOfRelativeTrack_face1,K.triangleOfTrack_realizedPath2]
  · apply (S.realization.nnToSSetObjEquiv _).injective
    ext x
    rw [singular_map_point,hT,S.singularUnit_characteristic,tetrahedronOfRelativeTrack_face3]
    have h := S.characteristicMap_degen 1 (1 : Fin 2) p.simplex x
    change S.characteristicMap 2 (K.reflPath2 p).simplex x = _ at h
    rw [h]
    let y := SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) x
    change S.characteristicMap 1 p.simplex
      (edgeParameter (unitInterval.symm (SimplexCategory.toTopObjOneHomeo y))) =
      S.characteristicMap 1 p.simplex y
    unfold edgeParameter
    rw [unitInterval.symm_symm,SimplexCategory.toTopObjOneHomeo.symm_apply_apply]
  · apply (S.realization.nnToSSetObjEquiv _).injective
    ext x
    rw [singular_map_point,hT,S.singularUnit_characteristic,tetrahedronOfRelativeTrack_face0]
    exact (fullyDegenerate2_characteristic K b x).symm
  · intro z
    rw [hT,tetrahedronOfRelativeTrack_eval]

end HigherLambdaModel.Lambda.ExtensionalKan
