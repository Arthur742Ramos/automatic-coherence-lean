module

public import Mathlib
public import AutomaticCoherence.NativeSingularTrackQuotient
public import AutomaticCoherence.NativeSingularUnit
public import AutomaticCoherence.HigherLambdaModel.Lambda.PinchedNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The genuine realization unit as a native simplicial map, rather than
a map required to preserve any choice of horn fillers. -/
noncomputable def SimplicialSet.nativeRealizationUnit (S : SimplicialSet) :
    NativeSimplicialMap S (nativeSingularSimplicial S.realization) where
  simplex := S.characteristicMap
  face_comm := by
    intro n i hi x
    let j : Fin (n+2) := ⟨i,by omega⟩
    apply ContinuousMap.ext
    intro t
    change S.characteristicMap n (S.face n j.val x) t =
      (show C((SimplexCategory.mk n).toTopObj,S.realization) from
        (nativeSingularSimplicial S.realization).face n j.val (S.characteristicMap (n+1) x)) t
    rw [nativeSingular_face_apply]
    exact S.characteristicMap_face n j x t
  degen_comm := by
    intro n i hi x
    let j : Fin (n+1) := ⟨i,by omega⟩
    apply ContinuousMap.ext
    intro t
    change S.characteristicMap (n+1) (S.degen n j.val x) t =
      (show C((SimplexCategory.mk (n+1)).toTopObj,S.realization) from
        (nativeSingularSimplicial S.realization).degen n j.val (S.characteristicMap n x)) t
    rw [nativeSingular_degen_apply]
    exact S.characteristicMap_degen n j x t

theorem SimplicialSet.nativeRealizationUnit_is_adjointUnit
    (S : SimplicialSet) (n : Nat) (x : S.Simplex n) :
    S.realization.nnToSSetObjEquiv _ ((nnSSetTopAdj.unit.app S.ordinary).app (op (SimplexCategory.mk n))
      ((S.ordinaryDegree n).symm x)) = S.nativeRealizationUnit.simplex n x :=
  S.singularUnit_characteristic n x

end HigherLambdaModel.Lambda.ExtensionalKan
