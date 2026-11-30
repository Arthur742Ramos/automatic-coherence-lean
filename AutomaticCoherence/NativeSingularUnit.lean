module

public import Mathlib
public import AutomaticCoherence.SingularRelativeTracks

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The actual realization-singular unit, evaluated on a native simplex,
is exactly the characteristic map already used for its geometry. -/
theorem SimplicialSet.singularUnit_characteristic (S : SimplicialSet) (n : Nat) (x : S.Simplex n) :
    S.realization.nnToSSetObjEquiv _ ((nnSSetTopAdj.unit.app S.ordinary).app (op (SimplexCategory.mk n))
      ((S.ordinaryDegree n).symm x)) = S.characteristicMap n x := by
  unfold nnSSetTopAdj
  erw [Presheaf.uliftYonedaAdjunction_unit_app_app]
  rfl

private theorem edgeParameter_reverse (x : (SimplexCategory.mk 1).toTopObj) :
    edgeParameter (unitInterval.symm (SimplexCategory.toTopObjOneHomeo x)) = x := by
  unfold edgeParameter
  rw [unitInterval.symm_symm]
  exact SimplexCategory.toTopObjOneHomeo.symm_apply_apply x

/-- The singular edge of the native realized path is exactly the unit
image of the original native edge. -/
theorem KanComplex.singularUnit_realizedEdge (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) :
    singularEdge K.toSimplicialSet.realization (K.realizedEdge p) =
      (nnSSetTopAdj.unit.app K.toSimplicialSet.ordinary).app (op (SimplexCategory.mk 1))
        ((K.toSimplicialSet.ordinaryDegree 1).symm p.simplex) := by
  let S := K.toSimplicialSet
  apply (S.realization.nnToSSetObjEquiv _).injective
  rw [S.singularUnit_characteristic]
  unfold singularEdge
  rw [Equiv.apply_symm_apply]
  ext x
  change S.characteristicMap 1 p.simplex
    (edgeParameter (unitInterval.symm (SimplexCategory.toTopObjOneHomeo x))) = _
  rw [edgeParameter_reverse]

/-- Every continuous track relating two *original* realized paths gives a
single genuine relative triangle between their actual unit images. Lifting
this singular triangle back to the native object is a separate question. -/
theorem KanComplex.singularUnit_has_triangle_of_realized_track (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b}
    (H : Path.Homotopy (K.realizedEdge p) (K.realizedEdge q)) :
    let S := K.toSimplicialSet
    let U := nnSSetTopAdj.unit.app S.ordinary
    ∃ F : (TopCat.nnToSSet.obj S.realization).obj (op (SimplexCategory.mk 2)),
      (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ (2 : Fin 3)).op F =
        U.app _ ((S.ordinaryDegree 1).symm p.simplex) ∧
      (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ (1 : Fin 3)).op F =
        U.app _ ((S.ordinaryDegree 1).symm q.simplex) ∧
      (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ (0 : Fin 3)).op F =
        U.app _ ((S.ordinaryDegree 1).symm (K.degen 0 0 b)) ∧
      ∀ z, S.realization.nnToSSetObjEquiv _ F (path2Cone z) = H z := by
  let S := K.toSimplicialSet
  obtain ⟨F,h1,h2,h0,hEval⟩ := singularTriangleOfTrack S.realization H
  rw [K.singularUnit_realizedEdge p] at h1
  rw [K.singularUnit_realizedEdge q] at h2
  refine ⟨F,h1,h2,?_,hEval⟩
  rw [h0]
  apply (S.realization.nnToSSetObjEquiv _).injective
  ext x
  rw [S.singularUnit_characteristic]
  change S.realizedVertex b = S.characteristicMap 1 (K.degen 0 0 b) x
  have e := S.characteristicMap_degen 0 (0 : Fin 1) b x
  change S.characteristicMap 1 (K.degen 0 0 b) x = _ at e
  rw [e]
  apply congrArg (S.characteristicMap 0 b)
  apply Subsingleton.elim

end HigherLambdaModel.Lambda.ExtensionalKan
