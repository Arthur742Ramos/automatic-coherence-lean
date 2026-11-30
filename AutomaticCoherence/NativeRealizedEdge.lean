module

public import Mathlib
public import AutomaticCoherence.NativeRealization

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan

noncomputable def edgeParameter (t : I) : (SimplexCategory.mk 1).toTopObj :=
  SimplexCategory.toTopObjOneHomeo.symm (symm t)

private theorem toNNReal_zero : toNNReal (0 : I) = 0 := by ext; simp
private theorem toNNReal_one : toNNReal (1 : I) = 1 := by ext; simp
private theorem toTopObjOneHomeo_symm_coe (x : I) :
    ((SimplexCategory.toTopObjOneHomeo.symm x : (SimplexCategory.mk 1).toTopObj) :
      ToType (SimplexCategory.mk 1) → NNReal) = ![toNNReal x, toNNReal (σ x)] := rfl

theorem edgeParameter_zero :
    edgeParameter 0 =
      SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 2))
        (default : (SimplexCategory.mk 0).toTopObj) := by
  apply SimplexCategory.toTopObj.ext
  funext i
  fin_cases i <;> simp [edgeParameter, toTopObjOneHomeo_symm_coe,
    SimplexCategory.coe_toTopMap, Finset.sum_filter,
    toNNReal_zero, toNNReal_one] <;> first | rfl | (intro h; cases h)

theorem edgeParameter_one :
    edgeParameter 1 =
      SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 2))
        (default : (SimplexCategory.mk 0).toTopObj) := by
  apply SimplexCategory.toTopObj.ext
  funext i
  fin_cases i <;> simp [edgeParameter, toTopObjOneHomeo_symm_coe,
    SimplexCategory.coe_toTopMap, Finset.sum_filter,
    toNNReal_zero, toNNReal_one] <;> first | rfl | (intro h; cases h)

noncomputable def SimplicialSet.realizedVertex (S : SimplicialSet) (a : S.Obj) : S.realization :=
  S.characteristic 0 a (ULift.up (default : (SimplexCategory.mk 0).toTopObj))

/-- An actual native edge realizes to a continuous path with its original
prescribed source and target. The parameterization uses barycentric
coordinates (1-t,t). -/
noncomputable def KanComplex.realizedEdge (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) :
    Path (K.toSimplicialSet.realizedVertex a) (K.toSimplicialSet.realizedVertex b) where
  toFun t := K.toSimplicialSet.characteristic 1 p.simplex (ULift.up (edgeParameter t))
  continuous_toFun :=
    (K.toSimplicialSet.characteristic 1 p.simplex).hom.continuous.comp
      (Homeomorph.ulift.symm.continuous.comp
        (SimplexCategory.toTopObjOneHomeo.symm.continuous.comp continuous_symm))
  source' := by
    dsimp [SimplicialSet.realizedVertex]
    have h := K.toSimplicialSet.characteristic_face 0 (1 : Fin 2) p.simplex
    have h' := (congrArg (K.toSimplicialSet.characteristic 0) p.source).symm.trans h
    rw [h', edgeParameter_zero]
    rfl
  target' := by
    dsimp [SimplicialSet.realizedVertex]
    have h := K.toSimplicialSet.characteristic_face 0 (0 : Fin 2) p.simplex
    have h' := (congrArg (K.toSimplicialSet.characteristic 0) p.target).symm.trans h
    rw [h', edgeParameter_one]
    rfl

end HigherLambdaModel.Lambda.ExtensionalKan
