module

public import Mathlib
public import AutomaticCoherence.NativeRealizedPath2
public import AutomaticCoherence.HigherLambdaModel.Lambda.NativePathClasses
public import AutomaticCoherence.RealizationPositiveNormalization

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

private noncomputable def curve (i : Fin 3) : C(I,(SimplexCategory.mk 2).toTopObj) :=
  ⟨fun t => SimplexCategory.toTopMap (SimplexCategory.δ i) (edgeParameter t),
    (SimplexCategory.continuous_toTopMap _).comp
      (SimplexCategory.toTopObjOneHomeo.symm.continuous.comp continuous_symm)⟩

private theorem curve_m : curve 0 0 = curve 2 1 := by
  change SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 3)) (edgeParameter 0) =
    SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter 1)
  rw [edgeParameter_zero,edgeParameter_one,←SimplexCategory.toTopMap_comp_point,←SimplexCategory.toTopMap_comp_point]
  apply congrArg (fun g => SimplexCategory.toTopMap g (default : (SimplexCategory.mk 0).toTopObj))
  exact (SimplexCategory.δ_comp_δ (i:=(0 : Fin 2)) (j:=(1 : Fin 2)) (by decide)).symm

private theorem curve_t : curve 0 1 = curve 1 1 := by
  change SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 3)) (edgeParameter 1) =
    SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter 1)
  rw [edgeParameter_one,←SimplexCategory.toTopMap_comp_point,←SimplexCategory.toTopMap_comp_point]
  apply congrArg (fun g => SimplexCategory.toTopMap g (default : (SimplexCategory.mk 0).toTopObj))
  exact (SimplexCategory.δ_comp_δ (i:=(0 : Fin 2)) (j:=(0 : Fin 2)) le_rfl).symm

private theorem curve_s : curve 1 0 = curve 2 0 := by
  change SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter 0) =
    SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter 0)
  rw [edgeParameter_zero,←SimplexCategory.toTopMap_comp_point,←SimplexCategory.toTopMap_comp_point]
  apply congrArg (fun g => SimplexCategory.toTopMap g (default : (SimplexCategory.mk 0).toTopObj))
  exact (SimplexCategory.δ_comp_δ (i:=(1 : Fin 2)) (j:=(1 : Fin 2)) le_rfl).symm

private noncomputable def firstEdge : Path (curve 2 0) (curve 2 1) :=
  ⟨curve 2,rfl,rfl⟩

private noncomputable def secondEdge : Path (curve 2 1) (curve 1 1) :=
  ⟨curve 0,curve_m,curve_t⟩

private noncomputable def diagonal : Path (curve 2 0) (curve 1 1) :=
  ⟨curve 1,curve_s,rfl⟩

private noncomputable def triangleHomotopy : (firstEdge.trans secondEdge).Homotopy diagonal := by
  let F : C(I×I,(SimplexCategory.mk 2).toTopObj) :=
    ⟨fun z => SimplexCategory.mix (SimplexCategory.mk 2) z.1
      ((firstEdge.trans secondEdge) z.2) (diagonal z.2),
      (SimplexCategory.continuous_mix _).comp (continuous_fst.prodMk
        (((firstEdge.trans secondEdge).continuous.comp continuous_snd).prodMk
          (diagonal.continuous.comp continuous_snd)))⟩
  refine {toHomotopy := ⟨F,?_,?_⟩,prop' := ?_}
  · intro s
    exact SimplexCategory.mix_zero _ _ _
  · intro s
    exact SimplexCategory.mix_one _ _ _
  · intro s t ht
    rcases ht with rfl|rfl
    · change SimplexCategory.mix _ s ((firstEdge.trans secondEdge) 0) (diagonal 0) =
        (firstEdge.trans secondEdge) 0
      rw [(firstEdge.trans secondEdge).source,diagonal.source,SimplexCategory.mix_self]
    · change SimplexCategory.mix _ s ((firstEdge.trans secondEdge) 1) (diagonal 1) =
        (firstEdge.trans secondEdge) 1
      rw [(firstEdge.trans secondEdge).target,diagonal.target,SimplexCategory.mix_self]

/-- The characteristic map of any actual native triangle provides a
topological path homotopy from the realized edge concatenation to its
realized diagonal, with both endpoints fixed. This really uses the chosen
triangle cells, and does not silently replace them by an abstract equation. -/
noncomputable def KanComplex.realizedTriangleHomotopy (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b} {q : K.PathSpace b c} {r : K.PathSpace a c}
    (τ : K.Triangle p r q) :
    ((K.realizedEdge p).trans (K.realizedEdge q)).Homotopy (K.realizedEdge r) := by
  let S := K.toSimplicialSet
  let f := S.characteristicMap 2 τ.simplex
  have face (i : Fin 3) (t : I) : f (curve i t) =
      S.characteristicMap 1 (S.face 1 i.val τ.simplex) (edgeParameter t) :=
    (S.characteristicMap_face 1 i τ.simplex (edgeParameter t)).symm
  have h2 (t : I) : f (firstEdge t) = K.realizedEdge p t := by
    change f (curve 2 t) = _
    rw [face]
    change S.characteristicMap 1 (K.face 1 2 τ.simplex) _ = _
    rw [τ.face2]
    rfl
  have h0 (t : I) : f (secondEdge t) = K.realizedEdge q t := by
    change f (curve 0 t) = _
    rw [face]
    change S.characteristicMap 1 (K.face 1 0 τ.simplex) _ = _
    rw [τ.face0]
    rfl
  have h1 (t : I) : f (diagonal t) = K.realizedEdge r t := by
    change f (curve 1 t) = _
    rw [face]
    change S.characteristicMap 1 (K.face 1 1 τ.simplex) _ = _
    rw [τ.face1]
    rfl
  let H := triangleHomotopy.map f
  have eL : ((firstEdge.trans secondEdge).map f.continuous).toContinuousMap =
      ((K.realizedEdge p).trans (K.realizedEdge q)).toContinuousMap := by
    ext t
    rw [Path.map_trans]
    change (((firstEdge.map f.continuous).trans (secondEdge.map f.continuous)) t) =
      ((K.realizedEdge p).trans (K.realizedEdge q)) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact h2 _
    · exact h0 _
  have eR : (diagonal.map f.continuous).toContinuousMap = (K.realizedEdge r).toContinuousMap :=
    ContinuousMap.ext h1
  exact ContinuousMap.HomotopyRel.cast H eL eR

noncomputable def KanComplex.realizedCompHomotopy (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) :
    ((K.realizedEdge p).trans (K.realizedEdge q)).Homotopy (K.realizedEdge (K.compPath p q)) :=
  K.realizedTriangleHomotopy (K.compTriangle p q)

end HigherLambdaModel.Lambda.ExtensionalKan
