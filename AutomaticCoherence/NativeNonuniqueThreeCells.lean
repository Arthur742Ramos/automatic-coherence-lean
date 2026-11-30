module

public import AutomaticCoherence.NativeSingularKan
public import AutomaticCoherence.TopologicalFaceCoordinates
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
namespace NonuniqueThreeCells
open SimplexCategory

private noncomputable def K := nativeSingularKan ℝ

private def zeroObj : K.Obj := ContinuousMap.const _ 0
private noncomputable def path₀ := K.reflPath zeroObj
private noncomputable def cell₂ := K.reflPath2 path₀

private noncomputable def bump : K.Simplex 3 := by
  change C((mk 3).toTopObj,ℝ)
  refine ⟨fun z => ∏ i : Fin 4, ((z.val i : NNReal) : ℝ),?_⟩
  apply continuous_finset_prod
  intro i hi
  exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

private theorem cell₂_is_zero (z : (mk 2).toTopObj) :
    (show C((mk 2).toTopObj,ℝ) from cell₂.simplex) z = 0 := rfl

private theorem bump_face (i : Fin 4) : K.face 2 i.val bump=cell₂.simplex := by
  apply ContinuousMap.ext
  intro z
  have eq := nativeSingular_face_apply ℝ 2 i bump z
  change (show C((mk 2).toTopObj,ℝ) from K.face 2 i.val bump) z = _ at eq
  rw [cell₂_is_zero,eq]
  change (∏ j : Fin 4, (((toTopMap (δ i) z).val j : NNReal) : ℝ))=0
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [topFace_omitted]
  rfl

private noncomputable def cell₃_bump : K.Path3 cell₂ cell₂ where
  simplex := bump
  face0 := bump_face 0
  face1 := bump_face 1
  face2 := bump_face 2
  face3 := bump_face 3

private noncomputable def center : (mk 3).toTopObj :=
  ⟨fun _ => 1/4, by change (∑ _ : Fin 4, (1 : NNReal)/4) = 1; norm_num⟩

/-- Actual Kan singular model over ℝ, with two different genuine
native Path3 cells carrying literally the same four degenerate
boundary faces. This shows non-equality of witnesses only; the two
cells might admit comparison in degree four. -/
theorem distinct_path3_same_boundary :
    ∃ (a : K.Obj) (p : K.PathSpace a a) (η : K.Path2 p p) (u v : K.Path3 η η), u≠v := by
  refine ⟨zeroObj,path₀,cell₂,cell₃_bump,K.reflPath3 cell₂,?_⟩
  intro e
  have h := congrArg (fun H : K.Path3 cell₂ cell₂ =>
    (show C((mk 3).toTopObj,ℝ) from H.simplex) center) e
  change (∏ i : Fin 4, (((1:NNReal)/4):ℝ))=0 at h
  have pos : (0:ℝ)< ∏ i : Fin 4, (((1:NNReal)/4):ℝ) := by positivity
  exact (ne_of_gt pos) h

end NonuniqueThreeCells
end HigherLambdaModel.Lambda.ExtensionalKan
