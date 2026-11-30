module

public import Mathlib
public import AutomaticCoherence.NativeFundamentalRealizationFunctor
public import AutomaticCoherence.GeometricTrackTimePause
public import AutomaticCoherence.GeometricCollapsedFace

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory unitInterval

open private curve curve_s curve_t firstEdge secondEdge diagonal triangleHomotopy from NativeRealizedComposition

noncomputable section

private def acceleration : C(I,I) :=
  ⟨fun t => ⟨Path.Homotopy.transReflReparamAux t,Path.Homotopy.transReflReparamAux_mem_I t⟩,
    Path.Homotopy.continuous_transReflReparamAux.subtype_mk _⟩

private theorem acceleration_zero : acceleration 0=0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
private theorem acceleration_one : acceleration 1=1 := Subtype.ext Path.Homotopy.transReflReparamAux_one

private def acceleratedFirst :=
  firstEdge.reparam acceleration acceleration.continuous acceleration_zero acceleration_one

private def speedTrack : firstEdge.Homotopy acceleratedFirst :=
  Path.Homotopy.reparam firstEdge acceleration acceleration.continuous acceleration_zero acceleration_one

private def sweepTrack :
    acceleratedFirst.toContinuousMap.Homotopy (firstEdge.trans secondEdge).toContinuousMap :=
  (AutomaticCoherence.Geometric.simplexHomotopyRel (SimplexCategory.mk 2)
    acceleratedFirst.toContinuousMap (firstEdge.trans secondEdge).toContinuousMap ∅ (by simp)).toHomotopy

private def liftedComparison : firstEdge.toContinuousMap.Homotopy diagonal.toContinuousMap :=
  speedTrack.toHomotopy.trans (sweepTrack.trans triangleHomotopy.toHomotopy)

private theorem liftedComparison_bottom (s : I) :
    liftedComparison (s,0)=firstEdge 0 := by
  unfold liftedComparison
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact speedTrack.eq_fst _ (by simp)
  · rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change mix (SimplexCategory.mk 2) _ (acceleratedFirst 0) ((firstEdge.trans secondEdge) 0)=firstEdge 0
      rw [acceleratedFirst.source,(firstEdge.trans secondEdge).source,firstEdge.source,mix_self]
    · change triangleHomotopy (_,0)=firstEdge 0
      exact (triangleHomotopy.eq_fst _ (by simp)).trans
        ((firstEdge.trans secondEdge).source.trans firstEdge.source.symm)

private theorem first_end_zero : (firstEdge 1).val 0=0 := by
  change (curve 2 1).val 0=0
  have h : (2 : Fin 3).succAbove (0 : Fin 2)=0 := by decide
  change (toTopMap (δ (2 : Fin 3)) (edgeParameter 1)).val 0=0
  rw [←h,topFace_atImage]
  change toNNReal (symm (1:I))=0
  apply NNReal.eq
  simp

private theorem diagonal_end_zero : (diagonal 1).val 0=0 := by
  have h : diagonal 1=path2Cone (1,1) := (path2Cone_atTarget 1).symm
  rw [h]
  exact path2Cone_atEnd 1

private theorem liftedComparison_top_in_face (s : I) :
    (liftedComparison (s,1)).val 0=0 := by
  unfold liftedComparison
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · change (speedTrack (_,1)).val 0=0
    have h (t : I) : speedTrack (t,1)=firstEdge 1 := speedTrack.eq_fst _ (by simp)
    rw [h]
    exact first_end_zero
  · rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change (mix (SimplexCategory.mk 2) _ (acceleratedFirst 1)
        ((firstEdge.trans secondEdge) 1)).val 0=0
      have a : (acceleratedFirst 1).val 0=0 := by
        rw [acceleratedFirst.target,←firstEdge.target]; exact first_end_zero
      have b : ((firstEdge.trans secondEdge) 1).val 0=0 := by
        rw [(firstEdge.trans secondEdge).target,←diagonal.target]; exact diagonal_end_zero
      change toNNReal (symm _)*(acceleratedFirst 1).val 0+
        toNNReal _*((firstEdge.trans secondEdge) 1).val 0=0
      rw [a,b,mul_zero,mul_zero,add_zero]
    · change (triangleHomotopy (_,1)).val 0=0
      have h (t : I) : triangleHomotopy (t,1)=(firstEdge.trans secondEdge) 1 :=
        triangleHomotopy.eq_fst _ (by simp)
      rw [h]
      rw [(firstEdge.trans secondEdge).target,←diagonal.target]
      exact diagonal_end_zero

/-- The literal prescribed triangle interpretation of a pinched cell,
cast to the same standard constant terminal unit path used by Mathlib. -/
def KanComplex.normalizedTriangleTrack (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    ((K.realizedEdge p).trans (Path.refl (K.toSimplicialSet.realizedVertex b))).Homotopy (K.realizedEdge q) :=
  (K.realizedTriangleHomotopy (η.toTriangle K)).cast (by rw [K.realizedRefl]) rfl

variable (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q)

private abbrev char := K.toSimplicialSet.characteristicMap 2 η.simplex

private theorem char_first (t : I) : char K η (firstEdge t)=K.realizedEdge p t := by
  change K.toSimplicialSet.characteristicMap 2 η.simplex (toTopMap (δ (2 : Fin 3)) (edgeParameter t))=_
  rw [←K.toSimplicialSet.characteristicMap_face 1 (2:Fin 3)]
  change K.toSimplicialSet.characteristicMap 1 (K.face 1 2 η.simplex) (edgeParameter t)=_
  rw [η.face2]
  rfl

private theorem sweep_start_eq (t : I) (h : (t : ℝ)≤1/2) :
    acceleratedFirst t=(firstEdge.trans secondEdge) t := by
  rw [Path.trans_apply,dif_pos h]
  change firstEdge ⟨Path.Homotopy.transReflReparamAux t,_⟩=_
  congr 1
  apply Subtype.ext
  exact if_pos h

private theorem sweep_fin_in_face (t : I) (h : ¬(t : ℝ)≤1/2) :
    (acceleratedFirst t).val 0=0 ∧ ((firstEdge.trans secondEdge) t).val 0=0 := by
  constructor
  · change (firstEdge ⟨Path.Homotopy.transReflReparamAux t,_⟩).val 0=0
    have e : (⟨Path.Homotopy.transReflReparamAux t,Path.Homotopy.transReflReparamAux_mem_I t⟩ : I)=1 :=
      Subtype.ext (if_neg h)
    rw [e]
    exact first_end_zero
  · rw [Path.trans_apply,dif_neg h]
    exact topFace_omitted 0 _

private theorem sweep_stationary (s t : I) :
    char K η (sweepTrack (s,t))=
      ((K.realizedEdge p).trans (Path.refl (K.toSimplicialSet.realizedVertex b))) t := by
  have terminal : char K η ((firstEdge.trans secondEdge) t) =
      ((K.realizedEdge p).trans (Path.refl (K.toSimplicialSet.realizedVertex b))) t := by
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact char_first K η _
    · exact K.path2_collapsed_face η _ (topFace_omitted 0 _)
  rw [←terminal]
  change char K η (mix (SimplexCategory.mk 2) s (acceleratedFirst t) ((firstEdge.trans secondEdge) t))=_
  by_cases ht : (t : ℝ)≤1/2
  · rw [sweep_start_eq t ht,mix_self]
  · have ⟨a,b⟩ := sweep_fin_in_face t ht
    have h : (mix (SimplexCategory.mk 2) s (acceleratedFirst t) ((firstEdge.trans secondEdge) t)).val 0=0 := by
      change toNNReal (symm s)*(acceleratedFirst t).val 0+
        toNNReal s*((firstEdge.trans secondEdge) t).val 0=0
      simp [a,b]
    rw [K.path2_collapsed_face η _ h,K.path2_collapsed_face η _ b]

private theorem speed_is_rightUnit (s t : I) :
    char K η (speedTrack (s,t)) = (Path.Homotopy.transRefl (K.realizedEdge p)).symm (s,t) := by
  unfold Path.Homotopy.transRefl
  rw [Path.Homotopy.symm_symm]
  unfold speedTrack Path.Homotopy.reparam
  exact char_first K η _

private theorem lifted_triangulation (s t : I) :
    char K η (triangleHomotopy (s,t))=K.normalizedTriangleTrack η (s,t) := rfl

private theorem lifted_projects_padded :
    (char K η).comp liftedComparison.toContinuousMap =
      ((Path.Homotopy.transRefl (K.realizedEdge p)).symm.trans
        ((Path.Homotopy.refl _).trans (K.normalizedTriangleTrack η))).toContinuousMap := by
  ext st
  obtain ⟨s,t⟩ := st
  change char K η (liftedComparison (s,t)) =
    ((Path.Homotopy.transRefl (K.realizedEdge p)).symm.trans
      ((Path.Homotopy.refl _).trans (K.normalizedTriangleTrack η))) (s,t)
  unfold liftedComparison
  rw [ContinuousMap.Homotopy.trans_apply,Path.Homotopy.trans_apply]
  split_ifs
  · exact speed_is_rightUnit K η _ _
  · rw [ContinuousMap.Homotopy.trans_apply,Path.Homotopy.trans_apply]
    split_ifs
    · exact sweep_stationary K η _ _
    · exact lifted_triangulation K η _ _

/-- Manuscript Lemma 4.1, with the actual ambient inverse right
unitor and the literal characteristic triangle track. The comparison
is fixed on all four sides of the square. -/
theorem KanComplex.pinched_triangular_compatibility :
    Nonempty ((K.realizedPath2 η).toContinuousMap.HomotopyRel
      (((Path.Homotopy.transRefl (K.realizedEdge p)).symm.trans
        (K.normalizedTriangleTrack η)).toContinuousMap) trackBoundary) := by
  let geo := AutomaticCoherence.Geometric.characteristicHomotopyRelOfCollapsedFace (SimplexCategory.mk 2)
    (char K η) 0
    (fun a b ha hb => (K.path2_collapsed_face η _ ha).trans (K.path2_collapsed_face η _ hb).symm)
    path2Cone liftedComparison.toContinuousMap trackBoundary
  have agrees (x : I×I) (hx : x∈trackBoundary) :
      path2Cone x=liftedComparison x ∨
        ((path2Cone x).val 0=0 ∧ (liftedComparison x).val 0=0) := by
    obtain ⟨s,t⟩ := x
    change s=0 ∨ s=1 ∨ t=0 ∨ t=1 at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inl ((path2Cone_atSource t).trans (liftedComparison.apply_zero t).symm)
    · exact Or.inl ((path2Cone_atTarget t).trans (liftedComparison.apply_one t).symm)
    · apply Or.inl
      rw [path2Cone_atStart,path2Cone_atTarget,liftedComparison_bottom]
      exact curve_s
    · exact Or.inr ⟨path2Cone_atEnd s,liftedComparison_top_in_face s⟩
  have initial : (char K η).comp path2Cone=(K.realizedPath2 η).toContinuousMap :=
    ContinuousMap.ext (fun x => (K.realizedPath2_apply η x).symm)
  obtain ⟨pause⟩ := omit_middle_pause (Path.Homotopy.transRefl (K.realizedEdge p)).symm
    (K.normalizedTriangleTrack η)
  exact ⟨((geo agrees).cast initial (lifted_projects_padded K η)).trans pause⟩

end
end HigherLambdaModel.Lambda.ExtensionalKan
