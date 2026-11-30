module

public import Mathlib
public import AutomaticCoherence.ContinuousTracksAsTriangles
public import AutomaticCoherence.SingularKan

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

private theorem edgeParameter_surjective : Function.Surjective edgeParameter := by
  intro x
  let y := SimplexCategory.toTopObjOneHomeo x
  refine ⟨symm y,?_⟩
  unfold edgeParameter
  rw [symm_symm]
  exact SimplexCategory.toTopObjOneHomeo.symm_apply_apply x

theorem triangleOfTrack_face2 {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} (H : Path.Homotopy p q) (x : (SimplexCategory.mk 1).toTopObj) :
    triangleOfTrack H (SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) x) =
      p (symm (SimplexCategory.toTopObjOneHomeo x)) := by
  obtain ⟨t,rfl⟩ := edgeParameter_surjective x
  rw [←path2Cone_atSource,triangleOfTrack_eval]
  unfold edgeParameter
  rw [SimplexCategory.toTopObjOneHomeo.apply_symm_apply,symm_symm]
  exact H.apply_zero t

theorem triangleOfTrack_face1 {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} (H : Path.Homotopy p q) (x : (SimplexCategory.mk 1).toTopObj) :
    triangleOfTrack H (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) x) =
      q (symm (SimplexCategory.toTopObjOneHomeo x)) := by
  obtain ⟨t,rfl⟩ := edgeParameter_surjective x
  rw [←path2Cone_atTarget,triangleOfTrack_eval]
  unfold edgeParameter
  rw [SimplexCategory.toTopObjOneHomeo.apply_symm_apply,symm_symm]
  exact H.apply_one t

theorem triangleOfTrack_face0 {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} (H : Path.Homotopy p q) (x : (SimplexCategory.mk 1).toTopObj) :
    triangleOfTrack H (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 3)) x) = b := by
  obtain ⟨⟨s,t⟩, e⟩ := path2Cone_surjective (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 3)) x)
  have hn := congrArg (fun y : (SimplexCategory.mk 2).toTopObj => y.val (0 : Fin 3)) e
  change (path2Cone (s,t)).val (0 : Fin 3) =
    (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 3)) x).val (0 : Fin 3) at hn
  rw [SimplexCategory.topFace_omitted,path2Cone_coordinates] at hn
  change toNNReal (symm t) = 0 at hn
  have ht := congrArg NNReal.toReal hn
  change 1 - (t : ℝ) = 0 at ht
  have hv : t=1 := Subtype.ext (by change (t : ℝ)=1; linarith)
  rw [←e,triangleOfTrack_eval,hv]
  exact H.target s

private theorem singular_map_point {Y : TopCat.{u}} {a b : SimplexCategory} (f : a ⟶ b)
    (u : (TopCat.nnToSSet.obj Y).obj (op b)) (z : a.toTopObj) :
    Y.nnToSSetObjEquiv (op a) ((TopCat.nnToSSet.obj Y).map f.op u) z =
      Y.nnToSSetObjEquiv (op b) u (SimplexCategory.toTopMap f z) := rfl

/-- A topological path as a literal edge in the ordinary singular simplicial
set, with the parameter oriented in the same way as the native edge. -/
noncomputable def singularEdge (Y : TopCat.{u}) {a b : Y} (p : Path a b) :
    (TopCat.nnToSSet.obj Y).obj (op (SimplexCategory.mk 1)) :=
  (Y.nnToSSetObjEquiv _).symm
    (p.toContinuousMap.comp ⟨fun x => symm (SimplexCategory.toTopObjOneHomeo x),
        continuous_symm.comp SimplexCategory.toTopObjOneHomeo.continuous⟩)

noncomputable def singularVertex (Y : TopCat.{u}) (b : Y) :
    (TopCat.nnToSSet.obj Y).obj (op (SimplexCategory.mk 0)) :=
  (Y.nnToSSetObjEquiv _).symm (ContinuousMap.const _ b)

/-- Every actual continuous endpoint-fixed track gives exactly one
relative singular triangle, with prescribed 2- and 1-faces and
degenerate 0-face. This does not assert reflection into the original
native Kan complex. -/
theorem singularTriangleOfTrack (Y : TopCat.{u}) {a b : Y} {p q : Path a b}
    (H : Path.Homotopy p q) :
    ∃ F : (TopCat.nnToSSet.obj Y).obj (op (SimplexCategory.mk 2)),
      (TopCat.nnToSSet.obj Y).map (SimplexCategory.δ (2 : Fin 3)).op F = singularEdge Y p ∧
      (TopCat.nnToSSet.obj Y).map (SimplexCategory.δ (1 : Fin 3)).op F = singularEdge Y q ∧
      (TopCat.nnToSSet.obj Y).map (SimplexCategory.δ (0 : Fin 3)).op F =
        (TopCat.nnToSSet.obj Y).map (SimplexCategory.σ (0 : Fin 1)).op (singularVertex Y b) ∧
      ∀ z, Y.nnToSSetObjEquiv _ F (path2Cone z) = H z := by
  let F := (Y.nnToSSetObjEquiv (op (SimplexCategory.mk 2))).symm (triangleOfTrack H)
  have hF : Y.nnToSSetObjEquiv (op (SimplexCategory.mk 2)) F = triangleOfTrack H :=
    Equiv.apply_symm_apply _ _
  refine ⟨F,?_,?_,?_,?_⟩
  · apply (Y.nnToSSetObjEquiv _).injective
    ext x
    rw [singular_map_point,hF]
    unfold singularEdge
    rw [Equiv.apply_symm_apply]
    exact triangleOfTrack_face2 H x
  · apply (Y.nnToSSetObjEquiv _).injective
    ext x
    rw [singular_map_point,hF]
    unfold singularEdge
    rw [Equiv.apply_symm_apply]
    exact triangleOfTrack_face1 H x
  · apply (Y.nnToSSetObjEquiv _).injective
    ext x
    rw [singular_map_point,hF,singular_map_point]
    unfold singularVertex
    rw [Equiv.apply_symm_apply]
    exact triangleOfTrack_face0 H x
  · intro z
    rw [hF]
    exact triangleOfTrack_eval H z

end HigherLambdaModel.Lambda.ExtensionalKan
