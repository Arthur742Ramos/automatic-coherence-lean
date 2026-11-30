module

public import Mathlib
public import AutomaticCoherence.ContinuousTrackHomotopiesAsTetrahedra

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

private theorem topMap_comp_point {a b c : SimplexCategory} (f : a⟶b) (g : b⟶c)
    (x : a.toTopObj) : SimplexCategory.toTopMap (f≫g) x =
      SimplexCategory.toTopMap g (SimplexCategory.toTopMap f x) :=
  congrArg (fun h : SimplexCategory.nnToTop₀.obj a ⟶ SimplexCategory.nnToTop₀.obj c => h x)
    (SimplexCategory.nnToTop₀.map_comp f g)

private theorem topMap_id_point (a : SimplexCategory) (x : a.toTopObj) :
    SimplexCategory.toTopMap (𝟙 a) x = x :=
  congrArg (fun h : SimplexCategory.nnToTop₀.obj a ⟶ SimplexCategory.nnToTop₀.obj a => h x)
    (SimplexCategory.nnToTop₀.map_id a)

private theorem path2Cone_eq_mix (u t : I) : path2Cone (u,t) =
    SimplexCategory.mix (SimplexCategory.mk 2) u (path2Cone (0,t)) (path2Cone (1,t)) := by
  unfold path2Cone
  change SimplexCategory.mix _ u _ _ = SimplexCategory.mix _ u
    (SimplexCategory.mix _ 0 _ _) (SimplexCategory.mix _ 1 _ _)
  rw [SimplexCategory.mix_zero,SimplexCategory.mix_one]

theorem tetraTrackCone_atPathSource (u t : I) :
    tetraTrackCone (u,(0,t)) =
      SimplexCategory.toTopMap (SimplexCategory.δ (3 : Fin 4)) (path2Cone (u,t)) := by
  apply SimplexCategory.toTopObj.ext
  funext j
  have h0 : toNNReal (0 : I)=0 := by ext; simp
  have h1 : toNNReal (symm (0 : I))=1 := by ext; simp
  have h := SimplexCategory.splitTriangle_coords u (path2Cone (0,t))
  change (tetraTrackCone (u,(0,t))).val = _ at h
  have hw : (path2Cone (0,t)).val = ![toNNReal (symm t), toNNReal t, 0] := by
    rw [path2Cone_coordinates,h0,h1,one_mul,zero_mul]
  rw [h,hw]
  fin_cases j
  · exact (congrFun (path2Cone_coordinates u t).symm (0 : Fin 3)).trans
      (SimplexCategory.topFace_atImage (3 : Fin 4) (path2Cone (u,t)) 0).symm
  · exact (congrFun (path2Cone_coordinates u t).symm (1 : Fin 3)).trans
      (SimplexCategory.topFace_atImage (3 : Fin 4) (path2Cone (u,t)) 1).symm
  · exact (congrFun (path2Cone_coordinates u t).symm (2 : Fin 3)).trans
      (SimplexCategory.topFace_atImage (3 : Fin 4) (path2Cone (u,t)) 2).symm
  · exact (SimplexCategory.topFace_omitted (3 : Fin 4) (path2Cone (u,t))).symm


theorem path2Cone_collapse (u t : I) :
    SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) (path2Cone (u,t)) = edgeParameter t := by
  rw [path2Cone_eq_mix, SimplexCategory.toTopMap_mix,path2Cone_atSource,path2Cone_atTarget]
  have h0 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_succ (i:=(1 : Fin 2))
  have h1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_self (i:=(1 : Fin 2))
  rw [←topMap_comp_point,h0,←topMap_comp_point,h1,topMap_id_point,SimplexCategory.mix_self]

theorem tetraTrackCone_omittedZero {u s t : I} (h : (tetraTrackCone (u,(s,t))).val (0 : Fin 4)=0) :
    t=1 := by
  change (path2Cone (s,t)).val (0 : Fin 3)=0 at h
  rw [path2Cone_coordinates] at h
  change toNNReal (symm t)=0 at h
  apply Subtype.ext
  have e := congrArg NNReal.toReal h
  change 1-(t : ℝ)=0 at e
  change (t : ℝ)=1
  linarith

noncomputable def tetrahedronOfRelativeTrack {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} {F G : Path.Homotopy p q}
    (R : F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary) :
    C((SimplexCategory.mk 3).toTopObj,Y) := (tetrahedronOfRelativeTrackExact R).val

theorem tetrahedronOfRelativeTrack_eval {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} {F G : Path.Homotopy p q}
    (R : F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary) (z : I×(I×I)) :
    tetrahedronOfRelativeTrack R (tetraTrackCone z) = R z :=
  (tetrahedronOfRelativeTrackExact R).property z

variable {Y : Type*} [TopologicalSpace Y] {a b : Y}
  {p q : Path a b} {F G : Path.Homotopy p q}
  (R : F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary)

theorem tetrahedronOfRelativeTrack_face2 (x : (SimplexCategory.mk 2).toTopObj) :
    tetrahedronOfRelativeTrack R (SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 4)) x) =
      triangleOfTrack F x := by
  obtain ⟨z,rfl⟩ := path2Cone_surjective x
  rw [←tetraTrackCone_atSource,tetrahedronOfRelativeTrack_eval,triangleOfTrack_eval]
  exact R.apply_zero z

theorem tetrahedronOfRelativeTrack_face1 (x : (SimplexCategory.mk 2).toTopObj) :
    tetrahedronOfRelativeTrack R (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 4)) x) =
      triangleOfTrack G x := by
  obtain ⟨z,rfl⟩ := path2Cone_surjective x
  rw [←tetraTrackCone_atTarget,tetrahedronOfRelativeTrack_eval,triangleOfTrack_eval]
  exact R.apply_one z

theorem tetrahedronOfRelativeTrack_face3 (x : (SimplexCategory.mk 2).toTopObj) :
    tetrahedronOfRelativeTrack R (SimplexCategory.toTopMap (SimplexCategory.δ (3 : Fin 4)) x) =
      p (symm (SimplexCategory.toTopObjOneHomeo (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) x))) := by
  obtain ⟨⟨u,t⟩,rfl⟩ := path2Cone_surjective x
  rw [←tetraTrackCone_atPathSource,tetrahedronOfRelativeTrack_eval,path2Cone_collapse]
  unfold edgeParameter
  rw [SimplexCategory.toTopObjOneHomeo.apply_symm_apply,symm_symm]
  exact (R.prop' u (0,t) (Or.inl rfl)).trans (F.apply_zero t)

theorem tetrahedronOfRelativeTrack_face0 (x : (SimplexCategory.mk 2).toTopObj) :
    tetrahedronOfRelativeTrack R (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 4)) x) = b := by
  obtain ⟨⟨u,⟨s,t⟩⟩,e⟩ :=
    tetraTrackCone_surjective (SimplexCategory.toTopMap (SimplexCategory.δ (0 : Fin 4)) x)
  have hn : (tetraTrackCone (u,(s,t))).val (0 : Fin 4)=0 := by
    rw [e,SimplexCategory.topFace_omitted]
  have ht := tetraTrackCone_omittedZero hn
  rw [←e,tetrahedronOfRelativeTrack_eval,ht]
  exact (R.prop' u (s,1) (Or.inr (Or.inr (Or.inr rfl)))).trans (F.target s)

end HigherLambdaModel.Lambda.ExtensionalKan
