module

public import Mathlib
public import AutomaticCoherence.NativeSingularRelative3
public import AutomaticCoherence.NativeRealizedTrackClasses

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

private theorem singular_map_point {Y : TopCat.{u}} {a b : SimplexCategory} (f : a ⟶ b)
    (v : (TopCat.nnToSSet.obj Y).obj (op b)) (z : a.toTopObj) :
    Y.nnToSSetObjEquiv (op a) ((TopCat.nnToSSet.obj Y).map f.op v) z =
      Y.nnToSSetObjEquiv (op b) v (SimplexCategory.toTopMap f z) := rfl

private theorem tetraTrackCone_end (u s : I) : (tetraTrackCone (u,(s,1))).val (0 : Fin 4)=0 := by
  exact path2Cone_atEnd s

private theorem tetraTrackCone_on_zero_middle (u : I) (z : I×I)
    (h : (path2Cone z).val (1 : Fin 3)=0) :
    tetraTrackCone (u,z) = tetraTrackCone (0,z) := by
  apply SimplexCategory.toTopObj.ext
  change (SimplexCategory.splitTriangle (u,path2Cone z)).val =
    (SimplexCategory.splitTriangle (0,path2Cone z)).val
  rw [SimplexCategory.splitTriangle_coords,SimplexCategory.splitTriangle_coords,h]
  simp

private theorem middle_zero_at_target (t : I) : (path2Cone (1,t)).val (1 : Fin 3)=0 := by
  rw [path2Cone_coordinates]
  change toNNReal (symm (1 : I))*toNNReal t=0
  have h : toNNReal (symm (1 : I))=0 := by ext; simp
  rw [h,zero_mul]

private theorem middle_zero_at_start (s : I) : (path2Cone (s,0)).val (1 : Fin 3)=0 := by
  rw [path2Cone_coordinates]
  change toNNReal (symm s)*toNNReal (0 : I)=0
  have h : toNNReal (0 : I)=0 := by ext; simp
  rw [h,mul_zero]

/-- A singular tetrahedron with the actual unit-image boundary gives a
continuous homotopy of the original geometric tracks relative to every
edge of the square. -/
noncomputable def KanComplex.relative_tracks_of_singularUnit_tetrahedron
    (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b} {η θ : K.Path2 p q}
    (T : (TopCat.nnToSSet.obj K.toSimplicialSet.realization).obj (op (SimplexCategory.mk 3)))
    (h2 : (TopCat.nnToSSet.obj K.toSimplicialSet.realization).map (SimplexCategory.δ (2 : Fin 4)).op T =
        (nnSSetTopAdj.unit.app K.toSimplicialSet.ordinary).app _ ((K.toSimplicialSet.ordinaryDegree 2).symm η.simplex))
    (h1 : (TopCat.nnToSSet.obj K.toSimplicialSet.realization).map (SimplexCategory.δ (1 : Fin 4)).op T =
        (nnSSetTopAdj.unit.app K.toSimplicialSet.ordinary).app _ ((K.toSimplicialSet.ordinaryDegree 2).symm θ.simplex))
    (h3 : (TopCat.nnToSSet.obj K.toSimplicialSet.realization).map (SimplexCategory.δ (3 : Fin 4)).op T =
        (nnSSetTopAdj.unit.app K.toSimplicialSet.ordinary).app _
          ((K.toSimplicialSet.ordinaryDegree 2).symm (K.reflPath2 p).simplex))
    (h0 : (TopCat.nnToSSet.obj K.toSimplicialSet.realization).map (SimplexCategory.δ (0 : Fin 4)).op T =
        (nnSSetTopAdj.unit.app K.toSimplicialSet.ordinary).app _
          ((K.toSimplicialSet.ordinaryDegree 2).symm (K.reflPath2 (K.reflPath b)).simplex)) :
    (K.realizedPath2 η).toContinuousMap.HomotopyRel
      (K.realizedPath2 θ).toContinuousMap trackBoundary := by
  let S := K.toSimplicialSet
  let f := S.realization.nnToSSetObjEquiv (op (SimplexCategory.mk 3)) T
  have faceEval (i : Fin 4) (x : S.Simplex 2)
      (h : (TopCat.nnToSSet.obj S.realization).map (SimplexCategory.δ i).op T =
        (nnSSetTopAdj.unit.app S.ordinary).app _ ((S.ordinaryDegree 2).symm x))
      (y : (SimplexCategory.mk 2).toTopObj) :
      f (SimplexCategory.toTopMap (SimplexCategory.δ i) y) = S.characteristicMap 2 x y := by
    dsimp only [f]
    rw [←singular_map_point,h,S.singularUnit_characteristic]
  have e2 (z : I×I) : f (tetraTrackCone (0,z)) = K.realizedPath2 η z := by
    rw [tetraTrackCone_atSource,faceEval 2 η.simplex h2,K.realizedPath2_apply]
  have e1 (z : I×I) : f (tetraTrackCone (1,z)) = K.realizedPath2 θ z := by
    rw [tetraTrackCone_atTarget,faceEval 1 θ.simplex h1,K.realizedPath2_apply]
  refine {toHomotopy := ⟨f.comp tetraTrackCone,e2,e1⟩,prop' := ?_}
  intro u z hz
  obtain ⟨s,t⟩ := z
  change f (tetraTrackCone (u,(s,t))) = K.realizedPath2 η (s,t)
  rcases hz with hs|hs|ht|ht
  · change s=0 at hs
    subst s
    rw [tetraTrackCone_atPathSource,faceEval 3 (K.reflPath2 p).simplex h3]
    have h := S.characteristicMap_degen 1 (1 : Fin 2) p.simplex (path2Cone (u,t))
    change S.characteristicMap 2 (K.reflPath2 p).simplex _ = _ at h
    rw [h,path2Cone_collapse,(K.realizedPath2 η).apply_zero]
    rfl
  · change s=1 at hs
    subst s
    rw [tetraTrackCone_on_zero_middle u (1,t) (middle_zero_at_target t),e2]
  · change t=0 at ht
    subst t
    rw [tetraTrackCone_on_zero_middle u (s,0) (middle_zero_at_start s),e2]
  · change t=1 at ht
    subst t
    obtain ⟨y,hy⟩ := SimplexCategory.topFace_image (0 : Fin 4)
      (tetraTrackCone (u,(s,1))) (tetraTrackCone_end u s)
    rw [←hy,faceEval 0 (K.reflPath2 (K.reflPath b)).simplex h0,(K.realizedPath2 η).target]
    have h := S.characteristicMap_degen 1 (1 : Fin 2) (K.degen 0 0 b) y
    change S.characteristicMap 2 (K.reflPath2 (K.reflPath b)).simplex y = _ at h
    rw [h]
    have e := S.characteristicMap_degen 0 (0 : Fin 1) b
      (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) y)
    change S.characteristicMap 1 (K.degen 0 0 b)
      (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) y) = _ at e
    rw [e]
    apply congrArg (S.characteristicMap 0 b)
    apply Subsingleton.elim


/-- An actual tetrahedron in the singular complex of the native
realization, with all four prescribed faces in the image of the unit. -/
def KanComplex.SingularUnitRelated (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η θ : K.Path2 p q) : Prop :=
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
      U.app _ ((S.ordinaryDegree 2).symm (K.reflPath2 (K.reflPath b)).simplex)

/-- The exact gap for native reflection: equality of the two realized
classes is equivalent to one genuine unit-boundary tetrahedron in the
singular complex, not to an arbitrary zig-zag or a weaker boundary condition. -/
theorem KanComplex.realized_classes_eq_iff_singularUnit_related (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q) :
    K.realizedTrackClass (VerticalClasses.ofPath2 K η) =
      K.realizedTrackClass (VerticalClasses.ofPath2 K θ) ↔
      K.SingularUnitRelated η θ := by
  rw [K.realizedTrackClass_representative,K.realizedTrackClass_representative,
    GeometricTrackClasses.equal_iff_relative]
  constructor
  · rintro ⟨R⟩
    obtain ⟨T,h2,h1,h3,h0,_⟩ := K.singularUnit_has_tetrahedron_of_relative_tracks R
    exact ⟨T,h2,h1,h3,h0⟩
  · rintro ⟨T,h2,h1,h3,h0⟩
    exact ⟨K.relative_tracks_of_singularUnit_tetrahedron T h2 h1 h3 h0⟩

end HigherLambdaModel.Lambda.ExtensionalKan
