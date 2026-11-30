module

public import Mathlib
public import AutomaticCoherence.NativeSingularTopologicalTracks
public import AutomaticCoherence.NativeRealizedTrackClasses

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory
variable {X : Type} [TopologicalSpace X]

/-- A topological relative track gives an exact native singular tetrahedron,
with the prescribed two triangles and the two prescribed degeneracies. -/
noncomputable def singularPath3OfRelative {a b : X} {p q : Path a b}
    {F G : p.Homotopy q} (R : F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary) :
    (nativeSingularKan X).Path3 (singularPath2OfTrack F) (singularPath2OfTrack G) := by
  let f := tetrahedronOfRelativeTrack R
  refine {simplex := f, face0 := ?_, face1 := ?_, face2 := ?_, face3 := ?_}
  all_goals apply ContinuousMap.ext; intro x
  · exact tetrahedronOfRelativeTrack_face0 R x
  · exact tetrahedronOfRelativeTrack_face1 R x
  · exact tetrahedronOfRelativeTrack_face2 R x
  · exact tetrahedronOfRelativeTrack_face3 R x

private theorem cone_fixed (u : I) (z : I×I)
    (h : (path2Cone z).val (1 : Fin 3)=0) :
    tetraTrackCone (u,z) = tetraTrackCone (0,z) := by
  apply toTopObj.ext
  change (splitTriangle (u,path2Cone z)).val = (splitTriangle (0,path2Cone z)).val
  rw [splitTriangle_coords,splitTriangle_coords,h]
  simp

/-- Evaluate an actual singular tetrahedron to get a continuous homotopy
of the original tracks, relative to all four sides of the square. -/
noncomputable def topRelativeOfSingularPath3 {a b : X} {p q : Path a b}
    {F G : p.Homotopy q}
    (T : (nativeSingularKan X).Path3 (singularPath2OfTrack F) (singularPath2OfTrack G)) :
    F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary := by
  let f : C((mk 3).toTopObj,X) := T.simplex
  have faceEval (i : Fin 4) (g : C((mk 2).toTopObj,X))
      (h : (nativeSingularKan X).face 2 i.val T.simplex = g)
      (x : (mk 2).toTopObj) :
      f (toTopMap (δ i) x) = g x := by
    rw [←nativeSingular_face_apply X 2 i]
    exact congrArg (fun v : C((mk 2).toTopObj,X) => v x) h
  have e2 (z : I×I) : f (tetraTrackCone (0,z)) = F z := by
    rw [tetraTrackCone_atSource,faceEval 2 (triangleOfTrack F) T.face2,triangleOfTrack_eval]
  have e1 (z : I×I) : f (tetraTrackCone (1,z)) = G z := by
    rw [tetraTrackCone_atTarget,faceEval 1 (triangleOfTrack G) T.face1,triangleOfTrack_eval]
  refine {toHomotopy := ⟨f.comp tetraTrackCone,e2,e1⟩,prop' := ?_}
  intro u z hz
  obtain ⟨s,t⟩ := z
  change f (tetraTrackCone (u,(s,t))) = F (s,t)
  rcases hz with hs|hs|ht|ht
  · change s=0 at hs
    subst s
    rw [tetraTrackCone_atPathSource,faceEval 3 _ T.face3]
    change p (symm (toTopObjOneHomeo (toTopMap (SimplexCategory.σ (1 : Fin 2)) (path2Cone (u,t))))) = F (0,t)
    rw [path2Cone_collapse,F.apply_zero]
    simp [edgeParameter]
  · change s=1 at hs
    subst s
    apply Eq.trans (cone_fixed u (1,t) ?_ |> congrArg f) (e2 _)
    rw [path2Cone_coordinates]
    change toNNReal (symm (1 : I))*toNNReal t=0
    have h : toNNReal (symm (1 : I))=0 := by ext; simp
    rw [h,zero_mul]
  · change t=0 at ht
    subst t
    apply Eq.trans (cone_fixed u (s,0) ?_ |> congrArg f) (e2 _)
    rw [path2Cone_coordinates]
    change toNNReal (symm s)*toNNReal (0 : I)=0
    have h : toNNReal (0 : I)=0 := by ext; simp
    rw [h,mul_zero]
  · change t=1 at ht
    subst t
    obtain ⟨y,hy⟩ := topFace_image (0 : Fin 4) (tetraTrackCone (u,(s,1)))
      (path2Cone_atEnd s)
    rw [←hy,faceEval 0 _ T.face0,F.target]
    rfl

/-- Exact comparison of the two relation predicates on named topological
tracks, not just a map in one direction. -/
theorem singular_path3_iff_relative {a b : X} {p q : Path a b}
    (F G : p.Homotopy q) :
    Nonempty ((nativeSingularKan X).Path3 (singularPath2OfTrack F) (singularPath2OfTrack G)) ↔
      Nonempty (F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary) :=
  ⟨fun ⟨T⟩ => ⟨topRelativeOfSingularPath3 T⟩,fun ⟨R⟩ => ⟨singularPath3OfRelative R⟩⟩

end HigherLambdaModel.Lambda.ExtensionalKan
