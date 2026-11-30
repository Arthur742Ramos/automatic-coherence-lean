module

public import Mathlib
public import AutomaticCoherence.NativeGeometricBoundaryRecipes
public import AutomaticCoherence.EndpointConeFamilies
public import AutomaticCoherence.EndpointConeNativeGenerators
public import AutomaticCoherence.NativeGeometricTetrahedronEquation
public import AutomaticCoherence.NativeSingularRelative3

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory unitInterval SSet.EndpointCone
open private fullyDegenerate2_characteristic from NativeSingularRelative3
open private curve firstEdge secondEdge diagonal triangleHomotopy from NativeRealizedComposition

private theorem cone_edge_eq (s t : I) :
    cone 1 (edgeParameter s,t)=path2Cone (s,t) := by
  apply toTopObj.ext
  funext i
  rw [path2Cone_coordinates]
  fin_cases i
  · exact cone_head _ _ _
  · change (cone 1 (edgeParameter s,t)).val (0 : Fin 2).succ = _
    rw [cone_tail]
    change toNNReal t*toNNReal (symm s)=toNNReal (symm s)*toNNReal t
    exact mul_comm _ _
  · change (cone 1 (edgeParameter s,t)).val (1 : Fin 2).succ = _
    rw [cone_tail]
    change toNNReal t*toNNReal (symm (symm s))=toNNReal s*toNNReal t
    rw [symm_symm,mul_comm]

variable (K : KanComplex)
variable {a b : K.Obj} {p q r : K.PathSpace a b}
variable (η : K.Path2 p q) (θ : K.Path2 q r)

variable (ζ : K.Path2 p r)
variable (T : K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle
  θ.toTriangle ζ.toTriangle η.toTriangle)
private noncomputable abbrev tetChar := K.toSimplicialSet.characteristicMap 3 T.simplex

private theorem tet_face_eval (i : Fin 4) (z : (mk 2).toTopObj) :
    tetChar K η θ ζ T (toTopMap (δ i) z) =
      K.toSimplicialSet.characteristicMap 2 (K.face 2 i.val T.simplex) z :=
  (K.toSimplicialSet.characteristicMap_face 2 i _ z).symm

private theorem tet_apex_eval :
    tetChar K η θ ζ T (geometricVertex (mk 3) 0)=K.toSimplicialSet.realizedVertex a := by
  have z : toTopMap (δ (3 : Fin 4)) (geometricVertex (mk 2) 0)=geometricVertex (mk 3) 0 := by
    rw [toTopMap_geometricVertex]
    rfl
  rw [←z,tet_face_eval]
  have fc := T.face3
  change K.face 2 3 T.simplex=η.simplex at fc
  change K.toSimplicialSet.characteristicMap 2 (K.face 2 3 T.simplex) _=_
  rw [fc,←cone_zero 1 (edgeParameter 0),cone_edge_eq,←K.realizedPath2_apply]
  exact (K.realizedPath2 η).source 0

private noncomputable def pinnedComposition :
    PinnedSimplex 2 (K.toSimplicialSet.realizedVertex a) (K.toSimplicialSet.realizedVertex b) :=
  ⟨tetChar K η θ ζ T,tet_apex_eval K η θ ζ T,fun z => by
    rw [tet_face_eval]
    have fc := T.face0
    change K.face 2 0 T.simplex=(K.reflPath2 (K.reflPath b)).simplex at fc
    change K.toSimplicialSet.characteristicMap 2 (K.face 2 0 T.simplex) z=_
    rw [fc]
    exact fullyDegenerate2_characteristic K b z⟩

private noncomputable def family :
    C((mk 2).toTopObj,Path (K.toSimplicialSet.realizedVertex a) (K.toSimplicialSet.realizedVertex b)) :=
  toFamily (pinnedComposition K η θ ζ T)

private theorem family_face (j : Fin 3) (s t : I) :
    family K η θ ζ T (curve j s) t =
      K.toSimplicialSet.characteristicMap 2
        (K.face 2 j.succ.val T.simplex) (path2Cone (s,t)) := by
  change toFamily (pinnedComposition K η θ ζ T) (toTopMap (δ j) (edgeParameter s)) t=_
  rw [toFamily_eval]
  have natural := cone_natural (δ j) (edgeParameter s) t
  change toTopMap (coneHom (δ j)) (cone 1 (edgeParameter s,t)) =
    cone 2 (toTopMap (δ j) (edgeParameter s),t) at natural
  rw [←natural,coneHom_face,cone_edge_eq]
  exact tet_face_eval K η θ ζ T j.succ (path2Cone (s,t))

private theorem family_first (s : I) :
    family K η θ ζ T (firstEdge s)=GeometricTrackClasses.asPath (K.realizedPath2 η) s := by
  ext t
  change family K η θ ζ T (curve 2 s) t=K.realizedPath2 η (s,t)
  rw [family_face,K.realizedPath2_apply]
  exact congrArg (fun C => K.toSimplicialSet.characteristicMap 2 C (path2Cone (s,t))) T.face3

private theorem family_second (s : I) :
    family K η θ ζ T (secondEdge s)=GeometricTrackClasses.asPath (K.realizedPath2 θ) s := by
  ext t
  change family K η θ ζ T (curve 0 s) t=K.realizedPath2 θ (s,t)
  rw [family_face,K.realizedPath2_apply]
  exact congrArg (fun C => K.toSimplicialSet.characteristicMap 2 C (path2Cone (s,t))) T.face1

private theorem family_diagonal (s : I) :
    family K η θ ζ T (diagonal s)=GeometricTrackClasses.asPath (K.realizedPath2 ζ) s := by
  ext t
  change family K η θ ζ T (curve 1 s) t=K.realizedPath2 ζ (s,t)
  rw [family_face,K.realizedPath2_apply]
  exact congrArg (fun C => K.toSimplicialSet.characteristicMap 2 C (path2Cone (s,t))) T.face2

include T in
/-- The image of an independently selected composition is the
geometric vertical composition, relative to the entire boundary. -/
theorem KanComplex.realized_vertical_of_boundary :
    Nonempty (((K.realizedPath2 η).trans (K.realizedPath2 θ)).toContinuousMap.HomotopyRel
      (K.realizedPath2 ζ).toContinuousMap trackBoundary) := by
  apply (GeometricTrackClasses.relative_iff_path_homotopic _ _).mpr
  rw [GeometricTrackClasses.asPath_trans]
  let f := family K η θ ζ T
  let H := triangleHomotopy.map f
  have e0 : ((firstEdge.trans secondEdge).map f.continuous).toContinuousMap =
      ((GeometricTrackClasses.asPath (K.realizedPath2 η)).trans
        (GeometricTrackClasses.asPath (K.realizedPath2 θ))).toContinuousMap := by
    apply ContinuousMap.ext
    exact GeometricTrack.path_trans_eval f firstEdge secondEdge _ _
      (family_first K η θ ζ T) (family_second K η θ ζ T)
  have e1 : (diagonal.map f.continuous).toContinuousMap =
      (GeometricTrackClasses.asPath (K.realizedPath2 ζ)).toContinuousMap :=
    ContinuousMap.ext (family_diagonal K η θ ζ T)
  exact ⟨ContinuousMap.HomotopyRel.cast H e0 e1⟩


open CategoryTheory GeometricTrackClasses

/-- The independently chosen inverse has exactly the geometric inverse
track, when supplied its literal inverse tetrahedron. -/
theorem KanComplex.realized_inverse_of_boundary {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) (θ : K.Path2 q p)
    (T : K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle
      θ.toTriangle (K.reflPath2 p).toTriangle η.toTriangle) :
    classOf (K.realizedPath2 θ)=Groupoid.inv (classOf (K.realizedPath2 η)) := by
  apply (cancel_epi (classOf (K.realizedPath2 η))).mp
  have e := (classOf_eq_iff _ _).mpr (K.realized_vertical_of_boundary η θ (K.reflPath2 p) T)
  rw [classOf_trans,K.realized_identity_transport,classOf_refl] at e
  simpa only [Groupoid.comp_inv] using e

end HigherLambdaModel.Lambda.ExtensionalKan
