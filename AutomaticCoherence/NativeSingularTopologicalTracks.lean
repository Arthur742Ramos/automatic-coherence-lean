module

public import Mathlib
public import AutomaticCoherence.NativeSingularKan
public import AutomaticCoherence.SingularRelativeTetrahedra

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory

variable {X : Type} [TopologicalSpace X]

/-- The native singular object at an actual topological point. -/
def singularObj (x : X) : (nativeSingularKan X).Obj :=
  ContinuousMap.const _ x

/-- Every native singular vertex is literally the constant map at its
underlying topological point. -/
def singularObjEquiv : X ≃ (nativeSingularKan X).Obj where
  toFun := singularObj
  invFun a := (show C((mk 0).toTopObj,X) from a) (default : (mk 0).toTopObj)
  left_inv := fun _ => rfl
  right_inv a := by
    apply ContinuousMap.ext
    intro t
    have e : t=(default : (mk 0).toTopObj) := Subsingleton.elim _ _
    rw [e]
    rfl

private noncomputable def edgeParamMap : C(I,(mk 1).toTopObj) :=
  ⟨edgeParameter,toTopObjOneHomeo.symm.continuous.comp continuous_symm⟩

private noncomputable def edgeParamInverse : C((mk 1).toTopObj,I) :=
  ⟨fun x => symm (toTopObjOneHomeo x),continuous_symm.comp toTopObjOneHomeo.continuous⟩

private theorem edgeParam_apply_inverse (x : (mk 1).toTopObj) :
    edgeParameter (edgeParamInverse x) = x := by
  change toTopObjOneHomeo.symm (symm (symm (toTopObjOneHomeo x)))=x
  rw [symm_symm,toTopObjOneHomeo.symm_apply_apply]

private theorem edgeParam_inverse_apply (t : I) : edgeParamInverse (edgeParameter t)=t := by
  change symm (toTopObjOneHomeo (toTopObjOneHomeo.symm (symm t)))=t
  rw [toTopObjOneHomeo.apply_symm_apply,symm_symm]

/-- The exact path as a native singular edge, with its prescribed
constant native source and target vertices. -/
noncomputable def singularPathOfTop {a b : X} (p : Path a b) :
    (nativeSingularKan X).PathSpace (singularObj a) (singularObj b) := by
  let f := p.toContinuousMap.comp edgeParamInverse
  refine ⟨f,?_,?_⟩
  · apply ContinuousMap.ext
    intro t
    obtain rfl : t=(default : (mk 0).toTopObj) := Subsingleton.elim _ _
    change (show C((mk 0).toTopObj,X) from (nativeSingularSimplicial X).face 0 (1 : Fin 2).val f) _ = a
    rw [nativeSingular_face_apply X 0 (1 : Fin 2),←edgeParameter_zero]
    change p (edgeParamInverse (edgeParameter 0)) = a
    rw [edgeParam_inverse_apply,p.source]
  · apply ContinuousMap.ext
    intro t
    obtain rfl : t=(default : (mk 0).toTopObj) := Subsingleton.elim _ _
    change (show C((mk 0).toTopObj,X) from (nativeSingularSimplicial X).face 0 (0 : Fin 2).val f) _ = b
    rw [nativeSingular_face_apply X 0 (0 : Fin 2),←edgeParameter_one]
    change p (edgeParamInverse (edgeParameter 1)) = b
    rw [edgeParam_inverse_apply,p.target]

/-- Read the native singular edge back as an exact topological path. -/
noncomputable def topOfSingularPath {a b : X}
    (p : (nativeSingularKan X).PathSpace (singularObj a) (singularObj b)) : Path a b := by
  let f : C((mk 1).toTopObj,X) := p.simplex
  refine ⟨f.comp edgeParamMap,?_,?_⟩
  · change f (edgeParameter 0) = a
    rw [edgeParameter_zero,←nativeSingular_face_apply X 0 (1 : Fin 2)]
    exact congrArg (fun x : C((mk 0).toTopObj,X) => x (default : (mk 0).toTopObj)) p.source
  · change f (edgeParameter 1) = b
    rw [edgeParameter_one,←nativeSingular_face_apply X 0 (0 : Fin 2)]
    exact congrArg (fun x : C((mk 0).toTopObj,X) => x (default : (mk 0).toTopObj)) p.target

/-- Exact equivalence between topological paths and native singular paths. -/
noncomputable def nativeSingularPathEquiv (a b : X) :
    Path a b ≃ (nativeSingularKan X).PathSpace (singularObj a) (singularObj b) where
  toFun := singularPathOfTop
  invFun := topOfSingularPath
  left_inv p := by
    ext t
    change p (edgeParamInverse (edgeParameter t)) = p t
    rw [edgeParam_inverse_apply]
  right_inv p := by
    obtain ⟨f,h0,h1⟩ := p
    have E : (singularPathOfTop (topOfSingularPath ⟨f,h0,h1⟩)).simplex = f := by
      apply ContinuousMap.ext
      intro t
      change (show C((mk 1).toTopObj,X) from f) (edgeParameter (edgeParamInverse t)) = _
      rw [edgeParam_apply_inverse]
    have ext' (u v : (nativeSingularKan X).PathSpace (singularObj a) (singularObj b))
        (he : u.simplex = v.simplex) : u = v := by
      cases u
      cases v
      cases he
      rfl
    exact ext' _ _ E

private theorem singularPathOfTop_eval {a b : X} (p : Path a b) (t : I) :
    (show C((mk 1).toTopObj,X) from (singularPathOfTop p).simplex) (edgeParameter t) = p t := by
  change p (edgeParamInverse (edgeParameter t)) = p t
  rw [edgeParam_inverse_apply]

private theorem singular_refl_edge_constant (b : X) (t : (mk 1).toTopObj) :
    (show C((mk 1).toTopObj,X) from
      (nativeSingularKan X).reflPath (singularObj b) |>.simplex) t = b := rfl

/-- A topological endpoint-fixed path homotopy, with the exact native
triangular degeneracy and boundary. -/
noncomputable def singularPath2OfTrack {a b : X} {p q : Path a b} (H : p.Homotopy q) :
    (nativeSingularKan X).Path2 (singularPathOfTop p) (singularPathOfTop q) := by
  let f := triangleOfTrack H
  refine ⟨f,?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro t
    change (show C((mk 1).toTopObj,X) from (nativeSingularSimplicial X).face 1 (0 : Fin 3).val f) t =
      (show C((mk 1).toTopObj,X) from (nativeSingularKan X).reflPath (singularObj b) |>.simplex) t
    rw [nativeSingular_face_apply X 1 (0 : Fin 3),triangleOfTrack_face0,singular_refl_edge_constant]
  · apply ContinuousMap.ext
    intro t
    change (show C((mk 1).toTopObj,X) from (nativeSingularSimplicial X).face 1 (1 : Fin 3).val f) t =
      q (symm (toTopObjOneHomeo t))
    rw [nativeSingular_face_apply X 1 (1 : Fin 3),triangleOfTrack_face1]
  · apply ContinuousMap.ext
    intro t
    change (show C((mk 1).toTopObj,X) from (nativeSingularSimplicial X).face 1 (2 : Fin 3).val f) t =
      p (symm (toTopObjOneHomeo t))
    rw [nativeSingular_face_apply X 1 (2 : Fin 3),triangleOfTrack_face2]

/-- Evaluate a native singular 2-cell along the exact square cone to
recover a genuine endpoint-fixed continuous path homotopy. -/
noncomputable def topTrackOfSingularPath2 {a b : X} {p q : Path a b}
    (η : (nativeSingularKan X).Path2 (singularPathOfTop p) (singularPathOfTop q)) : p.Homotopy q := by
  let f : C((mk 2).toTopObj,X) := η.simplex
  have src (t : I) : f (path2Cone (0,t))=p t := by
    rw [path2Cone_atSource,←nativeSingular_face_apply X 1 (2 : Fin 3)]
    have h := congrArg (fun x : C((mk 1).toTopObj,X) => x (edgeParameter t)) η.face2
    exact h.trans (singularPathOfTop_eval p t)
  have tgt (t : I) : f (path2Cone (1,t))=q t := by
    rw [path2Cone_atTarget,←nativeSingular_face_apply X 1 (1 : Fin 3)]
    have h := congrArg (fun x : C((mk 1).toTopObj,X) => x (edgeParameter t)) η.face1
    exact h.trans (singularPathOfTop_eval q t)
  refine {toHomotopy := ⟨f.comp path2Cone,src,tgt⟩, prop' := ?_}
  intro s t ht
  rcases ht with rfl|rfl
  · change f (path2Cone (s,0))=p 0
    rw [path2Cone_atStart,tgt,p.source,q.source]
  · change f (path2Cone (s,1))=p 1
    obtain ⟨u,hu⟩ := topFace_image (0 : Fin 3) _ (path2Cone_atEnd s)
    rw [←hu,←nativeSingular_face_apply X 1 (0 : Fin 3),p.target]
    exact (congrArg (fun x : C((mk 1).toTopObj,X) => x u) η.face0).trans
      (singular_refl_edge_constant b u)

/-- Exact equivalence of topological path homotopies and native singular
2-cells at the named native endpoints and edges. -/
noncomputable def nativeSingularTrackEquiv {a b : X} (p q : Path a b) :
    p.Homotopy q ≃ (nativeSingularKan X).Path2 (singularPathOfTop p) (singularPathOfTop q) where
  toFun := singularPath2OfTrack
  invFun := topTrackOfSingularPath2
  left_inv H := by
    apply DFunLike.coe_injective
    funext z
    exact triangleOfTrack_eval H z
  right_inv η := by
    obtain ⟨f,h0,h1,h2⟩ := η
    have E : (singularPath2OfTrack (topTrackOfSingularPath2 ⟨f,h0,h1,h2⟩)).simplex = f :=
      (triangleOfTrack_unique (topTrackOfSingularPath2 ⟨f,h0,h1,h2⟩)
        (show C((mk 2).toTopObj,X) from f) (fun _ => rfl)).symm
    have ext' (u v : (nativeSingularKan X).Path2 (singularPathOfTop p) (singularPathOfTop q))
        (he : u.simplex = v.simplex) : u = v := by
      cases u
      cases v
      cases he
      rfl
    exact ext' _ _ E

end HigherLambdaModel.Lambda.ExtensionalKan
