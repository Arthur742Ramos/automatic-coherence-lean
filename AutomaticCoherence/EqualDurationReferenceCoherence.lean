module

public import Mathlib
public import AutomaticCoherence.EqualDurationContextSplit

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrack GeometricTrackClasses unitInterval
open private split from EqualDurationContextSplit

noncomputable section
variable {K : KanComplex}

private theorem aligned_morphism {X : Type*} [TopologicalSpace X] {a b : X}
    {p p' q q' : Path a b} (e : p=p') (f : q=q')
    (H : p.Homotopy q) (J : p'.Homotopy q') (h : ∀ z, H z=J z) :
    classOf H ≫ eqToHom (congrArg PObj f) =
      eqToHom (congrArg PObj e) ≫ classOf J := by
  subst p'; subst q'
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  congr 1
  exact DFunLike.ext _ _ h

private theorem cast_source {X : Type*} [TopologicalSpace X] {a b : X}
    {p p' q : Path a b} (e : p=p') (H : p'.Homotopy q) :
    classOf (H.cast e.symm rfl)=eqToHom (congrArg PObj e) ≫ classOf H := by
  subst p'
  simp only [eqToHom_refl,Category.id_comp]
  rfl

private theorem horizontal_cast_left {X : Type*} [TopologicalSpace X] {a b c : X}
    {p p' : Path a b} (e : p=p') (q : Path b c) :
    horizontal (eqToHom (congrArg PObj e)) (𝟙 (PObj q)) =
      eqToHom (congrArg PObj (congrArg (·.trans q) e)) := by
  subst p'
  simp only [eqToHom_refl,horizontal_id]

private theorem horizontal_cast_right {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) {q q' : Path b c} (e : q=q') :
    horizontal (𝟙 (PObj p)) (eqToHom (congrArg PObj e)) =
      eqToHom (congrArg PObj (congrArg (p.trans ·) e)) := by
  subst q'
  simp only [eqToHom_refl,horizontal_id]

private theorem split_nodes_compatible {a b c : K.Obj}
    {L L' : Tree K a b} {R R' : Tree K b c}
    (l : referencePath L=referencePath L') (r : referencePath R=referencePath R')
    (hl : duration L=duration L') (hr : duration R=duration R')
    (e : referencePath (.node L R)=referencePath (.node L' R')) :
    classOf (splitTrack L R) ≫ eqToHom (congrArg PObj (congrArg₂ Path.trans l r)) =
      eqToHom (congrArg PObj e) ≫ classOf (splitTrack L' R') := by
  refine aligned_morphism e (congrArg₂ Path.trans l r) (splitTrack L R) (splitTrack L' R') ?_
  intro z
  have hw : split L R=split L' R' := by
    unfold split
    congr
  have hp : (referencePath L).trans (referencePath R)=
      (referencePath L').trans (referencePath R') := congrArg₂ Path.trans l r
  unfold splitTrack
  change (Path.Homotopy.reparam ((referencePath L).trans (referencePath R)) (split L R)
      (split L R).continuous (split L R).source (split L R).target).symm z =
    (Path.Homotopy.reparam ((referencePath L').trans (referencePath R')) (split L' R')
      (split L' R').continuous (split L' R').source (split L' R').target).symm z
  rw [hp,hw]

private theorem eqToHom_trans_paths {X : Type*} [TopologicalSpace X] {a b : X}
    {p q r : Path a b} (e : p=q) (f : q=r) (h : p=r) :
    eqToHom (congrArg PObj e) ≫ eqToHom (congrArg PObj f) =
      eqToHom (congrArg PObj h) := by subst q; subst r; simp

private theorem eqToHom_symm_paths {X : Type*} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (e : p=q) :
    eqToHom (congrArg PObj e.symm) ≫ eqToHom (congrArg PObj e) = 𝟙 (PObj q) := by
  subst q
  simp

/-- The exact common equal-duration manuscript reference tracks are
compatible with every finite reassociation route, including nested
contexts and inverse routes. The only cast is the proved strict
equality of the common reference paths. -/
theorem reference_coherence {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    classOf (referenceTrack T) ≫ ambientRoute R =
      eqToHom (congrArg PObj (route_reference_path R)) ≫ classOf (referenceTrack U) := by
  induction R with
  | ident T =>
    simp only [ambientRoute,Category.comp_id,eqToHom_refl,Category.id_comp]
  | rotate l m r =>
    have h := root_reference_class l m r
    rw [cast_source (route_reference_path (Route.rotate l m r)) (referenceTrack (.node l (.node m r)))] at h
    exact h
  | trans H J ihH ihJ =>
    rw [ambientRoute,←Category.assoc,ihH,Category.assoc,ihJ,←Category.assoc,eqToHom_trans_paths
      (route_reference_path H) (route_reference_path J) (route_reference_path (.trans H J))]
  | @symm a b T U R ih =>
    rw [ambientRoute]
    apply (cancel_mono (ambientRoute R)).mp
    rw [Category.assoc,Groupoid.inv_comp,Category.comp_id,Category.assoc,ih,
      ←Category.assoc,eqToHom_symm_paths (route_reference_path R),Category.id_comp]
  | @left a b c L L' R N ih =>
    rw [ambientRoute,←node_reference_class L N,←node_reference_class L' N,
      Category.assoc,←horizontal_comp,Category.comp_id,ih]
    have h := horizontal_comp (eqToHom (congrArg PObj (route_reference_path R)))
      (classOf (referenceTrack L')) (𝟙 (PObj (referencePath N))) (classOf (referenceTrack N))
    rw [Category.id_comp] at h
    rw [h,←Category.assoc,horizontal_cast_left (route_reference_path R) (referencePath N),split_nodes_compatible
      (route_reference_path R) rfl (route_duration R) rfl (route_reference_path (.left R N)),Category.assoc]
  | @right a b c L R R' H ih =>
    rw [ambientRoute,←node_reference_class L R,←node_reference_class L R',
      Category.assoc,←horizontal_comp,Category.comp_id,ih]
    have h := horizontal_comp (𝟙 (PObj (referencePath L))) (classOf (referenceTrack L))
      (eqToHom (congrArg PObj (route_reference_path H))) (classOf (referenceTrack R'))
    rw [Category.id_comp] at h
    rw [h,←Category.assoc,horizontal_cast_right (referencePath L) (route_reference_path H),split_nodes_compatible
      rfl (route_reference_path H) rfl (route_duration H) (route_reference_path (.right L H)),Category.assoc]

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
