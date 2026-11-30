module

public import Mathlib
public import AutomaticCoherence.EqualDurationRouteNormalForm

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrack GeometricTrackClasses unitInterval
open private family_naturality from GeometricAmbientTrackNaturality
open private aligned_morphism from EqualDurationReferenceCoherence

noncomputable section
variable {K : KanComplex}

theorem action_duration {a b : K.Obj} {T U : Tree K a b} (A : LeafAction T U) :
    duration T=duration U := by
  induction A with
  | leaf => rfl
  | node A B ihA ihB => exact congrArg₂ Nat.add ihA ihB

theorem action_warp_eval {a b : K.Obj} {T U : Tree K a b} (A : LeafAction T U) (t : ℝ) :
    (warpClock T).eval t=(warpClock U).eval t := by
  induction A generalizing t with
  | leaf => rfl
  | @node a b c L L' R R' A B ihA ihB =>
    rw [warpClock_eval_node L R,warpClock_eval_node L' R']
    have d := congrArg (fun n : Nat => (n:ℝ)) (action_duration A)
    simp only [d,ihA,ihB]

theorem action_warp {a b : K.Obj} {T U : Tree K a b} (A : LeafAction T U) :
    warp T=warp U := by
  apply Path.ext
  funext t
  change (warpClock T).eval ((duration T:ℝ)*(t:ℝ))=(warpClock U).eval ((duration U:ℝ)*(t:ℝ))
  rw [action_warp_eval A,action_duration A]

private def reparamPathMap {X : Type*} [TopologicalSpace X] {a b : X} (w : Path (0:I) 1) :
    C(Path a b,Path a b) where
  toFun p := p.reparam w w.continuous w.source w.target
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : Path a b×I => z.1 (w z.2))
    have ev : Continuous (fun z : Path a b×I => z.1 z.2) :=
      (Path.continuous_uncurry_iff (g := id)).mpr continuous_id
    exact ev.comp (continuous_fst.prodMk (w.continuous.comp continuous_snd))

private def reparamH {X : Type*} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (H : p.Homotopy q) (w : Path (0:I) 1) :
    ((reparamPathMap w) p).Homotopy ((reparamPathMap w) q) := by
  let m : C(I×I,I×I) := ⟨fun z => (z.1,w z.2),
    continuous_fst.prodMk (w.continuous.comp continuous_snd)⟩
  refine { toHomotopy := ⟨H.toContinuousMap.comp m, ?_, ?_⟩, prop' := ?_ }
  · intro t
    exact H.apply_zero (w t)
  · intro t
    exact H.apply_one (w t)
  · intro s t ht
    rcases ht with ht|ht
    · subst t
      change H (s,w 0)=p (w 0)
      rw [w.source,H.source,p.source]
    · rw [Set.mem_singleton_iff] at ht
      subst t
      change H (s,w 1)=p (w 1)
      rw [w.target,H.target,p.target]

/-- The exact simultaneous leafwise track from the manuscript: every
leaf has equal spatial duration, and every leaf runs at the same
homotopy time. The original tracks are not replaced by other tracks. -/
def equalDurationLeafTrack {a b : K.Obj} {T U : Tree K a b} (A : LeafAction T U) :
    (referencePath T).Homotopy (referencePath U) :=
  (reparamH (geometricLeafTrack A) (warp T)).cast (warp_reparam T) (by
    change (geom U).reparam (warp T) (warp T).continuous (warp T).source (warp T).target=referencePath U
    rw [action_warp A]
    exact warp_reparam U)

private theorem original_reparam_naturality {X : Type*} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (H : p.Homotopy q) (w : Path (0:I) 1) :
    classOf (reparamH H w) ≫ classOf (Path.Homotopy.reparam q w w.continuous w.source w.target).symm =
      classOf (Path.Homotopy.reparam p w w.continuous w.source w.target).symm ≫ classOf H := by
  let f : C(Path a b,Path a b) := reparamPathMap w
  let g := ContinuousMap.id (Path a b)
  let F (p : Path a b) : (f p).Homotopy (g p) :=
    (Path.Homotopy.reparam p w w.continuous w.source w.target).symm
  have cF : Continuous (fun z : I×Path a b => (F z.2).eval z.1) := by
    apply Path.continuous_uncurry_iff.mp
    have ev : Continuous (fun z : Path a b×I => z.1 z.2) :=
      (Path.continuous_uncurry_iff (g := id)).mpr continuous_id
    have aux : Continuous (fun z : (I×Path a b)×I =>
      (z.1.2,linearInterval (symm z.1.1,(z.2,w z.2)))) :=
      continuous_fst.snd.prodMk (linearInterval.continuous.comp ((continuous_symm.comp continuous_fst.fst).prodMk
        (continuous_snd.prodMk (w.continuous.comp continuous_snd))))
    exact ev.comp aux
  have h : asPath (reparamH H w)=(asPath H).map f.continuous := by
    apply Path.ext
    funext t
    rfl
  exact family_naturality F cF (asPath H) h (Path.map_id _).symm

theorem equal_duration_geometric_leaf_naturality {a b : K.Obj} {T U : Tree K a b}
    (A : LeafAction T U) :
    classOf (equalDurationLeafTrack A) ≫ classOf (referenceTrack U) =
      classOf (referenceTrack T) ≫ classOf (geometricLeafTrack A) := by
  have h := original_reparam_naturality (geometricLeafTrack A) (warp T)
  let p := (geom T).reparam (warp T) (warp T).continuous (warp T).source (warp T).target
  let q := (geom U).reparam (warp T) (warp T).continuous (warp T).source (warp T).target
  have e : p=referencePath T := warp_reparam T
  have f : q=referencePath U := by
    unfold q
    rw [action_warp A]
    exact warp_reparam U
  -- The endpoint casts do not change any geometric square.
  apply (cancel_epi (eqToHom (congrArg PObj e))).mp
  have j := aligned_morphism e f (reparamH (geometricLeafTrack A) (warp T))
    (equalDurationLeafTrack A) (fun _ => rfl)
  have k := aligned_morphism f rfl
    (Path.Homotopy.reparam (geom U) (warp T) (warp T).continuous (warp T).source (warp T).target).symm
    (referenceTrack U) (by
      intro z
      change (geom U) (linearInterval (symm z.1,(z.2,warp T z.2))) =
        (geom U) (linearInterval (symm z.1,(z.2,warp U z.2)))
      rw [action_warp A])
  have l := aligned_morphism e rfl
    (Path.Homotopy.reparam (geom T) (warp T) (warp T).continuous (warp T).source (warp T).target).symm
    (referenceTrack T) (fun _ => rfl)
  simp only [eqToHom_refl,Category.comp_id] at k l
  rw [←Category.assoc,←j,Category.assoc,←k,h,←Category.assoc, l,Category.assoc]

/-- The original selected horizontal leaf action in the exact
equal-duration reference coordinates of both leaf strings. -/
theorem leaf_action_equal_duration_transport (F : NewFillers K) {a b : K.Obj}
    {T U : Tree K a b} (A : LeafAction T U) :
    u F T ≫ classOf (K.realizedPath2 (leafAction F A)) =
      classOf (equalDurationLeafTrack A) ≫ u F U := by
  unfold u
  rw [Category.assoc,leaf_action_transport,←Category.assoc,
    ←equal_duration_geometric_leaf_naturality,Category.assoc]

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
