module

public import Mathlib
public import AutomaticCoherence.EqualDurationTreeWarp

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrack GeometricTrackClasses unitInterval
open private half firstHalf secondHalf firstHalf_eval secondHalf_eval from GeometricAmbientUnitLaws

noncomputable section
variable {K : KanComplex}

private def acceleration : C(I,I) :=
  ⟨fun t => ⟨Path.Homotopy.transAssocReparamAux t,
    Path.Homotopy.transAssocReparamAux_mem_I t⟩,
    Path.Homotopy.continuous_transAssocReparamAux.subtype_mk _⟩

private def accelerationPath : Path (0:I) 1 :=
  ⟨acceleration,Subtype.ext Path.Homotopy.transAssocReparamAux_zero,
    Subtype.ext Path.Homotopy.transAssocReparamAux_one⟩

private theorem firstHalf_coe (t : I) : (firstHalf t : ℝ)=(t:ℝ)/2 := rfl
private theorem secondHalf_coe (t : I) : (secondHalf t : ℝ)=((t:ℝ)+1)/2 := rfl

private theorem accel_left (t : I) : acceleration (firstHalf (firstHalf t))=firstHalf t := by
  apply Subtype.ext
  change Path.Homotopy.transAssocReparamAux _=_
  have h : (firstHalf (firstHalf t):ℝ)≤1/4 := by simp only [firstHalf_coe]; linarith [t.property.2]
  unfold Path.Homotopy.transAssocReparamAux
  rw [if_pos h]
  simp only [firstHalf_coe]
  ring

private theorem accel_middle (t : I) : acceleration (firstHalf (secondHalf t))=secondHalf (firstHalf t) := by
  apply Subtype.ext
  change Path.Homotopy.transAssocReparamAux _=_
  have h2 : (firstHalf (secondHalf t):ℝ)≤1/2 := by
    simp only [firstHalf_coe,secondHalf_coe]; linarith [t.property.2]
  by_cases h : (firstHalf (secondHalf t):ℝ)≤1/4
  · have ht : (t:ℝ)=0 := by
      simp only [firstHalf_coe,secondHalf_coe] at h
      linarith [t.property.1]
    unfold Path.Homotopy.transAssocReparamAux
    rw [if_pos h]
    simp only [firstHalf_coe,secondHalf_coe,ht]
    norm_num
  · unfold Path.Homotopy.transAssocReparamAux
    rw [if_neg h,if_pos h2]
    simp only [firstHalf_coe,secondHalf_coe]
    ring

private theorem accel_right (t : I) : acceleration (secondHalf t)=secondHalf (secondHalf t) := by
  apply Subtype.ext
  change Path.Homotopy.transAssocReparamAux _=_
  have h : ¬ ((secondHalf t:ℝ)≤1/4) := by
    simp only [secondHalf_coe]; linarith [t.property.1]
  by_cases h2 : (secondHalf t:ℝ)≤1/2
  · have ht : (t:ℝ)=0 := by
      simp only [secondHalf_coe] at h2
      linarith [t.property.1]
    unfold Path.Homotopy.transAssocReparamAux
    rw [if_neg h,if_pos h2]
    simp only [secondHalf_coe,ht]
    norm_num
  · unfold Path.Homotopy.transAssocReparamAux
    rw [if_neg h,if_neg h2]
    simp only [secondHalf_coe]
    ring

/-- Literal arithmetic of the two dyadic traversals, with the two
smaller interval seams and their inclusive boundary cases preserved. -/
theorem root_warp_compatibility {a b c d : K.Obj}
    (L : Tree K a b) (M : Tree K b c) (N : Tree K c d) (t : I) :
    acceleration (warp (.node (.node L M) N) t)=warp (.node L (.node M N)) t := by
  let ti := ((duration L:ℝ)+(duration M:ℝ)+(duration N:ℝ))*(t:ℝ)
  change acceleration ((warpClock (.node (.node L M) N)).eval _) =
    (warpClock (.node L (.node M N))).eval _
  have hL : (duration (.node (.node L M) N):ℝ)*(t:ℝ)=ti := by simp [ti,duration,Nat.cast_add]
  have hR : (duration (.node L (.node M N)):ℝ)*(t:ℝ)=ti := by simp [ti,duration,Nat.cast_add,add_assoc]
  rw [hL,hR]
  rw [warpClock_eval_node (.node L M) N,warpClock_eval_node L (.node M N)]
  simp only [duration,Nat.cast_add]
  by_cases h : ti≤(duration L:ℝ)
  · have h₁ : ti≤(duration L:ℝ)+(duration M:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (duration M)]
    rw [if_pos h₁,if_pos h,warpClock_eval_node,if_pos h,accel_left]
  · rw [if_neg h,warpClock_eval_node M N]
    by_cases h₁ : ti≤(duration L:ℝ)+(duration M:ℝ)
    · have j : ti-(duration L:ℝ)≤duration M := by linarith
      rw [if_pos h₁,warpClock_eval_node L M,if_neg h,if_pos j,accel_middle]
    · have j : ¬ (ti-(duration L:ℝ)≤duration M) := by linarith
      rw [if_neg h₁,if_neg j,accel_right]
      congr 2
      ring

private def standardPath : Path (0:I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩

/-- The exact displayed reference track relation at a root rotation,
with the actual independent associator, relative to all four sides. -/
theorem root_reference_relation {a b c d : K.Obj}
    (L : Tree K a b) (M : Tree K b c) (N : Tree K c d) :
    relation
      ((referenceTrack (.node (.node L M) N)).trans
        (Path.Homotopy.transAssoc (geom L) (geom M) (geom N)))
      (Path.Homotopy.cast (referenceTrack (.node L (.node M N)))
        (route_reference_path (Route.rotate L M N)).symm rfl) := by
  let T := FillerTrees.Tree.node (.node L M) N
  let U := FillerTrees.Tree.node L (.node M N)
  let e := accelerationPath
  let w := warp T
  let v := warp U
  let G := (geom U).toContinuousMap
  have he : e.reparam w w.continuous w.source w.target=v :=
    Path.ext (funext (root_warp_compatibility L M N))
  let A := Path.Homotopy.cast (Path.Homotopy.reparam e w w.continuous w.source w.target).symm he rfl
  let B := Path.Homotopy.cast
    (Path.Homotopy.reparam standardPath e e.continuous e.source e.target).symm (by
      apply Path.ext; rfl) rfl
  let C := Path.Homotopy.cast
    (Path.Homotopy.reparam standardPath v v.continuous v.source v.target).symm (by
      apply Path.ext; rfl) rfl
  have φ (t : I) : G (e t)=geom T t := by
    change (geom U) (e t)=((geom L).trans (geom M)).trans (geom N) t
    rw [Path.Homotopy.trans_assoc_reparam (geom L) (geom M) (geom N)]
    rfl
  have eA (z : I×I) : G (A z)=referenceTrack T z := by
    unfold A referenceTrack Path.Homotopy.reparam
    exact φ _
  have eB (z : I×I) : G (B z)=Path.Homotopy.transAssoc (geom L) (geom M) (geom N) z := by
    unfold B Path.Homotopy.transAssoc Path.Homotopy.reparam
    rfl
  have eC (z : I×I) : G (C z)=
      Path.Homotopy.cast (referenceTrack U)
        (route_reference_path (Route.rotate L M N)).symm rfl z := by
    unfold C referenceTrack Path.Homotopy.reparam
    rfl
  let rel := compareInterval (A.trans B) C
  exact ⟨(rel.compContinuousMap G).cast
    (ContinuousMap.ext (trans_eval G A B _ _ eA eB))
    (ContinuousMap.ext eC)⟩

theorem root_reference_class {a b c d : K.Obj}
    (L : Tree K a b) (M : Tree K b c) (N : Tree K c d) :
    classOf (referenceTrack (.node (.node L M) N)) ≫
      classOf (Path.Homotopy.transAssoc (geom L) (geom M) (geom N)) =
    classOf (Path.Homotopy.cast (referenceTrack (.node L (.node M N)))
      (route_reference_path (Route.rotate L M N)).symm rfl) := by
  rw [←classOf_trans]
  exact (classOf_eq_iff _ _).mpr (root_reference_relation L M N)

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
