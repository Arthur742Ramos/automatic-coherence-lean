module

public import Mathlib
public import AutomaticCoherence.EqualDurationRootRotation

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
open FillerTrees GeometricTrack GeometricTrackClasses unitInterval
open private half firstHalf secondHalf firstHalf_eval secondHalf_eval from GeometricAmbientUnitLaws
open private low high from EqualDurationTreeWarp

noncomputable section
variable {K : KanComplex}

private def unitStretch (n : Nat) (h : 0<n) : TimedPath n (0:I) 1 where
  run := ⟨fun t => ⟨(t:ℝ)/(n:ℝ), ⟨div_nonneg t.property.1 (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast h : (0:ℝ)<n)).mpr t.property.2⟩⟩,
      (continuous_subtype_val.div_const _).subtype_mk (fun t => ⟨div_nonneg t.property.1 (Nat.cast_nonneg _),
        (div_le_one (by exact_mod_cast h : (0:ℝ)<n)).mpr t.property.2⟩)⟩
  source := Subtype.ext (by simp [beginAt])
  target := Subtype.ext (by
    have hn : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt h
    change (n:ℝ)/(n:ℝ)=1
    exact div_self hn)

private def splitWarp (n m : Nat) (hn : 0<n) (hm : 0<m) : Path (0:I) 1 :=
  (TimedPath.append (low n (unitStretch n hn)) (high m (unitStretch m hm)) hm).normalized

private theorem split_left {n m : Nat} {hn : 0<n} {hm : 0<m} {t : I}
    (h : ((n+m:Nat):ℝ)*(t:ℝ)≤n) :
    splitWarp n m hn hm t=firstHalf ((unitStretch n hn).eval (((n+m:Nat):ℝ)*(t:ℝ))) := by
  change (TimedPath.append _ _ hm).eval (((n+m:Nat):ℝ)*(t:ℝ))=_
  rw [TimedPath.append_eval,if_pos h,low_eval]

private theorem split_right {n m : Nat} {hn : 0<n} {hm : 0<m} {t : I}
    (h : ¬(((n+m:Nat):ℝ)*(t:ℝ)≤n)) :
    splitWarp n m hn hm t=secondHalf ((unitStretch m hm).eval (((n+m:Nat):ℝ)*(t:ℝ)-n)) := by
  change (TimedPath.append _ _ hm).eval (((n+m:Nat):ℝ)*(t:ℝ))=_
  rw [TimedPath.append_eval,if_neg h,high_eval]

private theorem unitStretch_mul_eq {n : Nat} (hn : 0<n) {x : ℝ} (h₀ : 0≤x) (h₁ : x≤n) :
    (n:ℝ)*(((unitStretch n hn).eval x):ℝ)=x := by
  let z : Clock n := ⟨x,h₀,h₁⟩
  have h := (unitStretch n hn).eval_in_range z
  change (unitStretch n hn).eval x=(unitStretch n hn).run z at h
  rw [h]
  change (n:ℝ)*(x/(n:ℝ))=x
  have e : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

private theorem node_reference_split {a b c : K.Obj} (L : Tree K a b) (R : Tree K b c) (t : I) :
    ((referencePath L).trans (referencePath R))
      (splitWarp (duration L) (duration R) (duration_pos L) (duration_pos R) t)=
      referencePath (.node L R) t := by
  let n := duration L
  let m := duration R
  let x : ℝ := ((n+m:Nat):ℝ)*(t:ℝ)
  have x₀ : 0≤x := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have x₁ : x≤(n:ℝ)+(m:ℝ) := by
    dsimp [x]; rw [Nat.cast_add]; nlinarith [Nat.cast_nonneg (α:=ℝ) (n+m),t.property.2]
  change ((referencePath L).trans (referencePath R))
      (splitWarp n m (duration_pos L) (duration_pos R) t)=
      (TimedPath.append (timedTree L) (timedTree R) (duration_pos R)).eval x
  rw [TimedPath.append_eval]
  by_cases h : x≤n
  · rw [split_left h,firstHalf_eval,if_pos h]
    change (timedTree L).eval ((n:ℝ)*(((unitStretch n (duration_pos L)).eval x):ℝ))=_
    rw [unitStretch_mul_eq _ x₀ h]
  · rw [split_right h,secondHalf_eval,if_neg h]
    change (timedTree R).eval ((m:ℝ)*(((unitStretch m (duration_pos R)).eval (x-n)):ℝ))=_
    rw [unitStretch_mul_eq _ (by linarith) (by linarith)]

private def split {a b c : K.Obj} (L : FillerTrees.Tree K a b) (R : FillerTrees.Tree K b c) := splitWarp (duration L) (duration R) (duration_pos L) (duration_pos R)

def splitTrack {a b c : K.Obj} (L : Tree K a b) (R : Tree K b c) :
    (referencePath (.node L R)).Homotopy ((referencePath L).trans (referencePath R)) := by
  let w := split L R
  let p := (referencePath L).trans (referencePath R)
  exact Path.Homotopy.cast (Path.Homotopy.reparam p w w.continuous w.source w.target).symm
    (Path.ext (funext (node_reference_split L R))) rfl

private def leg_left {a b : K.Obj} (L : Tree K a b) := by
  let v := warp L
  exact firstHalf.reparam v v.continuous v.source v.target

private def leg_right {a b : K.Obj} (R : Tree K a b) := by
  let v := warp R
  exact secondHalf.reparam v v.continuous v.source v.target

private theorem split_dyadic_clock {a b c : K.Obj} (L : Tree K a b) (R : Tree K b c) (t : I) :
    ((leg_left L).trans (leg_right R)) (split L R t)=warp (.node L R) t := by
  let n := duration L
  let m := duration R
  let x : ℝ := ((n+m:Nat):ℝ)*(t:ℝ)
  have x₀ : 0≤x := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have x₁ : x≤(n:ℝ)+(m:ℝ) := by
    dsimp [x]; rw [Nat.cast_add]; nlinarith [Nat.cast_nonneg (α:=ℝ) (n+m),t.property.2]
  change ((leg_left L).trans (leg_right R))
    (splitWarp n m (duration_pos L) (duration_pos R) t) =
    (warpClock (.node L R)).eval x
  rw [warpClock_eval_node]
  by_cases h : x≤n
  · rw [split_left h,firstHalf_eval,if_pos h]
    change firstHalf ((warpClock L).eval ((n:ℝ)*(((unitStretch n (duration_pos L)).eval x):ℝ)))=_
    rw [unitStretch_mul_eq _ x₀ h]
  · rw [split_right h,secondHalf_eval,if_neg h]
    change secondHalf ((warpClock R).eval ((m:ℝ)*(((unitStretch m (duration_pos R)).eval (x-n)):ℝ)))=_
    rw [unitStretch_mul_eq _ (by linarith) (by linarith)]

private def stdPath : Path (0:I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩

private theorem half_concat : firstHalf.trans secondHalf=stdPath := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split_ifs
  · apply Subtype.ext
    change (2*(t:ℝ))/2=t.val
    ring
  · apply Subtype.ext
    change (2*(t:ℝ)-1+1)/2=t.val
    ring

/-- Reference comparison for a parent tree factors through the actual
continuous duration split and the two simultaneous child references. -/
theorem node_reference_relation {a b c : K.Obj} (L : Tree K a b) (R : Tree K b c) :
    relation ((splitTrack L R).trans ((referenceTrack L).hcomp (referenceTrack R)))
      (referenceTrack (.node L R)) := by
  let w := split L R
  let wL := warp L
  let wR := warp R
  let D := (leg_left L).trans (leg_right R)
  let G := ((geom L).trans (geom R)).toContinuousMap
  let A : (warp (.node L R)).Homotopy D := Path.Homotopy.cast
    (Path.Homotopy.reparam D w w.continuous w.source w.target).symm
    (Path.ext (funext (split_dyadic_clock L R))) rfl
  let B := (Path.Homotopy.reparam firstHalf wL wL.continuous wL.source wL.target).symm
  let C := (Path.Homotopy.reparam secondHalf wR wR.continuous wR.source wR.target).symm
  let U := Path.Homotopy.cast (B.hcomp C) rfl half_concat
  let V : (warp (.node L R)).Homotopy stdPath := by
    let v := warp (.node L R)
    exact Path.Homotopy.cast
      (Path.Homotopy.reparam stdPath v v.continuous v.source v.target).symm (Path.ext rfl) rfl
  have φ (t : I) : G (D t)=((referencePath L).trans (referencePath R)) t := by
    apply path_trans_eval G
    · intro s
      change ((geom L).trans (geom R)) (firstHalf (warp L s))=_
      rw [firstHalf_eval,warp_reference]
    · intro s
      change ((geom L).trans (geom R)) (secondHalf (warp R s))=_
      rw [secondHalf_eval,warp_reference]
  have ea (z : I×I) : G (A z)=splitTrack L R z := by
    unfold A splitTrack Path.Homotopy.reparam
    exact φ _
  have eb (z : I×I) : G (B z)=referenceTrack L z := by
    unfold B referenceTrack Path.Homotopy.reparam
    exact firstHalf_eval _ _ _
  have ec (z : I×I) : G (C z)=referenceTrack R z := by
    unfold C referenceTrack Path.Homotopy.reparam
    exact secondHalf_eval _ _ _
  have ev (z : I×I) : G (V z)=referenceTrack (.node L R) z := by
    unfold V referenceTrack Path.Homotopy.reparam
    rfl
  have eu (z : I×I) : G (U z)=((referenceTrack L).hcomp (referenceTrack R)) z :=
    hcomp_eval G B C _ _ eb ec z
  let rel := compareInterval (A.trans U) V
  exact ⟨(rel.compContinuousMap G).cast
    (ContinuousMap.ext (trans_eval G A U _ _ ea eu)) (ContinuousMap.ext ev)⟩

theorem node_reference_class {a b c : K.Obj} (L : Tree K a b) (R : Tree K b c) :
    classOf (splitTrack L R) ≫ horizontal (classOf (referenceTrack L)) (classOf (referenceTrack R)) =
      classOf (referenceTrack (.node L R)) := by
  rw [←classOf_hcomp,←classOf_trans]
  exact (classOf_eq_iff _ _).mpr (node_reference_relation L R)

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration
