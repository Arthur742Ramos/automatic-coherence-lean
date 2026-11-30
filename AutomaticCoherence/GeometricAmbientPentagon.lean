module

public import Mathlib
public import AutomaticCoherence.GeometricAmbientUnitLaws
public import AutomaticCoherence.GeometricHorizontalClasses

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
open unitInterval GeometricTrackClasses
open private half firstHalf secondHalf firstHalf_eval secondHalf_eval from GeometricAmbientUnitLaws

private noncomputable def quarter : I := ⟨1/4,by norm_num,by norm_num⟩
private noncomputable def threeQuarter : I := ⟨3/4,by norm_num,by norm_num⟩

private noncomputable def segment (a b : I) : Path a b where
  toFun t := linearInterval (t,(a,b))
  continuous_toFun := linearInterval.continuous.comp (continuous_id.prodMk continuous_const)
  source' := linearInterval_zero a b
  target' := linearInterval_one a b

private theorem segment_value (a b t : I) :
    ((segment a b t : I):ℝ)=(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ) := rfl

private theorem quarter₀ (t : I) : segment 0 quarter t=firstHalf (firstHalf t) := by
  apply Subtype.ext
  rw [segment_value]
  change (1-(t:ℝ))*0+(t:ℝ)*(1/4) = ((t:ℝ)/2)/2
  ring

private theorem quarter₁ (t : I) : segment quarter half t=firstHalf (secondHalf t) := by
  apply Subtype.ext
  rw [segment_value]
  change (1-(t:ℝ))*(1/4)+(t:ℝ)*(1/2) = (((t:ℝ)+1)/2)/2
  ring

private theorem quarter₂ (t : I) : segment half threeQuarter t=secondHalf (firstHalf t) := by
  apply Subtype.ext
  rw [segment_value]
  change (1-(t:ℝ))*(1/2)+(t:ℝ)*(3/4) = (((t:ℝ)/2)+1)/2
  ring

private theorem quarter₃ (t : I) : segment threeQuarter 1 t=secondHalf (secondHalf t) := by
  apply Subtype.ext
  rw [segment_value]
  change (1-(t:ℝ))*(3/4)+(t:ℝ)*1 = ((((t:ℝ)+1)/2)+1)/2
  ring

variable {X : Type*} [TopologicalSpace X] {a b c d e : X}

noncomputable def pentagonLong (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    (((p.trans q).trans r).trans s).Homotopy (p.trans (q.trans (r.trans s))) :=
  ((Path.Homotopy.transAssoc p q r).hcomp (Path.Homotopy.refl s)).trans
    ((Path.Homotopy.transAssoc p (q.trans r) s).trans
      ((Path.Homotopy.refl p).hcomp (Path.Homotopy.transAssoc q r s)))

noncomputable def pentagonShort (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    (((p.trans q).trans r).trans s).Homotopy (p.trans (q.trans (r.trans s))) :=
  (Path.Homotopy.transAssoc (p.trans q) r s).trans
    (Path.Homotopy.transAssoc p q (r.trans s))

/-- The two composites use the actual ambient Mathlib associators and
pasting coordinates. They are homotopic relative to the entire square
boundary. The proof compares the universal four quarter-interval
paths, then maps their interval interpolation along the balanced
concatenation of the four supplied paths. -/
theorem ambientPentagon (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    relation (pentagonLong p q r s) (pentagonShort p q r s) := by
  let p₀ : Path (0:I) quarter := segment 0 quarter
  let p₁ : Path quarter half := segment quarter half
  let p₂ : Path half threeQuarter := segment half threeQuarter
  let p₃ : Path threeQuarter (1:I) := segment threeQuarter 1
  let f := ((p.trans q).trans (r.trans s)).toContinuousMap
  have e₀ (t : I) : f (p₀ t)=p t := by
    change ((p.trans q).trans (r.trans s)) (segment 0 quarter t)=_
    rw [quarter₀,firstHalf_eval,firstHalf_eval]
  have e₁ (t : I) : f (p₁ t)=q t := by
    change ((p.trans q).trans (r.trans s)) (segment quarter half t)=_
    rw [quarter₁,firstHalf_eval,secondHalf_eval]
  have e₂ (t : I) : f (p₂ t)=r t := by
    change ((p.trans q).trans (r.trans s)) (segment half threeQuarter t)=_
    rw [quarter₂,secondHalf_eval,firstHalf_eval]
  have e₃ (t : I) : f (p₃ t)=s t := by
    change ((p.trans q).trans (r.trans s)) (segment threeQuarter 1 t)=_
    rw [quarter₃,secondHalf_eval,secondHalf_eval]
  have L : f.comp (pentagonLong p₀ p₁ p₂ p₃).toContinuousMap =
      (pentagonLong p q r s).toContinuousMap := by
    apply ContinuousMap.ext
    unfold pentagonLong
    exact trans_eval f _ _ _ _
      (hcomp_eval f _ _ _ _ (associator_eval f _ _ _ _ _ _ e₀ e₁ e₂) (fun z => e₃ z.2))
      (trans_eval f _ _ _ _
        (associator_eval f _ _ _ _ _ _ e₀ (path_trans_eval f _ _ _ _ e₁ e₂) e₃)
        (hcomp_eval f _ _ _ _ (fun z => e₀ z.2) (associator_eval f _ _ _ _ _ _ e₁ e₂ e₃)))
  have R : f.comp (pentagonShort p₀ p₁ p₂ p₃).toContinuousMap =
      (pentagonShort p q r s).toContinuousMap := by
    apply ContinuousMap.ext
    unfold pentagonShort
    exact trans_eval f _ _ _ _
      (associator_eval f _ _ _ _ _ _ (path_trans_eval f _ _ _ _ e₀ e₁) e₂ e₃)
      (associator_eval f _ _ _ _ _ _ e₀ e₁ (path_trans_eval f _ _ _ _ e₂ e₃))
  exact ⟨((compareInterval (pentagonLong p₀ p₁ p₂ p₃) (pentagonShort p₀ p₁ p₂ p₃)).compContinuousMap f).cast L R⟩

/-- Ambient pentagon in the exact order required by Mathlib's Bicategory
pentagon axiom. Whiskering is the actual topological horizontal
functor on the endpoint path-space fundamental groupoids. -/
theorem ambientPentagon_classes (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    horizontal (classOf (Path.Homotopy.transAssoc p q r)) (𝟙 (PObj s)) ≫
      classOf (Path.Homotopy.transAssoc p (q.trans r) s) ≫
        horizontal (𝟙 (PObj p)) (classOf (Path.Homotopy.transAssoc q r s)) =
    classOf (Path.Homotopy.transAssoc (p.trans q) r s) ≫
      classOf (Path.Homotopy.transAssoc p q (r.trans s)) := by
  have main := (classOf_eq_iff _ _).mpr (ambientPentagon p q r s)
  simpa only [pentagonLong,pentagonShort,classOf_trans,classOf_hcomp,classOf_refl] using main

end HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
