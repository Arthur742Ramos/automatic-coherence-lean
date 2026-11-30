module

public import Mathlib
public import AutomaticCoherence.GeometricAmbientUnitLaws

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
open unitInterval GeometricTrackClasses

noncomputable section

private def idpath : Path (0:I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩

private def accel : C(I,I) :=
  ⟨fun t => ⟨Path.Homotopy.transReflReparamAux t,Path.Homotopy.transReflReparamAux_mem_I t⟩,
    Path.Homotopy.continuous_transReflReparamAux.subtype_mk _⟩

private theorem accel0 : accel 0=0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
private theorem accel1 : accel 1=1 := Subtype.ext Path.Homotopy.transReflReparamAux_one

private def parameter : C(I×I,I) := (Path.Homotopy.transRefl idpath).toContinuousMap

private theorem parameter0 (t : I) : parameter (0,t)=accel t := by
  change Path.Homotopy.transRefl idpath (0,t)=accel t
  rw [(Path.Homotopy.transRefl idpath).apply_zero]
  rw [Path.Homotopy.trans_refl_reparam idpath]
  rfl

private theorem parameter1 (t : I) : parameter (1,t)=t :=
  (Path.Homotopy.transRefl idpath).apply_one t

private theorem parameter_source (t : I) : parameter (t,0)=0 :=
  (Path.Homotopy.transRefl idpath).source t

private theorem parameter_target (t : I) : parameter (t,1)=1 :=
  (Path.Homotopy.transRefl idpath).target t

private def start : C(I,I×I) := ⟨fun t => (0,accel t),continuous_const.prodMk accel.continuous⟩
private def finish : C(I,I×I) := ⟨fun t => (1,t),continuous_const.prodMk continuous_id⟩
private def midLeft : C(I,I×I) := ⟨fun t => (1,accel t),continuous_const.prodMk accel.continuous⟩
private def midRight : C(I,I×I) := ⟨fun t => (0,t),continuous_const.prodMk continuous_id⟩

private def left1 : start.Homotopy midLeft :=
  ⟨⟨fun z => (z.1,accel z.2),continuous_fst.prodMk (accel.continuous.comp continuous_snd)⟩,
    fun _ => rfl,fun _ => rfl⟩
private def left2 : midLeft.Homotopy finish :=
  ⟨⟨fun z => (1,parameter z),continuous_const.prodMk parameter.continuous⟩,
    fun t => Prod.ext rfl (parameter0 t),fun t => Prod.ext rfl (parameter1 t)⟩
private def right1 : start.Homotopy midRight :=
  ⟨⟨fun z => (0,parameter z),continuous_const.prodMk parameter.continuous⟩,
    fun t => Prod.ext rfl (parameter0 t),fun t => Prod.ext rfl (parameter1 t)⟩
private def right2 : midRight.Homotopy finish :=
  ⟨⟨id,continuous_id⟩,fun _ => rfl,fun _ => rfl⟩
private def L := left1.trans left2
private def R := right1.trans right2

private theorem L_source (s : I) : (L (s,0)).2=0 := by
  unfold L
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact accel0
  · exact parameter_source _
private theorem R_source (s : I) : (R (s,0)).2=0 := by
  unfold R
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact parameter_source _
  · rfl
private theorem L_target (s : I) : (L (s,1)).2=1 := by
  unfold L
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact accel1
  · exact parameter_target _
private theorem R_target (s : I) : (R (s,1)).2=1 := by
  unfold R
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact parameter_target _
  · rfl

variable {Y : Type*} [TopologicalSpace Y] {a b : Y} {p q : Path a b}

private theorem rightUnitFormula (p : Path a b) (s t : I) :
    (Path.Homotopy.transRefl p) (s,t)=p (parameter (s,t)) :=
  (right_unitor_eval p.toContinuousMap idpath p (fun _ => rfl) (s,t)).symm

private theorem preWhiskerFormula (H : p.Homotopy q) (s t : I) :
    (H.hcomp (Path.Homotopy.refl (Path.refl b))) (s,t)=H (s,accel t) := by
  rw [Path.Homotopy.hcomp_apply]
  by_cases h : (t:ℝ)≤1/2
  · rw [dif_pos h]
    have accel_e : accel t=⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1,h⟩⟩ :=
      Subtype.ext (if_pos h)
    rw [accel_e]
    rfl
  · rw [dif_neg h]
    have e : accel t=1 := Subtype.ext (if_neg h)
    rw [e,H.target]
    rfl

private theorem L_eval (H : p.Homotopy q) :
    H.toContinuousMap.comp L.toContinuousMap =
      ((H.hcomp (Path.Homotopy.refl (Path.refl b))).trans (Path.Homotopy.transRefl q)).toContinuousMap := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change H (L (s,t))=
    ((H.hcomp (Path.Homotopy.refl (Path.refl b))).trans (Path.Homotopy.transRefl q)) (s,t)
  unfold L
  rw [ContinuousMap.Homotopy.trans_apply,Path.Homotopy.trans_apply]
  split_ifs
  · exact (preWhiskerFormula H _ t).symm
  · change H (1,parameter (_,t))=_
    rw [H.apply_one,rightUnitFormula]
    rfl

private theorem R_eval (H : p.Homotopy q) :
    H.toContinuousMap.comp R.toContinuousMap =
      ((Path.Homotopy.transRefl p).trans H).toContinuousMap := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change H (R (s,t))=((Path.Homotopy.transRefl p).trans H) (s,t)
  unfold R
  rw [ContinuousMap.Homotopy.trans_apply,Path.Homotopy.trans_apply]
  split_ifs
  · change H (0,parameter (_,t))=_
    rw [H.apply_zero,rightUnitFormula]
    rfl
  · rfl

/-- Independent square interpolation establishes the ambient right
unitor's actual naturality, prior to interpreting any native filler. -/
theorem ambientRightNaturality (H : p.Homotopy q) :
    relation ((H.hcomp (Path.Homotopy.refl (Path.refl b))).trans (Path.Homotopy.transRefl q))
      ((Path.Homotopy.transRefl p).trans H) := by
  let A : C(I×(I×I),I) := linearInterval.comp ⟨fun z => (z.1,((L z.2).1,(R z.2).1)),
    continuous_fst.prodMk ((continuous_fst.comp (L.continuous.comp continuous_snd)).prodMk
      (continuous_fst.comp (R.continuous.comp continuous_snd)))⟩
  let B : C(I×(I×I),I) := linearInterval.comp ⟨fun z => (z.1,((L z.2).2,(R z.2).2)),
    continuous_fst.prodMk ((continuous_snd.comp (L.continuous.comp continuous_snd)).prodMk
      (continuous_snd.comp (R.continuous.comp continuous_snd)))⟩
  let W := H.toContinuousMap.comp (A.prodMk B)
  have Q : (H.toContinuousMap.comp L.toContinuousMap).HomotopyRel
      (H.toContinuousMap.comp R.toContinuousMap) trackBoundary := by
    refine ⟨⟨W,?_,?_⟩,?_⟩
    · intro x
      change H (linearInterval (0,((L x).1,(R x).1)),linearInterval (0,((L x).2,(R x).2)))=H (L x)
      rw [linearInterval_zero,linearInterval_zero]
    · intro x
      change H (linearInterval (1,((L x).1,(R x).1)),linearInterval (1,((L x).2,(R x).2)))=H (R x)
      rw [linearInterval_one,linearInterval_one]
    · intro t x hx
      obtain ⟨s,u⟩ := x
      change s=0 ∨ s=1 ∨ u=0 ∨ u=1 at hx
      change H (linearInterval (t,((L (s,u)).1,(R (s,u)).1)),
        linearInterval (t,((L (s,u)).2,(R (s,u)).2)))=H (L (s,u))
      rcases hx with rfl|rfl|rfl|rfl
      · rw [L.apply_zero,R.apply_zero,linearInterval_same,linearInterval_same]
      · rw [L.apply_one,R.apply_one,linearInterval_same,linearInterval_same]
      · have e : L (s,0) = ((L (s,0)).1,0) := Prod.ext rfl (L_source s)
        rw [L_source,R_source,linearInterval_same,e,H.source,H.source]
      · have e : L (s,1) = ((L (s,1)).1,1) := Prod.ext rfl (L_target s)
        rw [L_target,R_target,linearInterval_same,e,H.target,H.target]
  exact ⟨Q.cast (L_eval H) (R_eval H)⟩

end
end HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
