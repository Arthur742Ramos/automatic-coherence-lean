module

public import Mathlib
public import AutomaticCoherence.NativeGeometricLocalFunctor
public import AutomaticCoherence.GeometricTrackCompositionNaturality

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
open unitInterval GeometricTrackClasses

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem right_unitor_eval (f : C(X,Y)) {a b : X} {a' b' : Y}
    (p : Path a b) (P : Path a' b') (hp : ∀ t, f (p t)=P t) (z : I×I) :
    f (Path.Homotopy.transRefl p z)=Path.Homotopy.transRefl P z := by
  unfold Path.Homotopy.transRefl Path.Homotopy.reparam
  exact hp _

theorem left_unitor_eval (f : C(X,Y)) {a b : X} {a' b' : Y}
    (p : Path a b) (P : Path a' b') (hp : ∀ t, f (p t)=P t) (z : I×I) :
    f (Path.Homotopy.reflTrans p z)=Path.Homotopy.reflTrans P z := by
  unfold Path.Homotopy.reflTrans
  change f (Path.Homotopy.transRefl p.symm (z.1,symm z.2)) =
    Path.Homotopy.transRefl P.symm (z.1,symm z.2)
  exact right_unitor_eval f p.symm P.symm (fun t => hp (symm t)) _

noncomputable def linearInterval : C(I×(I×I),I) := by
  let h (z : I×(I×I)) := (1-(z.1:ℝ))*(z.2.1:ℝ)+(z.1:ℝ)*(z.2.2:ℝ)
  have inI (z : I×(I×I)) : h z∈Set.Icc (0:ℝ) 1 := by
    constructor <;> dsimp [h]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2) z.2.1.property.1) (mul_nonneg z.1.property.1 z.2.2.property.1)
    · calc
        _ ≤ (1 - (z.1:ℝ))*1 + (z.1:ℝ)*1 := add_le_add
          (mul_le_mul_of_nonneg_left z.2.1.property.2 (sub_nonneg.mpr z.1.property.2))
          (mul_le_mul_of_nonneg_left z.2.2.property.2 z.1.property.1)
        _ = 1 := by ring
  refine ⟨fun z => ⟨h z,inI z⟩,?_⟩
  apply Continuous.subtype_mk
  unfold h
  fun_prop

theorem linearInterval_zero (x y : I) : linearInterval (0,(x,y))=x := by
  apply Subtype.ext
  change (1-0)*(x:ℝ)+0*(y:ℝ)=x.val
  ring

theorem linearInterval_one (x y : I) : linearInterval (1,(x,y))=y := by
  apply Subtype.ext
  change (1-1)*(x:ℝ)+1*(y:ℝ)=y.val
  ring

theorem linearInterval_same (s x : I) : linearInterval (s,(x,x))=x := by
  apply Subtype.ext
  change (1-(s:ℝ))*(x:ℝ)+(s:ℝ)*(x:ℝ)=x.val
  ring

/-- Genuine square interpolation in the convex interval; comparing
two tracks requires equality at the literal square boundary. -/
noncomputable def compareInterval {a b : I} {p q : Path a b} (F G : p.Homotopy q) :
    F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary := by
  let H := linearInterval.comp ⟨fun (z : I×(I×I)) => (z.1,(F z.2,G z.2)),
    continuous_fst.prodMk ((F.continuous.comp continuous_snd).prodMk (G.continuous.comp continuous_snd))⟩
  refine ⟨⟨H,fun x => linearInterval_zero _ _,fun x => linearInterval_one _ _⟩,?_⟩
  intro t x hx
  have e : F x=G x := by
    obtain ⟨s,u⟩ := x
    change s=0 ∨ s=1 ∨ u=0 ∨ u=1 at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (F.apply_zero _).trans (G.apply_zero _).symm
    · exact (F.apply_one _).trans (G.apply_one _).symm
    · exact (F.source _).trans (G.source _).symm
    · exact (F.target _).trans (G.target _).symm
  change linearInterval (t,(F x,G x))=F x
  rw [←e,linearInterval_same]

noncomputable def half : I := ⟨1/2,by norm_num,by norm_num⟩

noncomputable def firstHalf : Path (0:I) half where
  toFun t := ⟨(t:ℝ)/2,by
    constructor; · linarith [t.property.1]
    · linarith [t.property.2]⟩
  continuous_toFun := (continuous_subtype_val.div_const _).subtype_mk (fun t => ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)
  source' := Subtype.ext (by norm_num)
  target' := Subtype.ext (by norm_num [half])

noncomputable def secondHalf : Path half (1:I) where
  toFun t := ⟨((t:ℝ)+1)/2,by
    constructor; · linarith [t.property.1]
    · linarith [t.property.2]⟩
  continuous_toFun := ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk (fun t => ⟨by simp only [Pi.add_apply]; linarith [t.property.1], by simp only [Pi.add_apply]; linarith [t.property.2]⟩)
  source' := Subtype.ext (by norm_num [half])
  target' := Subtype.ext (by norm_num)

theorem firstHalf_eval {a b c : Y} (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) (firstHalf t)=p t := by
  rw [Path.trans_apply]
  have h : (firstHalf t : ℝ)≤1/2 := by
    change (t:ℝ)/2≤1/2
    linarith [t.property.2]
  rw [dif_pos h]
  congr 1
  apply Subtype.ext
  change 2*((t:ℝ)/2) = t.val
  ring

theorem secondHalf_eval {a b c : Y} (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) (secondHalf t)=q t := by
  rw [Path.trans_apply]
  by_cases h : (secondHalf t : ℝ)≤1/2
  · have e : t=0 := Subtype.ext (by change (t:ℝ)=0; change ((t:ℝ)+1)/2≤1/2 at h; linarith [t.property.1])
    subst t
    rw [dif_pos h]
    have h0 : (secondHalf 0 : ℝ) = 1/2 := by
      change (((0:I):ℝ)+1)/2 = 1/2; norm_num
    have hm : 2*(secondHalf 0 : ℝ) ∈ I := by rw [h0]; exact ⟨by norm_num, by norm_num⟩
    have e : (⟨2*(secondHalf 0 : ℝ),hm⟩ : I)=1 := Subtype.ext (by change 2*(secondHalf 0 : ℝ) = 1; rw [h0]; norm_num)
    rw [e,p.target,q.source]
  · rw [dif_neg h]
    congr 1
    apply Subtype.ext
    change 2*(((t:ℝ)+1)/2)-1 = t.val
    ring

/-- Exact ambient right-unit identity in the independent geometric
target, with the actual Mathlib associator and unitor. -/
theorem ambientRight {a b c : Y} (p : Path a b) (q : Path b c) :
    relation ((Path.Homotopy.transAssoc p q (Path.refl c)).trans
      ((Path.Homotopy.refl p).hcomp (Path.Homotopy.transRefl q)))
      (Path.Homotopy.transRefl (p.trans q)) := by
  let U := (Path.Homotopy.transAssoc firstHalf secondHalf (Path.refl (1:I))).trans
    ((Path.Homotopy.refl firstHalf).hcomp (Path.Homotopy.transRefl secondHalf))
  let V := Path.Homotopy.transRefl (firstHalf.trans secondHalf)
  let f := (p.trans q).toContinuousMap
  have a₀ (t : I) : f (firstHalf t)=p t := firstHalf_eval p q t
  have a₁ (t : I) : f (secondHalf t)=q t := secondHalf_eval p q t
  have e (t : I) : f (Path.refl (1:I) t)=Path.refl c t := (p.trans q).target
  have L : f.comp U.toContinuousMap =
      ((Path.Homotopy.transAssoc p q (Path.refl c)).trans
        ((Path.Homotopy.refl p).hcomp (Path.Homotopy.transRefl q))).toContinuousMap := by
    apply ContinuousMap.ext
    exact trans_eval f _ _ _ _ (associator_eval f _ _ _ _ _ _ a₀ a₁ e)
      (hcomp_eval f _ _ _ _ (fun z => a₀ z.2) (right_unitor_eval f _ _ a₁))
  have R : f.comp V.toContinuousMap = (Path.Homotopy.transRefl (p.trans q)).toContinuousMap := by
    apply ContinuousMap.ext
    exact right_unitor_eval f _ _ (path_trans_eval f _ _ _ _ a₀ a₁)
  exact ⟨((compareInterval U V).compContinuousMap f).cast L R⟩

/-- Exact ambient triangle identity, retaining the constant middle
path and the same literal associator. -/
theorem ambientTriangle {a b c : Y} (p : Path a b) (q : Path b c) :
    relation ((Path.Homotopy.transAssoc p (Path.refl b) q).trans
      ((Path.Homotopy.refl p).hcomp (Path.Homotopy.reflTrans q)))
      ((Path.Homotopy.transRefl p).hcomp (Path.Homotopy.refl q)) := by
  let U := (Path.Homotopy.transAssoc firstHalf (Path.refl half) secondHalf).trans
    ((Path.Homotopy.refl firstHalf).hcomp (Path.Homotopy.reflTrans secondHalf))
  let V := (Path.Homotopy.transRefl firstHalf).hcomp (Path.Homotopy.refl secondHalf)
  let f := (p.trans q).toContinuousMap
  have a₀ (t : I) : f (firstHalf t)=p t := firstHalf_eval p q t
  have a₁ (t : I) : f (secondHalf t)=q t := secondHalf_eval p q t
  have e (t : I) : f (Path.refl half t)=Path.refl b t := by
    change f half=b
    rw [←firstHalf.target]
    exact (a₀ 1).trans p.target
  have L : f.comp U.toContinuousMap =
      ((Path.Homotopy.transAssoc p (Path.refl b) q).trans
        ((Path.Homotopy.refl p).hcomp (Path.Homotopy.reflTrans q))).toContinuousMap := by
    apply ContinuousMap.ext
    exact trans_eval f _ _ _ _ (associator_eval f _ _ _ _ _ _ a₀ e a₁)
      (hcomp_eval f _ _ _ _ (fun z => a₀ z.2) (left_unitor_eval f _ _ a₁))
  have R : f.comp V.toContinuousMap =
      ((Path.Homotopy.transRefl p).hcomp (Path.Homotopy.refl q)).toContinuousMap := by
    apply ContinuousMap.ext
    exact hcomp_eval f _ _ _ _ (right_unitor_eval f _ _ a₀) (fun z => a₁ z.2)
  exact ⟨((compareInterval U V).compContinuousMap f).cast L R⟩

end HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
