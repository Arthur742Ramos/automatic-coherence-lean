module

public import Mathlib
public import AutomaticCoherence.BoundaryNDRProjectionHEP

@[expose] public section

open scoped unitInterval
namespace SSet.BoundaryNDR
open unitInterval
open private sideBottomMap sideBottomMap_bottom sideBottomMap_side from BoundaryNDRHomotopyExtension

private noncomputable def remainingTime (t s : I) : I :=
  ⟨max 0 ((t : ℝ)-(s : ℝ)),⟨le_max_left _ _,max_le zero_le_one
    ((sub_le_self _ s.property.1).trans t.property.2)⟩⟩

private theorem remainingTime_continuous : Continuous (fun z : I×I => remainingTime z.1 z.2) := by
  apply Continuous.subtype_mk
  exact continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd))

private theorem remainingTime_diag (t : I) : remainingTime t t=0 := by
  apply Subtype.ext
  simp [remainingTime]

private theorem remainingTime_end (t : I) : remainingTime 1 t=symm t := by
  apply Subtype.ext
  change max 0 (1-(t : ℝ))=1-(t : ℝ)
  exact max_eq_right (sub_nonneg.mpr t.property.2)

variable {P U V : Type*} [TopologicalSpace P] [TopologicalSpace U] [TopologicalSpace V]
  {A : Set P} (B : BoundaryNDR P A)

include B in
/-- Correct a fat lift at the exact prescribed boundary while tracking
its projected homotopy class. The boundary track has to be the reverse
of the projected initial homotopy; the resulting comparison then keeps
each marked point *fixed at every time*. -/
theorem correct_lift_with_projected_rel (q : C(U,V)) (f : C(P,V)) (j : C(P,U))
    (h : C(I×P,V))
    (start : ∀ x, h (0,x)=f x) (finish : ∀ x, h (1,x)=q (j x))
    (side : C(I×A,U)) (side0 : ∀ x : A, side (0,x)=j x.val)
    (sideProj : ∀ t (x : A), q (side (t,x))=h (symm t,x.val)) :
    ∃ g : C(P,U),
      (∀ x : A, g x.val=side (1,x)) ∧ Nonempty (f.HomotopyRel (q.comp g) A) := by
  let E := B.extendHomotopy j side side0
  let lift : C(P,U) := E.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  let comparisonParam (p : I×P) : I×P :=
    let r := B.cylinderRetract p
    (remainingTime p.1 r.val.1,r.val.2)
  have cparam : Continuous comparisonParam := by
    have c1 := continuous_fst.comp (continuous_subtype_val.comp B.cylinderRetract.continuous)
    have c2 := continuous_snd.comp (continuous_subtype_val.comp B.cylinderRetract.continuous)
    exact (remainingTime_continuous.comp (continuous_fst.prodMk c1)).prodMk c2
  let H : C(I×P,V) := h.comp ⟨comparisonParam,cparam⟩
  refine ⟨lift,fun x => B.extendHomotopy_side j side side0 1 x,⟨⟨⟨H,?_,?_⟩,?_⟩⟩⟩
  · intro x
    change h (comparisonParam (0,x))=f x
    have r := B.cylinderRetract_fixed (⟨(0,x),Or.inl rfl⟩ : cylinderBoundary A)
    unfold comparisonParam
    rw [r]
    change h (remainingTime 0 0,x)=_
    rw [remainingTime_diag,start]
  · intro x
    let r := B.cylinderRetract (1,x)
    change h (remainingTime 1 r.val.1,r.val.2) = q (sideBottomMap B j side side0 r)
    rw [remainingTime_end]
    rcases r.property with initial | marked
    · have e : r=⟨(0,r.val.2),Or.inl rfl⟩ := Subtype.ext (Prod.ext initial rfl)
      rw [e,sideBottomMap_bottom]
      change h (symm (0 : I),r.val.2)=_
      rw [symm_zero,finish]
    · let x' : A := ⟨r.val.2,marked⟩
      have e : r=⟨(r.val.1,x'.val),Or.inr x'.property⟩ := rfl
      rw [e,sideBottomMap_side]
      exact (sideProj r.val.1 x').symm
  · intro t x hx
    change h (comparisonParam (t,x))=f x
    have r := B.cylinderRetract_fixed (⟨(t,x),Or.inr hx⟩ : cylinderBoundary A)
    unfold comparisonParam
    rw [r]
    change h (remainingTime t t,x)=_
    rw [remainingTime_diag,start]

end SSet.BoundaryNDR
