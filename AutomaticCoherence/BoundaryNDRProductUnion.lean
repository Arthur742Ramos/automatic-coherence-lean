module

public import Mathlib
public import AutomaticCoherence.BoundaryNDRHomotopyExtension
public import AutomaticCoherence.FatCompatibleNDRPairs

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped unitInterval
namespace SSet.BoundaryNDR
open unitInterval
open private cylinderMoveTime bottomOrSideValue continuous_bottomOrSideValue from BoundaryNDRCylinderRetract

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {A : Set P} {B : Set Q}

private def mulTime (a b : I) : I :=
  ⟨(a : ℝ)*(b : ℝ),⟨mul_nonneg a.property.1 b.property.1,
    mul_le_one₀ a.property.2 b.property.1 b.property.2⟩⟩

private theorem continuous_mulTime : Continuous (fun x : I×I => mulTime x.1 x.2) :=
  (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private theorem mulTime_zero_left (b : I) : mulTime 0 b=0 := Subtype.ext (zero_mul _)
private theorem mulTime_zero_right (a : I) : mulTime a 0=0 := Subtype.ext (mul_zero _)
private theorem mulTime_one_left (b : I) : mulTime 1 b=b := Subtype.ext (one_mul _)

private theorem scaledMove_zero (E : BoundaryNDR P A) (p : P) :
    bottomOrSideValue E (0,p)=p := by
  change E.move (cylinderMoveTime 0 (E.height p),p)=p
  have e : cylinderMoveTime 0 (E.height p)=0 := Subtype.ext (by simp [cylinderMoveTime])
  rw [e,E.start]

private theorem scaledMove_fixed (E : BoundaryNDR P A) (t : I) (p : P) (h : p∈A) :
    bottomOrSideValue E (t,p)=p :=
  E.fixed _ _ h

private theorem scaledMove_end (E : BoundaryNDR P A) (t : I) (p : P)
    (order : E.height p≤t) (small : E.height p<1) :
    bottomOrSideValue E (t,p)∈A := by
  by_cases h : E.height p=0
  · have hz := (E.zero_iff p).mp h
    rwa [scaledMove_fixed E t p hz]
  · have pos : 0<(E.height p : ℝ) := lt_of_le_of_ne (E.height p).property.1
      (fun e => h (Subtype.ext e.symm))
    have e : cylinderMoveTime t (E.height p)=1 := Subtype.ext
      (min_eq_left ((one_le_div pos).mpr order))
    change E.move (cylinderMoveTime t (E.height p),p)∈A
    rw [e]
    exact E.end_in p small

/-- Product-union NDR data with relative boundary consisting of
either marked factor. Time for one factor is scaled by the other
factor's height; this literally fixes the union, not just its
intersection. -/
noncomputable def productUnion (E : BoundaryNDR P A) (F : BoundaryNDR Q B) :
    BoundaryNDR (P×Q) {p | p.1∈A ∨ p.2∈B} where
  height := ⟨fun p => min (E.height p.1) (F.height p.2),by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp E.height.continuous).comp continuous_fst).min
      ((continuous_subtype_val.comp F.height.continuous).comp continuous_snd)⟩
  move := ⟨fun p => (bottomOrSideValue E (mulTime p.1 (F.height p.2.2),p.2.1),
    bottomOrSideValue F (mulTime p.1 (E.height p.2.1),p.2.2)),by
    let t := continuous_fst (X := I) (Y := P×Q)
    let p := continuous_fst.comp (continuous_snd (X := I) (Y := P×Q))
    let q := continuous_snd.comp (continuous_snd (X := I) (Y := P×Q))
    exact ((continuous_bottomOrSideValue E).comp
      ((continuous_mulTime.comp (t.prodMk (F.height.continuous.comp q))).prodMk p)).prodMk
      ((continuous_bottomOrSideValue F).comp
        ((continuous_mulTime.comp (t.prodMk (E.height.continuous.comp p))).prodMk q))⟩
  zero_iff p := by
    change min (E.height p.1) (F.height p.2)=0 ↔ _
    rw [show min (E.height p.1) (F.height p.2)=0 ↔
        E.height p.1=0 ∨ F.height p.2=0 from by
      constructor
      · intro h
        rcases le_total (E.height p.1) (F.height p.2) with e|e
        · exact Or.inl ((min_eq_left e).symm.trans h)
        · exact Or.inr ((min_eq_right e).symm.trans h)
      · rintro (e|e)
        · rw [e,min_eq_left (by exact (F.height p.2).property.1)]
        · rw [e,min_eq_right (by exact (E.height p.1).property.1)]]
    exact or_congr (E.zero_iff p.1) (F.zero_iff p.2)
  start p := by
    change (bottomOrSideValue E (mulTime 0 (F.height p.2),p.1),
      bottomOrSideValue F (mulTime 0 (E.height p.1),p.2))=p
    rw [mulTime_zero_left,mulTime_zero_left,scaledMove_zero,scaledMove_zero]
  fixed t p hp := by
    change (bottomOrSideValue E (mulTime t (F.height p.2),p.1),
      bottomOrSideValue F (mulTime t (E.height p.1),p.2))=p
    rcases hp with h|h
    · rw [scaledMove_fixed E _ _ h,(E.zero_iff p.1).mpr h,mulTime_zero_right,scaledMove_zero]
    · rw [scaledMove_fixed F _ _ h,(F.zero_iff p.2).mpr h,mulTime_zero_right,scaledMove_zero]
  end_in p h := by
    change min (E.height p.1) (F.height p.2)<1 at h
    change bottomOrSideValue E (mulTime 1 (F.height p.2),p.1) ∈ A ∨
      bottomOrSideValue F (mulTime 1 (E.height p.1),p.2) ∈ B
    rw [mulTime_one_left,mulTime_one_left]
    rcases le_total (E.height p.1) (F.height p.2) with e|e
    · rw [min_eq_left e] at h
      exact Or.inl (scaledMove_end E _ _ e h)
    · rw [min_eq_right e] at h
      exact Or.inr (scaledMove_end F _ _ e h)

/-- Transport literal NDR data along a homeomorphism, without
weakening the fixed-set clause. -/
noncomputable def pullbackHomeomorph (E : BoundaryNDR Q B) (e : P ≃ₜ Q) :
    BoundaryNDR P (e ⁻¹' B) where
  height := E.height.comp ⟨e,e.continuous⟩
  move := (⟨e.symm,e.symm.continuous⟩ : C(Q,P)).comp
    (E.move.comp ⟨fun p => (p.1,e p.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
  zero_iff p := E.zero_iff (e p)
  start p := by
    change e.symm (E.move (0,e p))=p
    rw [E.start,e.symm_apply_apply]
  fixed t p hp := by
    change e.symm (E.move (t,e p))=p
    rw [E.fixed _ _ hp,e.symm_apply_apply]
  end_in p h := by
    change e (e.symm (E.move (1,e p)))∈B
    rw [e.apply_symm_apply]
    exact E.end_in _ h

open SimplexCategory in
theorem oneSimplex_boundary_iff (p : (SimplexCategory.mk 1).toTopObj) :
    p ∈ simplexCoordinateBoundary 1 ↔ toTopObjOneHomeo p=0 ∨ toTopObjOneHomeo p=1 := by
  have sum : p.val 0+p.val 1=1 := toTopObj_one_add_eq_one p
  have t0 : toTopObjOneHomeo p=0 ↔ p.val 0=0 := by
    constructor
    · intro h
      exact NNReal.eq (congrArg (fun z : I => z.val) h)
    · intro h
      exact Subtype.ext (congrArg NNReal.toReal h)
  have t1 : toTopObjOneHomeo p=1 ↔ p.val 0=1 := by
    constructor
    · intro h
      exact NNReal.eq (congrArg (fun z : I => z.val) h)
    · intro h
      exact Subtype.ext (congrArg NNReal.toReal h)
  rw [t0,t1]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl hi
    · have hh : p.val 1=0 := hi
      exact Or.inr (by simpa only [hh,add_zero] using sum)
  · rintro (h|h)
    · exact ⟨0,h⟩
    · refine ⟨1,?_⟩
      have e : (1 : NNReal)+p.val 1=1+0 := by simpa only [h,add_zero] using sum
      exact add_left_cancel e

/-- Both endpoints of the actual interval, as an NDR pair. -/
noncomputable def intervalEnds :
    BoundaryNDR I {t : I | t=0 ∨ t=1} := by
  let e := SimplexCategory.toTopObjOneHomeo
  have setEq : e.symm ⁻¹' simplexCoordinateBoundary 1 = {t : I | t=0 ∨ t=1} := by
    ext t
    change e.symm t ∈ simplexCoordinateBoundary 1 ↔ _
    rw [oneSimplex_boundary_iff]
    change e (e.symm t)=0 ∨ e (e.symm t)=1 ↔ _
    rw [e.apply_symm_apply]
    rfl
  rw [←setEq]
  exact pullbackHomeomorph (FatCompatibleNDR.thinPair 1) e.symm

end SSet.BoundaryNDR
