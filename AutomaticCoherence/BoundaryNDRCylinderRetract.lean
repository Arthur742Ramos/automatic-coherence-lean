module

public import Mathlib
public import AutomaticCoherence.FatStandardBoundaryNDR

@[expose] public section

open Filter
open scoped unitInterval Topology
namespace SSet
namespace BoundaryNDR

variable {T : Type*} [TopologicalSpace T] {A : Set T} (B : BoundaryNDR T A)

/-- The exact bottom and side of the relative homotopy cylinder. -/
def cylinderBoundary (A : Set T) : Set (unitInterval × T) :=
  {p | p.1=0 ∨ p.2∈A}

private noncomputable def cylinderNewTime (v u : unitInterval) : unitInterval where
  val := max 0 ((v.val : ℝ)-u.val)
  property := ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ u.property.1 |>.trans v.property.2)⟩

private noncomputable def cylinderMoveTime (v u : unitInterval) : unitInterval where
  val := min 1 ((v.val : ℝ)/u.val)
  property := ⟨le_min zero_le_one (div_nonneg v.property.1 u.property.1),min_le_left _ _⟩

private theorem continuous_cylinderNewTime :
    Continuous (fun p : unitInterval × unitInterval => cylinderNewTime p.1 p.2) := by
  apply Continuous.subtype_mk
  exact continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd))

private theorem continuousAt_cylinderMoveTime {p : unitInterval × unitInterval} (h : p.2≠0) :
    ContinuousAt (fun p : unitInterval × unitInterval => cylinderMoveTime p.1 p.2) p := by
  have ne : (p.2.val : ℝ) ≠ 0 := fun he => h (Subtype.ext he)
  rw [ContinuousAt,tendsto_subtype_rng]
  exact continuousAt_const.min (((continuous_subtype_val.comp continuous_fst).continuousAt).div
    ((continuous_subtype_val.comp continuous_snd).continuousAt) ne)

private noncomputable def bottomOrSideValue : unitInterval × T → T :=
  fun p => B.move (cylinderMoveTime p.1 (B.height p.2),p.2)

private theorem continuous_bottomOrSideValue :
    Continuous B.bottomOrSideValue := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : B.height p.2=0
  · have pA := (B.zero_iff p.2).mp h
    have val : B.bottomOrSideValue p = p.2 := B.fixed _ _ pA
    change Filter.Tendsto B.bottomOrSideValue (𝓝 p) (𝓝 (B.bottomOrSideValue p))
    rw [val]
    apply tendsto_nhds.mpr
    intro U openU pU
    have subset : (Set.univ : Set unitInterval) ×ˢ ({p.2} : Set T) ⊆ B.move ⁻¹' U := by
      rintro ⟨t,x⟩ ⟨_,hx⟩
      have ex : x=p.2 := hx
      subst x
      change B.move (t,p.2) ∈ U
      rwa [B.fixed t _ pA]
    obtain ⟨V,W,openV,openW,Vall,Wpoint,VW⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton
        (openU.preimage B.move.continuous) subset
    have wp : p.2∈W := Wpoint (Set.mem_singleton _)
    filter_upwards [(openW.preimage continuous_snd).mem_nhds wp] with q hq
    exact VW ⟨Vall (Set.mem_univ _),hq⟩
  · have H := continuousAt_cylinderMoveTime (p := (p.1,B.height p.2)) h
    have cpair : Continuous (fun q : unitInterval × T => (q.1, B.height q.2)) :=
      continuous_fst.prodMk (B.height.continuous.comp continuous_snd)
    have tm : ContinuousAt (fun q : unitInterval × T => cylinderMoveTime q.1 (B.height q.2)) p := by
      apply H.comp_of_eq (f := fun q : unitInterval × T => (q.1,B.height q.2)) cpair.continuousAt
      rfl
    exact B.move.continuous.continuousAt.comp (tm.prodMk continuous_snd.continuousAt)

/-- Literal continuous retraction from the entire cylinder onto its
bottom and its A-side. Compactness of the time interval controls the
only potentially singular chart change, when height tends to zero. -/
noncomputable def cylinderRetract :
    C(unitInterval × T,cylinderBoundary A) := by
  let f : unitInterval × T → unitInterval × T :=
    fun p => (cylinderNewTime p.1 (B.height p.2),B.bottomOrSideValue p)
  have c : Continuous f :=
    (continuous_cylinderNewTime.comp (continuous_fst.prodMk (B.height.continuous.comp continuous_snd))).prodMk
      B.continuous_bottomOrSideValue
  have mem (p : unitInterval × T) : f p ∈ cylinderBoundary A := by
    by_cases h : (p.1.val : ℝ) ≤ (B.height p.2).val
    · apply Or.inl
      apply Subtype.ext
      exact max_eq_left (sub_nonpos.mpr h)
    · have hc : B.height p.2<1 := (lt_of_not_ge h).trans_le p.1.property.2
      by_cases hz : B.height p.2=0
      · have pA := (B.zero_iff p.2).mp hz
        apply Or.inr
        change B.move (cylinderMoveTime p.1 (B.height p.2),p.2) ∈ A
        rw [B.fixed _ _ pA]
        exact pA
      have ht : cylinderMoveTime p.1 (B.height p.2)=1 := by
        apply Subtype.ext
        have pp : (0:ℝ)<(B.height p.2).val := lt_of_le_of_ne (B.height p.2).property.1
          (fun h => hz (Subtype.ext h.symm))
        exact min_eq_left ((le_div_iff₀ pp).2 (by simpa using le_of_lt (lt_of_not_ge h)))
      apply Or.inr
      change B.move (cylinderMoveTime p.1 (B.height p.2),p.2) ∈ A
      rw [ht]
      exact B.end_in _ hc
  exact ⟨fun p => ⟨f p,mem p⟩,c.subtype_mk mem⟩

theorem cylinderRetract_fixed (p : cylinderBoundary A) :
    B.cylinderRetract p.val=p := by
  apply Subtype.ext
  rcases p with ⟨⟨v,x⟩,h⟩
  change (cylinderNewTime v (B.height x),B.bottomOrSideValue (v,x))=(v,x)
  change v=0 ∨ x∈A at h
  rcases h with h|h
  · subst v
    have e : cylinderMoveTime 0 (B.height x)=0 := by
      apply Subtype.ext
      simp [cylinderMoveTime]
    apply Prod.ext
    · apply Subtype.ext
      exact max_eq_left (sub_nonpos.mpr (B.height x).property.1)
    · change B.move (cylinderMoveTime 0 (B.height x),x)=x
      rw [e,B.start]
  · have hz := (B.zero_iff x).mpr h
    apply Prod.ext
    · apply Subtype.ext
      change max 0 ((v.val : ℝ)-(B.height x).val) = v.val
      rw [hz]
      simpa using max_eq_right v.property.1
    · exact B.fixed _ _ h

/-- Homotopy extension for the actual chosen pair; no additional
separation or finite-dimensional assumptions on the target space. -/
noncomputable def extendToCylinder {Y : Type*} [TopologicalSpace Y]
    (f : C(cylinderBoundary A,Y)) : C(unitInterval × T,Y) :=
  f.comp B.cylinderRetract

theorem extendToCylinder_agrees {Y : Type*} [TopologicalSpace Y]
    (f : C(cylinderBoundary A,Y)) (p : cylinderBoundary A) :
    B.extendToCylinder f p.val=f p := by
  change f (B.cylinderRetract p.val)=f p
  rw [B.cylinderRetract_fixed]

end BoundaryNDR
end SSet
