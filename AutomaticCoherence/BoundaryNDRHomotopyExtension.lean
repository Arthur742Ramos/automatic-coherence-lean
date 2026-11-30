module

public import Mathlib
public import AutomaticCoherence.BoundaryNDRCylinderRetract

@[expose] public section

open scoped unitInterval
namespace SSet
namespace BoundaryNDR
variable {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y] {A : Set T}
  (B : BoundaryNDR T A)

theorem isClosed (B : BoundaryNDR T A) : IsClosed A := by
  have E : A = B.height ⁻¹' ({0} : Set unitInterval) := by
    ext a
    exact (B.zero_iff a).symm
  rw [E]
  exact isClosed_singleton.preimage B.height.continuous

private noncomputable def sideBottomMap
    (F₀ : C(T,Y)) (Fₐ : C(unitInterval × A,Y))
    (agrees : ∀ a : A, Fₐ (0,a)=F₀ a.val) :
    C(cylinderBoundary A,Y) := by
  classical
  let Z := (cylinderBoundary A : Set (unitInterval×T))
  let G : Z→Y := fun p => if h : p.val.2∈A then Fₐ (p.val.1,⟨p.val.2,h⟩) else F₀ p.val.2
  let side : Set Z := {p | p.val.2∈A}
  let bottom : Set Z := {p | p.val.1=0}
  have cs : IsClosed side := B.isClosed.preimage (continuous_snd.comp continuous_subtype_val)
  have cb : IsClosed bottom := isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  have hS : ContinuousOn G side := by
    rw [continuousOn_iff_continuous_restrict]
    let k : side → unitInterval × A := fun p => (p.val.val.1,⟨p.val.val.2,p.property⟩)
    have kc : Continuous k :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          (fun p : side => p.property))
    convert Fₐ.continuous.comp kc using 1
    funext p
    change (if h : p.val.val.2∈A then Fₐ (p.val.val.1,⟨p.val.val.2,h⟩) else F₀ p.val.val.2) = _
    have hp : p.val.val.2∈A := p.property
    rw [dif_pos hp]
    rfl
  have hB : ContinuousOn G bottom := by
    apply (F₀.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
    intro p hp
    change (if h : p.val.2∈A then Fₐ (p.val.1,⟨p.val.2,h⟩) else F₀ p.val.2) = _
    by_cases h : p.val.2∈A
    · rw [dif_pos h,show p.val.1=0 from hp,agrees]
      rfl
    · rw [dif_neg h]
      rfl
  have cover : side ∪ bottom = Set.univ := by
    ext p
    exact iff_true_intro p.property.symm
  have h := hS.union_of_isClosed hB cs cb
  rw [cover,continuousOn_univ] at h
  exact ⟨G,h⟩

private theorem sideBottomMap_bottom (F₀ : C(T,Y)) (Fₐ : C(unitInterval × A,Y))
    (agrees : ∀ a : A, Fₐ (0,a)=F₀ a.val) (x : T) :
    B.sideBottomMap F₀ Fₐ agrees ⟨(0,x),Or.inl rfl⟩=F₀ x := by
  classical
  change (if h : x∈A then Fₐ (0,⟨x,h⟩) else F₀ x) = _
  split
  · exact agrees _
  · rfl

private theorem sideBottomMap_side (F₀ : C(T,Y)) (Fₐ : C(unitInterval × A,Y))
    (agrees : ∀ a : A, Fₐ (0,a)=F₀ a.val) (t : unitInterval) (x : A) :
    B.sideBottomMap F₀ Fₐ agrees ⟨(t,x.val),Or.inr x.property⟩=Fₐ (t,x) := by
  classical
  change (if h : x.val∈A then Fₐ (t,⟨x.val,h⟩) else F₀ x.val) = _
  rw [dif_pos x.property]

/-- Extend a genuinely continuous boundary homotopy and an initial
whole-cell map using exact agreed corners. -/
noncomputable def extendHomotopy
    (F₀ : C(T,Y)) (Fₐ : C(unitInterval × A,Y))
    (agrees : ∀ a : A, Fₐ (0,a)=F₀ a.val) :
    C(unitInterval × T,Y) :=
  B.extendToCylinder (B.sideBottomMap F₀ Fₐ agrees)

theorem extendHomotopy_bottom (F₀ : C(T,Y)) (Fₐ : C(unitInterval × A,Y))
    (agrees : ∀ a : A, Fₐ (0,a)=F₀ a.val) (x : T) :
    B.extendHomotopy F₀ Fₐ agrees (0,x)=F₀ x := by
  exact (B.extendToCylinder_agrees _ ⟨(0,x),Or.inl rfl⟩).trans
    (B.sideBottomMap_bottom F₀ Fₐ agrees x)

theorem extendHomotopy_side (F₀ : C(T,Y)) (Fₐ : C(unitInterval × A,Y))
    (agrees : ∀ a : A, Fₐ (0,a)=F₀ a.val) (t : unitInterval) (x : A) :
    B.extendHomotopy F₀ Fₐ agrees (t,x.val)=Fₐ (t,x) := by
  exact (B.extendToCylinder_agrees _ ⟨(t,x.val),Or.inr x.property⟩).trans
    (B.sideBottomMap_side F₀ Fₐ agrees t x)

end BoundaryNDR
end SSet
