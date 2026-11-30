module

public import Mathlib
public import AutomaticCoherence.RegularFlagOrderComplex

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

abbrev FirstFlagNerve (X : SSet.{u}) := CategoryTheory.nerve (MonicCarrier X)

def hasRegularFatLabel (X : SSet.{u}) (z : (FirstFlagNerve X).fatRealization) : Prop :=
  let r := (FirstFlagNerve X).fatInteriorEquiv.symm z
  r.1.2 ∈ (FirstFlagNerve X).nonDegenerate r.1.1

def regularFlagFatSubspace (X : SSet.{u}) : Set (FirstFlagNerve X).fatRealization :=
  {z | hasRegularFatLabel X z}

theorem regularFlagFatSubspace_positiveChart_iff (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) (t : (mk n).toTopObj)
    (pos : ∀ i, 0 < t.val i) :
    (FirstFlagNerve X).fatCharacteristic F t ∈ X.regularFlagFatSubspace ↔
      F ∈ (FirstFlagNerve X).nonDegenerate n := by
  let N := FirstFlagNerve X
  let p : N.FatInterior := ⟨⟨n,F⟩,⟨t,pos⟩⟩
  change hasRegularFatLabel X (N.fatInteriorEquiv p) ↔ _
  unfold hasRegularFatLabel
  rw [Equiv.symm_apply_apply]
  exact Iff.rfl

/-- Select the full-coordinate regular cell of a true first-nerve
point. Its continuity is proved by nondegenerate face closure, not
by treating its sharp canonical label as continuous. -/
noncomputable def regularFlagFatSection (X : SSet.{u})
    (z : SSet.nnToTop.obj (FirstFlagNerve X)) : X.regularFlagFatSubspace := by
  let N := FirstFlagNerve X
  let r := N.interiorCellEquiv.symm z
  let p : N.FatInterior := ⟨⟨r.1,r.2.1.val⟩,r.2.2⟩
  refine ⟨N.fatInteriorEquiv p,?_⟩
  change (N.fatInteriorEquiv.symm (N.fatInteriorEquiv p)).1.2 ∈
    N.nonDegenerate (N.fatInteriorEquiv.symm (N.fatInteriorEquiv p)).1.1
  rw [Equiv.symm_apply_apply]
  exact r.2.1.property

theorem regularFlagFatSection_projection (X : SSet.{u})
    (z : SSet.nnToTop.obj (FirstFlagNerve X)) :
    (FirstFlagNerve X).fatToOrdinary (X.regularFlagFatSection z).val=z := by
  exact (FirstFlagNerve X).interiorCellEquiv.apply_symm_apply z

theorem regularFlagFatSection_inverse (X : SSet.{u}) (p : X.regularFlagFatSubspace) :
    X.regularFlagFatSection ((FirstFlagNerve X).fatToOrdinary p.val)=p := by
  apply Subtype.ext
  let N := FirstFlagNerve X
  rcases N.fatInteriorEquiv.surjective p.val with ⟨r,eq⟩
  rcases r with ⟨⟨n,x⟩,t⟩
  have reg : x∈N.nonDegenerate n :=
    (X.regularFlagFatSubspace_positiveChart_iff x t.val t.property).mp (eq.symm ▸ p.property)
  let s : N.InteriorCellPoint := ⟨n,⟨x,reg⟩,t⟩
  have H : N.fatToOrdinary p.val=N.interiorCellEquiv s := by
    rw [←eq]
    rfl
  change (X.regularFlagFatSection (N.fatToOrdinary p.val)).val=p.val
  rw [H]
  change N.fatInteriorEquiv _ = p.val
  have h : N.interiorCellEquiv.symm (N.interiorCellEquiv s)=s := N.interiorCellEquiv.symm_apply_apply s
  rw [h]
  exact eq

private theorem regularFlagFatSection_chart_nonDegenerate (X : SSet.{u}) {n : Nat}
    (F : (FirstFlagNerve X).nonDegenerate n) (t : (mk n).toTopObj) :
    (X.regularFlagFatSection ((FirstFlagNerve X).characteristicMapAt (mk n) F.val t)).val =
      (FirstFlagNerve X).fatCharacteristic F.val t := by
  let N := FirstFlagNerve X
  obtain ⟨m,f,mono,q,hq,pos,_⟩ := barycentricPositiveFace t
  letI : Mono f := mono
  let x := N.map f.op F.val
  have hX : x∈N.nonDegenerate m := monicFlag_face_nonDegenerate X f F
  have H : N.fatCharacteristic F.val t ∈ X.regularFlagFatSubspace := by
    rw [←hq,←N.fatCharacteristic_mono_naturality f]
    exact (X.regularFlagFatSubspace_positiveChart_iff x q pos).mpr hX
  exact congrArg Subtype.val (X.regularFlagFatSection_inverse ⟨N.fatCharacteristic F.val t,H⟩)

theorem continuous_regularFlagFatSection (X : SSet.{u}) : Continuous X.regularFlagFatSection := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_iff_isClosed.mpr
  intro S Sc
  apply ((FirstFlagNerve X).realization_isClosed_iff _).mpr
  intro a x
  let N := FirstFlagNerve X
  obtain ⟨m,f,_,F,hF⟩ := N.exists_nonDegenerate (n := a.len) x
  have h : N.characteristicMapAt a x ⁻¹' ((fun z => (X.regularFlagFatSection z).val) ⁻¹' S) =
      (fun t => N.fatCharacteristic F.val (toTopMap f t)) ⁻¹' S := by
    ext p
    change ((X.regularFlagFatSection (N.characteristicMapAt a x p)).val ∈ S) ↔ _
    rw [hF,N.characteristicMapAt_naturality,X.regularFlagFatSection_chart_nonDegenerate]
    rfl
  change IsClosed (N.characteristicMapAt a x ⁻¹' ((fun z => (X.regularFlagFatSection z).val) ⁻¹' S))
  rw [h]
  exact Sc.preimage ((N.fatCharacteristic F.val).continuous.comp (continuous_toTopMap f))

/-- Over the regular first flag complex, the fat quotient restricted
to those same nondegenerate labels is *homeomorphic* to the ordinary
realization. This restriction is essential. -/
noncomputable def regularFlagFatOrdinaryHomeomorph (X : SSet.{u}) :
    X.regularFlagFatSubspace ≃ₜ SSet.nnToTop.obj (FirstFlagNerve X) where
  toFun p := (FirstFlagNerve X).fatToOrdinary p.val
  invFun := X.regularFlagFatSection
  left_inv := X.regularFlagFatSection_inverse
  right_inv := X.regularFlagFatSection_projection
  continuous_toFun := (FirstFlagNerve X).fatToOrdinary.continuous.comp continuous_subtype_val
  continuous_invFun := X.continuous_regularFlagFatSection

end SSet
