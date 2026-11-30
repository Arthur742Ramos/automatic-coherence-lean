module

public import Mathlib
public import AutomaticCoherence.MonicCarrierFlagsOfFaces
public import AutomaticCoherence.FiniteFaceChainEnumeration
public import AutomaticCoherence.BarycentricSubdivisionStandard

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
namespace SSet
open SimplexCategory

/-- The standard affine chart determined by a literal nested monic
flag inside one chosen original labelled simplex. -/
noncomputable def monicFlagAffineChart {X : SSet.{u}} {k : Nat}
    (F : ComposableArrows (MonicCarrier X) k) {z : MonicCarrier X}
    (u : F.obj (Fin.last k) ⟶ z)
    (t : (mk k).toTopObj) : ((MonicCarrier.ordinalFunctor X).obj z).toTopObj :=
  toTopMap ((MonicCarrier.ordinalFunctor X).map u) (monicFlagNestedCoordinates F t)

theorem continuous_monicFlagAffineChart {X : SSet.{u}} {k : Nat}
    (F : ComposableArrows (MonicCarrier X) k) {z : MonicCarrier X}
    (u : F.obj (Fin.last k) ⟶ z) : Continuous (monicFlagAffineChart F u) := by
  unfold monicFlagAffineChart monicFlagNestedCoordinates
  exact (continuous_toTopMap _).comp (continuous_affineBlend _)

private theorem face_center_standard_coord {n : Nat} (A : Finset (Fin (n+1))) (j : Fin (n+1)) :
    center (e n) A j = if j ∈ A then (A.card : ℝ)⁻¹ else 0 := by
  classical
  change (A.card : ℝ)⁻¹ * ((∑ k ∈ A, e n k) j) = _
  rw [Finset.sum_apply]
  by_cases h : j∈A
  · rw [Finset.sum_eq_single_of_mem j h (fun i _ ine => by simp [e,ine])]
    simp [e,h]
  · have hz : (∑ k ∈ A, e n k j)=0 := Finset.sum_eq_zero (fun i hi => by
      have ne : i ≠ j := fun he => h (he ▸ hi)
      simp [e,ne])
    simp [h,hz]

private theorem push_barycenter_face_coord {a b : SimplexCategory} (f : a ⟶ b) [Mono f]
    (A : Finset (Fin (b.len+1))) (rg : Set.range f.toOrderHom = ↑A) (j : Fin (b.len+1)) :
    ((toTopMap f (standardBarycenter a)).val j : ℝ) = center (e b.len) A j := by
  classical
  have same : Finset.univ.image f.toOrderHom = A := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using rg
  have card : A.card=a.len+1 := by
    rw [←same,Finset.card_image_of_injective _ (mono_iff_injective.mp inferInstance),
      Finset.card_univ,Fintype.card_fin]
  rw [face_center_standard_coord,card]
  change ((∑ i ∈ Finset.univ.filter (fun i => f.toOrderHom i=j),
    (a.len+1 : NNReal)⁻¹ : NNReal) : ℝ) = _
  have I := mono_iff_injective.mp (inferInstance : Mono f)
  by_cases hj : j ∈ A
  · obtain ⟨i,_,ei⟩ := Finset.mem_image.mp (same.symm ▸ hj)
    have h : Finset.univ.filter (fun k => f.toOrderHom k=j) = {i} := by
      ext k
      simp [←ei,I.eq_iff]
    rw [h,Finset.sum_singleton,if_pos hj]
    norm_cast
  · have h : Finset.univ.filter (fun k => f.toOrderHom k=j) = ∅ := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
      exact iff_false_intro (fun he => hj (same ▸ Finset.mem_image.mpr ⟨k,Finset.mem_univ _,he⟩))
    simp [h,hj]

theorem monicFlagAffineChart_coord {X : SSet.{u}} {k : Nat}
    (F : ComposableArrows (MonicCarrier X) k) {z : MonicCarrier X}
    (u : F.obj (Fin.last k) ⟶ z)
    (C : Fin (k+1) → Finset (Fin (((MonicCarrier.ordinalFunctor X).obj z).len+1)))
    (rangeC : ∀ i, Set.range ((MonicCarrier.ordinalFunctor X).map
      (F.map (homOfLE (Fin.le_last i)) ≫ u)).toOrderHom = ↑(C i))
    (t : (mk k).toTopObj) (j : Fin (((MonicCarrier.ordinalFunctor X).obj z).len+1)) :
    ((monicFlagAffineChart F u t).val j : ℝ) = ∑ i, (t.val i : ℝ) *
      center (e ((MonicCarrier.ordinalFunctor X).obj z).len) (C i) j := by
  unfold monicFlagAffineChart monicFlagNestedCoordinates
  erw [toTopMap_affineBlend]
  change ((∑ i : Fin (k+1), t.val i * (toTopMap ((MonicCarrier.ordinalFunctor X).map u)
    (toTopMap (flagTerminalArrow F i) (standardBarycenter (F.obj i).occurrence.unop.1.unop))).val j : NNReal) :
      ℝ) = _
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [NNReal.coe_mul]
  erw [←toTopMap_comp_point]
  have re : flagTerminalArrow F i ≫ (MonicCarrier.ordinalFunctor X).map u =
    (MonicCarrier.ordinalFunctor X).map (F.map (homOfLE (Fin.le_last i)) ≫ u) := rfl
  erw [re]
  letI : Mono ((MonicCarrier.ordinalFunctor X).map (F.map (homOfLE (Fin.le_last i)) ≫ u)) :=
    (F.map (homOfLE (Fin.le_last i)) ≫ u).property
  exact congrArg (fun r : ℝ => (t.val i : ℝ)*r) (push_barycenter_face_coord _ _ (rangeC i) j)

/-- The flag chart affine image in the terminal cell and the realized
nerve chart have exactly the same image point in the fat realization. -/
theorem monicFlagToFat_chart_factor {X : SSet.{u}} {k : Nat}
    (F : ComposableArrows (MonicCarrier X) k) {z : MonicCarrier X}
    (u : F.obj (Fin.last k) ⟶ z) (t : (mk k).toTopObj) :
    X.monicFlagToFat ((CategoryTheory.nerve (MonicCarrier X)).characteristicMapAt (mk k) F t) =
      X.fatCharacteristicAt _ z.occurrence.unop.2 (monicFlagAffineChart F u t) := by
  rw [monicFlagToFat_characteristic]
  letI : Mono ((MonicCarrier.ordinalFunctor X).map u) := u.property
  have h : X.map ((MonicCarrier.ordinalFunctor X).map u).op z.occurrence.unop.2 =
    (F.obj (Fin.last k)).occurrence.unop.2 := carrierOrdinalMap_label u.val
  change X.fatCharacteristicAt _ (F.obj (Fin.last k)).occurrence.unop.2
      (monicFlagNestedCoordinates F t) =
    X.fatCharacteristicAt _ z.occurrence.unop.2
      (toTopMap ((MonicCarrier.ordinalFunctor X).map u) (monicFlagNestedCoordinates F t))
  erw [←h]
  exact @SSet.fatCharacteristicAt_mono_naturality X _ _ ((MonicCarrier.ordinalFunctor X).map u)
    u.property _ _

end SSet
