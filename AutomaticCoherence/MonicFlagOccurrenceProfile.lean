module

public import Mathlib
public import AutomaticCoherence.MonicCarrierNerveNondegeneracy
public import AutomaticCoherence.FiniteNestedFaceRank

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal
namespace SSet
open SimplexCategory

def flagTerminal {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n) : SimplexCategory :=
  (F.obj (Fin.last n)).occurrence.unop.1.unop

def flagTerminalArrow {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n)
    (i : Fin (n+1)) : (F.obj i).occurrence.unop.1.unop ⟶ flagTerminal F :=
  carrierOrdinalMap (F.map (homOfLE (Fin.le_last i))).val

instance flagTerminalArrow_mono {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n)
    (i : Fin (n+1)) : Mono (flagTerminalArrow F i) :=
  (F.map (homOfLE (Fin.le_last i))).property

def flagOccurrences {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n)
    (i : Fin (n+1)) : Finset (Fin ((flagTerminal F).len+1)) :=
  Finset.univ.image (flagTerminalArrow F i).toOrderHom

theorem flagOccurrences_card {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n)
    (i : Fin (n+1)) : (flagOccurrences F i).card = (F.obj i).dimension+1 := by
  rw [flagOccurrences,Finset.card_image_of_injective _ (mono_iff_injective.mp inferInstance),
    Finset.card_univ,Fintype.card_fin]
  rfl

theorem flagOccurrences_last {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n) :
    flagOccurrences F (Fin.last n) = Finset.univ := by
  have e : flagTerminalArrow F (Fin.last n) = 𝟙 (flagTerminal F) := by
    change carrierOrdinalMap (F.map (homOfLE _)).val = _
    rw [show homOfLE (Fin.le_last (Fin.last n))=𝟙 (Fin.last n) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]
    rfl
  rw [flagOccurrences,e]
  ext j
  exact ⟨fun _ => Finset.mem_univ _,fun _ => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

theorem flagOccurrences_monotone {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n) :
    Monotone (flagOccurrences F) := by
  intro i j ij z hz
  have e : flagTerminalArrow F i =
      carrierOrdinalMap (F.map (homOfLE ij)).val ≫ flagTerminalArrow F j := by
    unfold flagTerminalArrow
    erw [←carrierOrdinalMap_comp]
    have e : homOfLE (Fin.le_last i) = homOfLE ij ≫ homOfLE (Fin.le_last j) := Subsingleton.elim _ _
    rw [e,CategoryTheory.Functor.map_comp]
    rfl
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hz
  refine Finset.mem_image.mpr ⟨(carrierOrdinalMap (F.map (homOfLE ij)).val).toOrderHom k,
    Finset.mem_univ _,?_⟩
  rw [e] at hk
  exact hk

theorem flagOccurrences_strict {X : SSet.{u}} {n : Nat}
    (F : (CategoryTheory.nerve (MonicCarrier X)).nonDegenerate n) :
    StrictMono (flagOccurrences F.val) := by
  intro i j ij
  apply lt_of_le_of_ne (flagOccurrences_monotone F.val ij.le)
  intro e
  have dim := nondegenerate_monicFlag_dimensions_strict X F ij
  change (F.val.obj i).dimension < (F.val.obj j).dimension at dim
  have c := congrArg Finset.card e
  erw [flagOccurrences_card,flagOccurrences_card] at c
  omega

private theorem barycenter_pushFormula {a b : SimplexCategory} (f : a ⟶ b) [Mono f]
    (z : Fin (b.len+1)) :
    (toTopMap f (standardBarycenter a)).val z =
      if z ∈ Finset.univ.image f.toOrderHom then (a.len+1 : NNReal)⁻¹ else 0 := by
  classical
  change (∑ k ∈ Finset.univ.filter (fun k => f.toOrderHom k=z), (a.len+1 : NNReal)⁻¹) = _
  by_cases h : z ∈ Finset.univ.image f.toOrderHom
  · rw [if_pos h]
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have inj : Function.Injective f.toOrderHom := mono_iff_injective.mp inferInstance
    have single : Finset.univ.filter (fun k => f.toOrderHom k=z) = {i} := by
      ext j
      simp [←hi,inj.eq_iff]
    rw [single,Finset.sum_singleton]
  · rw [if_neg h]
    have eq0 : Finset.univ.filter (fun k => f.toOrderHom k=z) = ∅ := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
      exact iff_false_intro (fun e => h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))
    simp [eq0]

theorem flagOccurrence_scaledProfile {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) (t : (mk n).toTopObj)
    (z : Fin ((flagTerminal F).len+1)) :
    (monicFlagNestedCoordinates F t).val z =
      ∑ i ∈ Finset.univ.filter (fun i => z ∈ flagOccurrences F i),
        t.val i * ((F.obj i).dimension+1 : NNReal)⁻¹ := by
  classical
  rw [Finset.sum_filter]
  change (∑ i : Fin (n+1), t.val i*
    (toTopMap (flagTerminalArrow F i) (standardBarycenter (F.obj i).occurrence.unop.1.unop)).val z)=_
  simp_rw [barycenter_pushFormula,mul_ite,mul_zero,flagOccurrences,MonicCarrier.dimension]
  rfl

theorem flagOccurrence_coordinate_positive {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) (t : (mk n).toTopObj)
    (pos : ∀ i, 0<t.val i) (z : Fin ((flagTerminal F).len+1)) :
    0 < (monicFlagNestedCoordinates F t).val z := by
  rw [flagOccurrence_scaledProfile]
  apply Finset.sum_pos'
  · intro i _
    positivity
  · exact ⟨Fin.last n,by simp [flagOccurrences_last],by exact mul_pos (pos _) (by positivity)⟩

end SSet
