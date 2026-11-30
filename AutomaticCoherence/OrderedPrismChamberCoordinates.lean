module

public import Mathlib
public import AutomaticCoherence.OrderedPrismChamberCover
public import AutomaticCoherence.NativePrismChainSupport

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory unitInterval NativeOrdinaryPrism
universe u

noncomputable def mass {n : ℕ} (z : I × (mk n).toTopObj) (p : Fin (n+1) × Fin 2) : NNReal :=
  if p.2=0 then ⟨lower z.1 z.2 p.1,lower_nonneg _ _ _⟩
  else ⟨upper z.1 z.2 p.1,upper_nonneg _ _ _⟩

theorem continuous_mass {n : ℕ} (p : Fin (n+1) × Fin 2) :
    Continuous (fun z : I × (mk n).toTopObj => mass z p) := by
  unfold mass
  by_cases h : p.2 = 0
  · simp only [h, ↓reduceIte]
    exact (continuous_lower p.1).subtype_mk _
  · simp only [h, ↓reduceIte]
    exact (continuous_upper p.1).subtype_mk _

theorem mass_slot_sum {n : ℕ} (z : I × (mk n).toTopObj) (i : Fin (n+1)) :
    (∑ j : Fin 2, mass z (i,j))=z.2.val i := by
  rw [Fin.sum_univ_two]
  apply NNReal.eq
  rw [NNReal.coe_add]
  exact split_coord z.1 z.2 i

theorem mass_sum {n : ℕ} (z : I × (mk n).toTopObj) :
    (∑ p : Fin (n+1) × Fin 2, mass z p)=1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [mass_slot_sum]
  exact z.2.property

def positions {n : ℕ} (j : Fin (n+1)) : Finset (Fin (n+1) × Fin 2) :=
  Finset.univ.filter fun p => (p.2=0 ∧ p.1 ≤ j) ∨ (p.2=1 ∧ j ≤ p.1)

theorem mem_positions {n : ℕ} {j : Fin (n+1)} {p : Fin (n+1) × Fin 2} :
    p∈positions j ↔ (p.2=0 ∧ p.1 ≤ j) ∨ (p.2=1 ∧ j ≤ p.1) := by simp [positions]

theorem positions_chain {n : ℕ} (j : Fin (n+1)) : IsChain (positions j) := by
  intro a ha b hb
  rcases mem_positions.mp ha with a0|a1 <;> rcases mem_positions.mp hb with b0|b1
  · exact (le_total a.1 b.1).imp (fun h => ⟨h,by rw [a0.1,b0.1]⟩) (fun h => ⟨h,by rw [a0.1,b0.1]⟩)
  · exact Or.inl ⟨a0.2.trans b1.2,by rw [a0.1,b1.1]; decide⟩
  · exact Or.inr ⟨b0.2.trans a1.2,by rw [a1.1,b0.1]; decide⟩
  · exact (le_total a.1 b.1).imp (fun h => ⟨h,by rw [a1.1,b1.1]⟩) (fun h => ⟨h,by rw [a1.1,b1.1]⟩)

theorem mass_supported {n : ℕ} {j : Fin (n+1)} (z : chamber j)
    (p : Fin (n+1) × Fin 2) (hp : p∉positions j) : mass z.val p=0 := by
  rw [mem_positions] at hp
  have cases₂ : p.2=0 ∨ p.2=1 := by
    have h := p.2.isLt
    rcases (show p.2.val=0 ∨ p.2.val=1 by omega) with a|b
    · exact Or.inl (Fin.ext a)
    · exact Or.inr (Fin.ext b)
  rcases cases₂ with p0|p1
  · have hh : j < p.1 := lt_of_not_ge (fun h => hp (Or.inl ⟨p0,h⟩))
    unfold mass
    erw [if_pos p0]
    exact NNReal.eq (lower_supported z.property hh)
  · have hh : p.1 < j := lt_of_not_ge (fun h => hp (Or.inr ⟨p1,h⟩))
    unfold mass
    erw [if_neg (by rw [p1]; decide)]
    exact NNReal.eq (upper_supported z.property hh)

theorem positions_nonempty {n : ℕ} (j : Fin (n+1)) : (positions j).Nonempty :=
  ⟨(j,0),mem_positions.mpr (Or.inl ⟨rfl,le_rfl⟩)⟩
noncomputable def chartDim {n : ℕ} (j : Fin (n+1)) := (positions j).card-1
theorem chartCard {n : ℕ} (j : Fin (n+1)) : chartDim j + 1 = (positions j).card := by
  have h := Finset.card_pos.mpr (positions_nonempty j)
  unfold chartDim
  omega

noncomputable def chamberIso {n : ℕ} (j : Fin (n+1)) : Fin (chartDim j+1) ≃o ↥(positions j) :=
  (chartCard j).symm ▸ chainIso (positions j) (positions_chain j)

noncomputable def chartPoint {n : ℕ} (j : Fin (n+1)) :
    C(chamber j,(mk (chartDim j)).toTopObj) := by
  let e := chamberIso j
  let g (z : chamber j) (i : Fin (chartDim j+1)) := mass z.val (e i).val
  have sum (z : chamber j) : (∑ i, g z i)=1 := by
    have equ := Equiv.sum_comp e.toEquiv (fun p : ↥(positions j) => mass z.val p.val)
    rw [show (∑ i, g z i)=∑ p : ↥(positions j), mass z.val p.val from equ]
    rw [Finset.sum_coe_sort]
    rw [← mass_sum z.val]
    exact Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => mass_supported z p hp)
  exact ⟨fun z => ⟨g z,sum z⟩,
    (continuous_pi fun i => (continuous_mass (e i).val).comp continuous_subtype_val).subtype_mk _⟩

noncomputable def chamberLabel {n : ℕ} (j : Fin (n+1)) :
    (orderedNerve.{u} (Fin (n+1) × Fin 2)).obj (op (mk (chartDim j))) :=
  ULift.up ⟨fun i => (chamberIso j i).val,fun _ _ h => (chamberIso j).monotone h⟩

noncomputable def chamberRealization {n : ℕ} (j : Fin (n+1)) :
    C(chamber j,SSet.nnToTop.obj (orderedNerve.{u} (Fin (n+1) × Fin 2))) :=
  ((orderedNerve.{u} (Fin (n+1) × Fin 2)).characteristicMapAt _ (chamberLabel j)).comp (chartPoint j)

end SSet.OrderedPrismMass
