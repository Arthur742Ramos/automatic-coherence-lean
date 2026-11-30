module

public import Mathlib
public import AutomaticCoherence.OrderedPrismMassCharts

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory NativeOrdinaryPrism unitInterval
universe u

theorem full_sum_of_support {n : ℕ} {T : Finset (Fin (n+1) × Fin 2)}
    (z : I × (mk n).toTopObj) (zero : ∀ p∉T, mass z p=0) :
    (∑ p∈T, mass z p)=1 :=
  (Finset.sum_subset (Finset.subset_univ T) (fun p _ h => zero p h)).trans (mass_sum z)

theorem nonempty_of_supported_sum {P : Type} {T : Finset P}
    {w : P→NNReal} (h : (∑ x∈T, w x)=1) : T.Nonempty := by
  contrapose! h
  have e : T = ∅ := by first | exact h | exact Finset.not_nonempty_iff_eq_empty.mp h
  simp [e]

theorem chamber_realizes_mass {n : ℕ} {j : Fin (n+1)} (z : chamber j) :
    chamberRealization.{u} j z=
      realizedFinMass.{u} (positions_chain j) (positions_nonempty j) (mass z.val)
        (full_sum_of_support z.val (mass_supported z)) := rfl

theorem chamber_overlap {n : ℕ} {j k : Fin (n+1)} (z : I × (mk n).toTopObj)
    (hj : z∈chamber j) (hk : z∈chamber k) :
    chamberRealization.{u} j ⟨z,hj⟩=chamberRealization.{u} k ⟨z,hk⟩ := by
  let T := positions j ∩ positions k
  have ch : IsChain T := fun x hx y hy => positions_chain j x (Finset.mem_inter.mp hx).1
    y (Finset.mem_inter.mp hy).1
  have zero (p : Fin (n+1) × Fin 2) (hp : p∉T) : mass z p=0 := by
    by_cases pJ : p∈positions j
    · exact mass_supported ⟨z,hk⟩ p (fun pK => hp (Finset.mem_inter.mpr ⟨pJ,pK⟩))
    · exact mass_supported ⟨z,hj⟩ p pJ
  let sum := full_sum_of_support z zero
  let ne := nonempty_of_supported_sum sum
  rw [chamber_realizes_mass, chamber_realizes_mass]
  have left := realizedFinMass_subset.{u} ch ne (positions_chain j) (positions_nonempty j)
    (Finset.inter_subset_left) (mass z) sum (full_sum_of_support z (mass_supported ⟨z,hj⟩))
    (fun p _ => zero p)
  have right := realizedFinMass_subset.{u} ch ne (positions_chain k) (positions_nonempty k)
    (Finset.inter_subset_right) (mass z) sum (full_sum_of_support z (mass_supported ⟨z,hk⟩))
    (fun p _ => zero p)
  exact left.symm.trans right

noncomputable def prismCandidate {n : ℕ} (z : I × (mk n).toTopObj) :
    SSet.nnToTop.obj (orderedNerve.{u} (Fin (n+1) × Fin 2)) :=
  chamberRealization.{u} (chamber_cover z).choose ⟨z,(chamber_cover z).choose_spec⟩

theorem prismCandidate_chart {n : ℕ} (j : Fin (n+1)) (z : chamber j) :
    prismCandidate.{u} z.val=chamberRealization.{u} j z :=
  chamber_overlap z.val (chamber_cover z.val).choose_spec z.property

/-- Actual continuous geometric realization of the ordered ordinal prism.
The local maps agree on actual closed chamber overlaps, including zero
weights and coincident cutting levels. -/
noncomputable def standardPrism (n : ℕ) :
    C(I × (mk n).toTopObj,SSet.nnToTop.obj (orderedNerve.{u} (Fin (n+1) × Fin 2))) := by
  have localChart (j : Fin (n+1)) : ContinuousOn (prismCandidate.{u} (n:=n)) (chamber j) := by
    rw [continuousOn_iff_continuous_restrict]
    convert (chamberRealization.{u} j).continuous using 1
    exact funext (prismCandidate_chart j)
  have cover : (⋃ j ∈ (Finset.univ : Finset (Fin (n+1))), chamber j)=Set.univ := by
    ext z
    simp only [Set.mem_iUnion,Finset.mem_univ,Set.mem_univ,iff_true]
    obtain ⟨j,hj⟩ := chamber_cover z
    exact ⟨j,⟨trivial,hj⟩⟩
  have finiteCharts (V : Finset (Fin (n+1))) :
      IsClosed (⋃ j∈V, chamber j) ∧ ContinuousOn (prismCandidate.{u} (n:=n)) (⋃ j∈V, chamber j) := by
    induction V using Finset.induction_on with
    | empty => simp
    | insert j V _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(chamber_closed j).union ih.1,(localChart j).union_of_isClosed ih.2 (chamber_closed j) ih.1⟩
  have h := (finiteCharts Finset.univ).2
  rw [cover,continuousOn_univ] at h
  exact ⟨prismCandidate.{u},h⟩

theorem standardPrism_chart {n : ℕ} (j : Fin (n+1)) (z : chamber j) :
    standardPrism.{u} n z.val=chamberRealization.{u} j z :=
  prismCandidate_chart j z

end SSet.OrderedPrismMass
