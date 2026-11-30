module

public import Mathlib
public import AutomaticCoherence.OrderedPrismMassPush

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory NativeOrdinaryPrism unitInterval
universe u

def ordinalProduct {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) :
    (Fin (n+1) × Fin 2) →o (Fin (m+1) × Fin 2) :=
  ⟨fun p => (f p.1,p.2),fun _ _ h => ⟨f.monotone h.1,h.2⟩⟩

theorem ordinalProduct_fullMass {n m : ℕ} (f : Fin (n+1) →o Fin (m+1))
    (z : I × (mk n).toTopObj) (p : Fin (m+1) × Fin 2) :
    push (ordinalProduct f) Finset.univ (mass z) p =
      mass (z.1,toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) p := by
  classical
  unfold push
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have E (i : Fin (n+1)) : (∑ j : Fin 2, if ordinalProduct f (i,j)=p then mass z (i,j) else 0) =
      if f i=p.1 then mass z (i,p.2) else 0 := by
    change (∑ j : Fin 2, if (f i,j)=p then mass z (i,j) else 0)=_
    by_cases h : f i=p.1
    · rw [if_pos h]
      rw [Finset.sum_eq_single_of_mem p.2 (Finset.mem_univ _)]
      · simp [h]
      · intro j _ ne
        simp [Prod.ext_iff,ne]
    · simp [Prod.ext_iff,h]
  simp_rw [E]
  rw [←Finset.sum_filter]
  exact ordinalMass_fibrewise f z p.1 p.2

private theorem imageMass_eq {n m : ℕ} (f : Fin (n+1) →o Fin (m+1))
    {j : Fin (n+1)} (z : chamber j) (p : Fin (m+1) × Fin 2) :
    push (ordinalProduct f) (positions j) (mass z.val) p =
      mass (z.val.1,toTopMap (Hom.mk f : mk n ⟶ mk m) z.val.2) p := by
  rw [←ordinalProduct_fullMass f z.val p]
  unfold push
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
  intro a ha hnot
  apply mass_supported z
  intro e
  exact hnot (Finset.mem_filter.mpr ⟨e,(Finset.mem_filter.mp ha).2⟩)

private theorem zero_off_image {P Q : Type} [DecidableEq Q] (F : P → Q) (T : Finset P)
    (w : P→NNReal) (p : Q) (h : p∉T.image F) : push F T w p=0 := by
  classical
  unfold push
  apply Finset.sum_eq_zero
  intro a ha
  exact False.elim (h (Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩))

private theorem realizedFinMass_weight_eq {P : Type} [PartialOrder P]
    {T : Finset P} (ch : IsChain T) (h : T.Nonempty) {w w' : P→NNReal}
    (s : (∑ x∈T,w x)=1) (s' : (∑ x∈T,w' x)=1) (same : w=w') :
    realizedFinMass.{u} ch h w s=realizedFinMass.{u} ch h w' s' := by subst w'; rfl

/-- Natural for every monotone ordinal map, including collapse of a
whole positive block and all changes that insert zero coordinates. -/
theorem standardPrism_natural {n m : ℕ} (f : Fin (n+1) →o Fin (m+1))
    (z : I × (mk n).toTopObj) :
    SSet.nnToTop.map (orderedNerveMap.{u} (ordinalProduct f)) (standardPrism.{u} n z) =
      standardPrism.{u} m (z.1,toTopMap (Hom.mk f : mk n ⟶ mk m) z.2) := by
  classical
  let z' := (z.1,toTopMap (Hom.mk f : mk n ⟶ mk m) z.2)
  obtain ⟨j,hj⟩ := chamber_cover z
  obtain ⟨k,hk⟩ := chamber_cover z'
  erw [standardPrism_chart j ⟨z,hj⟩,standardPrism_chart k ⟨z',hk⟩,
    chamber_realizes_mass,chamber_realizes_mass,realizedFinMass_push]
  let F := ordinalProduct f
  let A := (positions j).image F
  let T := A ∩ positions k
  have w : ∀ p, push F (positions j) (mass z) p=mass z' p := imageMass_eq f ⟨z,hj⟩
  have sumA : (∑ p∈A, mass z' p)=1 := by
    simp_rw [←w]
    exact (push_sum F (positions j) (mass z)).trans (full_sum_of_support z (mass_supported ⟨z,hj⟩))
  have zero (p : Fin (m+1) × Fin 2) (h : p∉T) : mass z' p=0 := by
    by_cases pA : p∈A
    · exact mass_supported ⟨z',hk⟩ p (fun pK => h (Finset.mem_inter.mpr ⟨pA,pK⟩))
    · rw [←w]; exact zero_off_image F (positions j) (mass z) p pA
  let sum := full_sum_of_support z' zero
  let chA : IsChain A := image_chain (F:=F) (positions_chain j)
  let ch : IsChain T := fun p hp q hq => chA p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1
  let ne := nonempty_of_supported_sum sum
  have left := realizedFinMass_subset.{u} ch ne chA ((positions_nonempty j).image F)
    Finset.inter_subset_left (mass z') sum sumA (fun p _ => zero p)
  have right := realizedFinMass_subset.{u} ch ne (positions_chain k) (positions_nonempty k)
    Finset.inter_subset_right (mass z') sum (full_sum_of_support z' (mass_supported ⟨z',hk⟩))
    (fun p _ => zero p)
  have replace : push F (positions j) (mass z)=mass z' := funext w
  exact (realizedFinMass_weight_eq chA ((positions_nonempty j).image F)
    ((push_sum F (positions j) (mass z)).trans (full_sum_of_support z (mass_supported ⟨z,hj⟩)))
    sumA replace).trans (left.symm.trans right)

end SSet.OrderedPrismMass
