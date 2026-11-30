module

public import Mathlib
public import AutomaticCoherence.MixedPrismTerminal

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

def skip {d : Nat} (i : Fin (d+2)) (p : P d) : P (d+1) := (i.succAbove p.1,p.2)

theorem skip_mono {d : Nat} (i : Fin (d+2)) : Monotone (skip i) :=
  fun _ _ h => ⟨Fin.succAboveOrderEmb i |>.monotone h.1,h.2⟩

theorem skip_inj {d : Nat} (i : Fin (d+2)) : Function.Injective (skip i) := by
  intro p q e
  exact Prod.ext ((Fin.succAboveOrderEmb i).injective (congrArg Prod.fst e)) (congrArg (fun x : P (d+1) => x.2) e)

theorem fits_skip_iff {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (p : P d) :
    fits (i.succAbove k) (skip i p) ↔ fits k p := by
  have a : i.succAbove p.1 ≤ i.succAbove k ↔ p.1 ≤ k := (Fin.succAboveOrderEmb i).le_iff_le
  have b : i.succAbove k ≤ i.succAbove p.1 ↔ k ≤ p.1 := (Fin.succAboveOrderEmb i).le_iff_le
  change (p.2 = 0 ∧ i.succAbove p.1 ≤ i.succAbove k ∨ p.2 = 1 ∧ i.succAbove k ≤ i.succAbove p.1) ↔ _
  rw [a,b]
  rfl

def sideLabels {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) : Fin (d+2) → P (d+1) :=
    skip i ∘ pivotSlot k

def sideChart {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) :
    Δ[d+1] ⟶ orderedNerve.{u} (P (d+1)) :=
  ordinalChart (sideLabels i k) ((skip_mono i).comp (pivotSlot_mono k))

theorem sideChart_inj {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) :
    ∀ a, Function.Injective ((sideChart.{u} i k).app a) :=
  ordinalChart_inj ((skip_inj i).comp (pivotSlot_inj k))

private theorem side_facet {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (z : Fin (d+2)) :
    (Finset.univ.erase z).image (sideLabels i k) = (fullFacet k z).image (skip i) := by
  rw [fullFacet,Finset.image_image]
  rfl

def sidePrior {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (l : Fin (d+2)) : Prop :=
  i≠l ∧ i.succAbove k < l

theorem side_facets_present {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (z : Fin (d+2))
    (hl : z≠lowerPivot k) :
    old i (sidePrior i k) (fun _ => False) ((fullFacet k z).image (skip i)) := by
  by_cases hu : z=upperPivot k
  · subst z
    by_cases top : k.val=d
    · apply Or.inl; right
      refine ⟨0,fun p hp => ?_⟩
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨fit,ne⟩ := (fullFacet_mem k (upperPivot k) q).mp hq
      rw [pivotSlot_upper] at ne
      rcases fit with ⟨zero,_⟩|⟨one,le⟩
      · exact zero
      · have eq : q.1=k := by
          apply Fin.ext
          have h : k.val ≤ q.1.val := le
          have := q.1.isLt
          omega
        exact False.elim (ne (Prod.ext eq one))
    · have kn : k.val < d := by have := k.isLt; omega
      let l : Fin (d+1) := ⟨k.val+1,by omega⟩
      refine Or.inr (Or.inl ⟨i.succAbove l,⟨Fin.ne_succAbove _ _,?_⟩,fun p hp => ?_⟩)
      · exact (Fin.succAboveOrderEmb i).strictMono (show k < l from Nat.lt_succ_self _)
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        exact ⟨Fin.succAbove_ne _ _,(fits_skip_iff i l q).mpr (upper_facet_next k kn hq)⟩
  · refine Or.inl (Or.inl ⟨i.succAbove (pivotSlot k z).1,Fin.succAbove_ne _ _,fun p hp e => ?_⟩)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
    have qeq : (pivotSlot k l).1=(pivotSlot k z).1 :=
      (Fin.succAboveOrderEmb i).injective e
    exact ((fullFacet_mem k z _).mp hq).2
      (congrArg (pivotSlot k) (pivotProjUnique k hl hu qeq))

theorem side_facet_absent {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (hk : 0 < k.val) :
    ¬old i (sidePrior i k) (fun _ => False) ((fullFacet k (lowerPivot k)).image (skip i)) := by
  have low : ((0 : Fin (d+1)),0) ∈ fullFacet k (lowerPivot k) := by
    apply (fullFacet_mem _ _ _).mpr
    rw [pivotSlot_lower]
    exact ⟨Or.inl ⟨rfl,Nat.zero_le _⟩,fun e => (Nat.ne_of_lt hk) (congrArg (fun p : P d => p.1.val) e)⟩
  have up : (k,1) ∈ fullFacet k (lowerPivot k) := by
    apply upper_mem
    intro e
    have ee : k.val=k.val+1 := congrArg Fin.val e
    omega
  rintro ((⟨x,ne,omits⟩|⟨t,const⟩)|⟨l,⟨_,kl⟩,fit⟩|⟨_,h,_⟩)
  · obtain ⟨x',rfl⟩ := Fin.exists_succAbove_eq ne
    obtain ⟨p,pm,eq⟩ := coordinate_lower_facet k x'
    exact omits (skip i p) (Finset.mem_image_of_mem _ pm) (congrArg (i.succAbove) eq)
  · exact (show (0:Fin 2)≠1 by decide)
      ((const _ (Finset.mem_image_of_mem _ low)).trans (const _ (Finset.mem_image_of_mem _ up)).symm)
  · rcases (fit _ (Finset.mem_image_of_mem _ up)).2 with ⟨e,_⟩|⟨_,le⟩
    · exact (show (1 : Fin 2) ≠ 0 by decide) e
    · exact (not_le_of_gt kl) le
  · exact h

theorem side_exact_horn {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (hk : 0 < k.val)
    (a : SimplexCategoryᵒᵖ) (q : (Δ[d+1] : SSet.{u}).obj a) :
    (sideChart i k).app a q ∈
      (supportComplex (old i (sidePrior i k) (fun _ => False)) (old_down ..)).obj a ↔
    q ∈ (SSet.horn (d+1) (lowerPivot k)).obj a := by
  apply support_horn (old_down ..)
  · intro z h; rw [side_facet]; exact side_facets_present i k z h
  · rw [side_facet]; exact side_facet_absent i k hk

end SSet.MixedPrism
