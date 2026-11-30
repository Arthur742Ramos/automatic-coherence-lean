module

public import Mathlib
public import AutomaticCoherence.MixedPrismFullPhases

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

theorem terminal_facets_present {n : Nat} (i j : Fin (n+1))
    (z : Fin (n+2)) (hz : (pivotSlot j z).1=i) (i_ne_j : i≠j) :
    ∀ x, x≠z → old i (allSides i j) (fun l => l≠j) (fullFacet j x) := by
  intro x hx
  by_cases lower : x=lowerPivot j
  · subst x
    by_cases bot : j.val=0
    · apply Or.inl; right
      refine ⟨1,fun p hp => ?_⟩
      obtain ⟨fit,ne⟩ := (fullFacet_mem j (lowerPivot j) p).mp hp
      rw [pivotSlot_lower] at ne
      rcases fit with ⟨zero,le⟩|⟨one,_⟩
      · exact False.elim (ne (Prod.ext (Fin.ext (by change p.1.val=j.val; have h : p.1.val ≤ j.val := le; omega)) zero))
      · exact one
    · have h : 0 < j.val := Nat.pos_of_ne_zero bot
      refine Or.inr (Or.inr ⟨⟨j.val-1,by omega⟩,?_,fun _ hp => lower_facet_previous j h hp⟩)
      intro eq
      have ee : j.val-1=j.val := congrArg Fin.val eq
      omega
  · by_cases upper : x=upperPivot j
    · subst x
      by_cases top : j.val=n
      · apply Or.inl; right
        refine ⟨0,fun p hp => ?_⟩
        obtain ⟨fit,ne⟩ := (fullFacet_mem j (upperPivot j) p).mp hp
        rw [pivotSlot_upper] at ne
        rcases fit with ⟨zero,_⟩|⟨one,le⟩
        · exact zero
        · exact False.elim (ne (Prod.ext (Fin.ext (by
            change p.1.val=j.val
            have h : j.val ≤ p.1.val := le
            have := p.1.isLt
            omega)) one))
      · have h : j.val < n := by have := j.isLt; omega
        refine Or.inr (Or.inr ⟨⟨j.val+1,by omega⟩,?_,fun _ hp => upper_facet_next j h hp⟩)
        intro eq
        have ee : j.val+1=j.val := congrArg Fin.val eq
        omega
    · refine Or.inl (fullFacet_other_initial lower upper ?_)
      intro e
      have zl : z≠lowerPivot j := by
        intro ze; rw [ze,pivotSlot_lower] at hz; exact i_ne_j hz.symm
      have zu : z≠upperPivot j := by
        intro ze; rw [ze,pivotSlot_upper] at hz; exact i_ne_j hz.symm
      exact hx (pivotProjUnique j zl zu (e.trans hz.symm))

theorem terminal_facet_absent {n : Nat} (i j : Fin (n+1))
    (z : Fin (n+2)) (hz : (pivotSlot j z).1=i) (i_ne_j : i≠j) :
    ¬ old i (allSides i j) (fun l => l≠j) (fullFacet j z) := by
  have zl : z≠lowerPivot j := by
    intro ze; rw [ze,pivotSlot_lower] at hz; exact i_ne_j hz.symm
  have zu : z≠upperPivot j := by
    intro ze; rw [ze,pivotSlot_upper] at hz; exact i_ne_j hz.symm
  have lo := lower_mem zl
  have up := upper_mem zu
  have force (l : Fin (n+1)) (ll : fits l (j,0)) (lu : fits l (j,1)) : l=j := by
    rcases ll with ⟨_,le⟩|⟨e,_⟩
    · rcases lu with ⟨e,_⟩|⟨_,ge⟩
      · exact False.elim ((show (1:Fin 2)≠0 by decide) e)
      · exact le_antisymm ge le
    · exact False.elim ((show (0:Fin 2)≠1 by decide) e)
  rintro ((⟨x,xi,omits⟩ | ⟨t,cons⟩) | ⟨l,⟨_,jl⟩,side⟩ | ⟨l,lj,full⟩)
  · let p : P n := (x,if x ≤ j then 0 else 1)
    have pfit : fits j p := by
      by_cases h : x ≤ j
      · exact Or.inl ⟨if_pos h,h⟩
      · exact Or.inr ⟨if_neg h,le_of_lt (lt_of_not_ge h)⟩
    have pne : p≠pivotSlot j z := fun e => xi ((congrArg Prod.fst e).trans hz)
    exact omits p ((fullFacet_mem _ _ _).mpr ⟨pfit,pne⟩) rfl
  · exact (show (0:Fin 2)≠1 by decide) ((cons _ lo).trans (cons _ up).symm)
  · exact (ne_of_gt jl) (force l (side _ lo).2 (side _ up).2)
  · exact lj (force l (full _ lo) (full _ up))

theorem terminal_exact_horn {n : Nat} (i j : Fin (n+1))
    (z : Fin (n+2)) (hz : (pivotSlot j z).1=i) (i_ne_j : i≠j)
    (a : SimplexCategoryᵒᵖ) (q : (Δ[n+1] : SSet.{u}).obj a) :
    (pivotChart j).app a q ∈
      (supportComplex (old i (allSides i j) (fun l => l≠j)) (old_down ..)).obj a ↔
    q ∈ (SSet.horn (n+1) z).obj a :=
  support_horn (old_down ..) (terminal_facets_present i j z hz i_ne_j)
    (terminal_facet_absent i j z hz i_ne_j) a q

end SSet.MixedPrism
