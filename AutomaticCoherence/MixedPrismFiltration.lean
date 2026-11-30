module

public import Mathlib
public import AutomaticCoherence.MixedPrismTelescope

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

def sideAt {d : Nat} (i : Fin (d+2)) (s : Nat) (l : Fin (d+2)) : Prop :=
  ∃ x : Fin (d+1), i.succAbove x=l ∧ s ≤ x.val

theorem sideAt_succ {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (l : Fin (d+2)) :
    sideAt i k.val l ↔ sidePrior i k l ∨ l=i.succAbove k := by
  constructor
  · rintro ⟨x,rfl,le⟩
    by_cases e : x=k
    · exact Or.inr (congrArg i.succAbove e)
    · exact Or.inl ⟨Fin.ne_succAbove _ _,
        (Fin.succAboveOrderEmb i).strictMono (lt_of_le_of_ne le (Ne.symm e))⟩
  · rintro (⟨ne,lt⟩|rfl)
    · obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq ne.symm
      exact ⟨x,rfl,((Fin.succAboveOrderEmb i).lt_iff_lt.mp lt).le⟩
    · exact ⟨k,rfl,le_rfl⟩

theorem sidePrior_eq {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (l : Fin (d+2)) :
    sideAt i (k.val+1) l ↔ sidePrior i k l := by
  constructor
  · rintro ⟨x,rfl,le⟩
    exact ⟨Fin.ne_succAbove _ _,(Fin.succAboveOrderEmb i).strictMono le⟩
  · rintro ⟨ne,lt⟩
    obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq ne.symm
    exact ⟨x,rfl,(Fin.succAboveOrderEmb i).lt_iff_lt.mp lt⟩

def start {n : Nat} (i : Fin (n+1)) := stage.{u} i (fun _ => False) (fun _ => False)

theorem side_filtration {d : Nat} (i : Fin (d+2)) :
    NativeHornFiltration (start.{u} i) (stage i (allSides i (i.succAbove 0)) (fun _ => False)) := by
  have aux (m : Nat) (mle : m ≤ d) :
      NativeHornFiltration (start.{u} i) (stage i (sideAt i (d+1-m)) (fun _ => False)) := by
    induction m with
    | zero =>
      rw [stage_congr i (A':=fun _ => False) (fun l => by
        constructor
        · rintro ⟨x,_,le⟩; have := x.isLt; omega
        · exact False.elim) (fun _ => Iff.rfl)]
      exact .refl _
    | succ m ih =>
      let k : Fin (d+1) := ⟨d+1-(m+1),by omega⟩
      have eq₁ : d+1-(m+1)=k.val := rfl
      have eq₂ : d+1-m=k.val+1 := by dsimp [k]; omega
      have prior := ih (by omega)
      rw [eq₂,stage_congr i (sidePrior_eq i k) (fun _ => Iff.rfl)] at prior
      rw [eq₁,stage_congr i (sideAt_succ i k) (fun _ => Iff.rfl),stage_side_step]
      exact .extend prior (lowerPivot k) (sideChart i k) (sideChart_inj i k)
        (side_exact_horn i k (by dsimp [k]; omega))
  have h := aux d le_rfl
  have eq : d+1-d=(0 : Fin (d+1)).val+1 := by simp
  rw [eq,stage_congr i (sidePrior_eq i 0) (fun _ => Iff.rfl)] at h
  exact h

theorem full_descend {n : Nat} (i j : Fin (n+1)) {C : (orderedNerve.{u} (P n)).Subcomplex}
    (seed : NativeHornFiltration C (stage i (allSides i j) (fun _ => False))) :
    NativeHornFiltration C (stage i (allSides i j) (fun l => j < l)) := by
  have aux (m : Nat) (mle : m ≤ n-j.val) :
      NativeHornFiltration C (stage i (allSides i j) (fun l => n+1-m ≤ l.val)) := by
    induction m with
    | zero =>
      rw [stage_congr i (fun _ => Iff.rfl) (B':=fun _ => False) (fun l => by
        simp only [Nat.sub_zero,iff_false]
        exact Nat.not_le_of_gt l.isLt)]
      exact seed
    | succ m ih =>
      let k : Fin (n+1) := ⟨n+1-(m+1),by omega⟩
      have jk : j < k := by change j.val < k.val; dsimp [k]; omega
      have e₁ : n+1-(m+1)=k.val := rfl
      have e₂ : n+1-m=k.val+1 := by dsimp [k]; omega
      have prior := ih (by omega)
      rw [e₂] at prior
      rw [e₁,stage_congr i (fun _ => Iff.rfl) (B':=fun l => k < l ∨ l=k) (fun l => by
        change k.val ≤ l.val ↔ k.val < l.val ∨ l=k
        rw [← Fin.val_inj (a:=l) (b:=k)]
        omega),stage_full_step]
      exact .extend prior (lowerPivot k) (pivotChart k) (pivotChart_inj k) (descending_exact_horn i j k jk)
  have last := aux (n-j.val) le_rfl
  have e : n+1-(n-j.val)=j.val+1 := by have := j.isLt; omega
  rw [e] at last
  exact last

theorem full_ascend {n : Nat} (i j : Fin (n+1)) (first : ∀ l, l < j → l=i)
    {C : (orderedNerve.{u} (P n)).Subcomplex}
    (seed : NativeHornFiltration C (stage i (allSides i j) (fun l => j < l))) :
    NativeHornFiltration C (stage i (allSides i j) (fun l => l≠j)) := by
  have aux (m : Nat) (mle : m ≤ j.val) :
      NativeHornFiltration C (stage i (allSides i j) (fun l => l.val < m ∨ j < l)) := by
    induction m with
    | zero =>
      rw [stage_congr i (fun _ => Iff.rfl) (B':=fun l => j < l) (fun _ => by simp)]
      exact seed
    | succ m ih =>
      let k : Fin (n+1) := ⟨m,by have := j.isLt; omega⟩
      have kj : k < j := mle
      have prior := ih (by omega)
      change NativeHornFiltration C (stage i (allSides i j) (fun l => l < k ∨ j < l)) at prior
      rw [stage_congr i (fun _ => Iff.rfl) (B':=fun l => (l < k ∨ j < l) ∨ l=k) (fun l => by
        change l.val < m+1 ∨ j < l ↔ (l.val < m ∨ j < l) ∨ l=k
        rw [← Fin.val_inj (a:=l) (b:=k)]
        change _ ↔ (l.val < m ∨ j < l) ∨ l.val=m
        omega),stage_full_step]
      exact .extend prior (upperPivot k) (pivotChart k) (pivotChart_inj k) (ascending_exact_horn i j k kj first)
  have last := aux j.val le_rfl
  rw [stage_congr i (fun _ => Iff.rfl) (B':=fun l => l≠j) (fun l => by
    change l.val < j.val ∨ j.val < l.val ↔ l≠j
    change _ ↔ ¬ l=j
    simp only [← Fin.val_inj (a:=l) (b:=j)]
    omega)] at last
  exact last

theorem fits_some {n : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P n)).obj a) : ∃ k, ∀ y ∈ vertices p, fits k y := by
  let hi : Finset (Fin (n+1)) := ((vertices p).filter (fun y => y.2=1)).image Prod.fst
  by_cases h : hi.Nonempty
  · let k := hi.min' h
    have km : k∈hi := Finset.min'_mem hi h
    obtain ⟨v,hv,kv⟩ := Finset.mem_image.mp km
    obtain ⟨i,_,iv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    have vt := (Finset.mem_filter.mp hv).2
    refine ⟨k,fun y hy => ?_⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    by_cases sj : (p.down j).2=1
    · exact Or.inr ⟨sj,Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_filter.mpr ⟨hy,sj⟩,rfl⟩)⟩
    · have zero : (p.down j).2=0 := by
        have lt := (p.down j).2.isLt
        exact Fin.ext (by by_contra hz; exact sj (Fin.ext (by omega)))
      have ji : j ≤ i := by
        apply le_of_not_gt
        intro ij
        have pr := (p.down.monotone ij.le).2
        rw [iv,vt,zero] at pr
        exact (show ¬(1 : Fin 2)≤0 by decide) pr
      exact Or.inl ⟨zero,by simpa only [iv,kv] using (p.down.monotone ji).1⟩
  · refine ⟨Fin.last n,fun y hy => Or.inl ⟨?_,Fin.le_last _⟩⟩
    by_contra ne
    have one : y.2=1 := Fin.ext (by have := y.2.isLt; by_contra hh; exact ne (Fin.ext (by omega)))
    exact h ⟨y.1,Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,one⟩,rfl⟩⟩

theorem stage_full_top {n : Nat} (i : Fin (n+1)) (A : Fin (n+1) → Prop) :
    stage.{u} i A (fun _ => True)=⊤ := by
  ext a p
  change old i A (fun _ => True) (vertices p) ↔ True
  exact ⟨fun _ => trivial,fun _ => by
    obtain ⟨k,h⟩ := fits_some p
    exact Or.inr (Or.inr ⟨k,trivial,h⟩)⟩

/-- All-dimensional two-ended ordinary mixed-prism horn filtration:
the old complex is the spatial horn prism plus both end simplices. -/
theorem mixedPrism_filtration (d : Nat) (i : Fin (d+2)) :
    NativeHornFiltration (start.{u} i) (⊤ : (orderedNerve.{u} (P (d+1))).Subcomplex) := by
  let j := i.succAbove (0 : Fin (d+1))
  have ij : i≠j := Fin.ne_succAbove i 0
  have first (l : Fin (d+2)) (lt : l < j) : l=i := by
    by_contra ne
    obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq ne
    have e := (Fin.succAboveOrderEmb i).lt_iff_lt.mp lt
    exact (Nat.not_lt_zero _) e
  have prior := full_ascend i j first (full_descend i j (side_filtration i))
  have zdata : ∃ z : Fin (d+3), (pivotSlot j z).1=i := by
    let p : P (d+1) := (i,if i ≤ j then 0 else 1)
    have hf : fits j p := by
      by_cases le : i ≤ j
      · exact Or.inl ⟨if_pos le,le⟩
      · exact Or.inr ⟨if_neg le,le_of_lt (lt_of_not_ge le)⟩
    obtain ⟨z,_,e⟩ := Finset.mem_image.mp ((pivot_image_iff j p).mpr hf)
    exact ⟨z,congrArg Prod.fst e⟩
  obtain ⟨z,hz⟩ := zdata
  have top : stage.{u} i (allSides i j) (fun l => l≠j ∨ l=j)=⊤ := by
    rw [stage_congr i (fun _ => Iff.rfl) (B':=fun _ => True) (fun l => ⟨fun _ => trivial, fun _ => (em (l=j)).elim Or.inr Or.inl⟩),stage_full_top]
  rw [← top,stage_full_step]
  exact .extend prior z (pivotChart j) (pivotChart_inj j) (terminal_exact_horn i j z hz ij)

end SSet.MixedPrism
