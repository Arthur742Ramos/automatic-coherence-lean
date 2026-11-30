module

public import Mathlib
public import AutomaticCoherence.MixedPrismSide

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

def stage {n : Nat} (i : Fin (n+1)) (A B : Fin (n+1) → Prop) :
    (orderedNerve.{u} (P n)).Subcomplex :=
  supportComplex (old i A B) (old_down ..)

theorem ordinalChart_range {n d : Nat} {a : SimplexCategoryᵒᵖ}
    {labels : Fin (d+1) → P n} {mon : Monotone labels}
    (inj : Function.Injective labels) (p : (orderedNerve.{u} (P n)).obj a) :
    p ∈ (SSet.Subcomplex.range (ordinalChart labels mon)).obj a ↔
      ∀ y ∈ vertices p, ∃ l, labels l=y := by
  change p∈Set.range ((ordinalChart labels mon).app a) ↔ _
  constructor
  · rintro ⟨q,rfl⟩ y hy
    rw [ordinalChart_vertices] at hy
    obtain ⟨l,_,e⟩ := Finset.mem_image.mp hy
    exact ⟨l,e⟩
  · intro h
    have data (x : Fin (a.unop.len+1)) : ∃ l, labels l=p.down x :=
      h _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
    let f := fun x => (data x).choose
    have point x : labels (f x)=p.down x := (data x).choose_spec
    have mf : Monotone f := by
      intro x y xy
      apply le_of_not_gt
      intro r
      have rr := mon r.le
      have e := le_antisymm rr (by rw [point,point]; exact p.down.monotone xy)
      exact (ne_of_lt r) (inj e)
    let q : a.unop ⟶ SimplexCategory.mk d := SimplexCategory.Hom.mk ⟨f,mf⟩
    refine ⟨stdSimplex.objEquiv.symm q,?_⟩
    change ULift.up ((⟨labels,mon⟩ : Fin (d+1) →o P n).comp
      (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm q)).toOrderHom)=p
    rw [Equiv.apply_symm_apply]
    apply ULift.ext
    apply OrderHom.ext
    funext x
    exact point x

theorem full_range {n : Nat} (k : Fin (n+1)) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P n)).obj a) :
    p ∈ (SSet.Subcomplex.range (pivotChart k)).obj a ↔ ∀ y ∈ vertices p, fits k y := by
  change p ∈ (SSet.Subcomplex.range (ordinalChart (pivotSlot k) (pivotSlot_mono k))).obj a ↔ _
  rw [ordinalChart_range (pivotSlot_inj k)]
  apply forall₂_congr
  intro y _
  rw [← pivot_image_iff]
  simp

theorem side_range {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P (d+1))).obj a) :
    p ∈ (SSet.Subcomplex.range (sideChart i k)).obj a ↔ ∀ y ∈ vertices p, sideFits i (i.succAbove k) y := by
  rw [sideChart]
  erw [ordinalChart_range (show Function.Injective (sideLabels i k) from (skip_inj i).comp (pivotSlot_inj k))]
  apply forall₂_congr
  intro y _
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.succAbove_ne _ _,(fits_skip_iff i k _).mpr (pivotSlot_proj_order k j)⟩
  · rintro ⟨hi,hf⟩
    obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq hi
    let q : P d := (x,y.2)
    have e : skip i q=y := Prod.ext hx rfl
    rw [←e] at hf ⊢
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((pivot_image_iff k q).mpr ((fits_skip_iff i k q).mp hf))
    exact ⟨j,congrArg (skip i) hj⟩

theorem stage_full_step {n : Nat} (i k : Fin (n+1)) (A B : Fin (n+1) → Prop) :
    stage.{u} i A (fun l => B l ∨ l=k) =
      stage i A B ⊔ SSet.Subcomplex.range (pivotChart k) := by
  ext a p
  change old i A (fun l => B l ∨ l=k) (vertices p) ↔
    old i A B (vertices p) ∨ p ∈ (SSet.Subcomplex.range (pivotChart k)).obj a
  rw [full_range]
  constructor
  · rintro (h | h | ⟨l,bel|rfl,fit⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr ⟨l,bel,fit⟩))
    · exact Or.inr fit
  · rintro ((h | h | ⟨l,bel,fit⟩)|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨l,Or.inl bel,fit⟩)
    · exact Or.inr (Or.inr ⟨k,Or.inr rfl,h⟩)

theorem stage_side_step {d : Nat} (i : Fin (d+2)) (k : Fin (d+1)) (A B : Fin (d+2) → Prop) :
    stage.{u} i (fun l => A l ∨ l=i.succAbove k) B =
      stage i A B ⊔ SSet.Subcomplex.range (sideChart i k) := by
  ext a p
  change old i (fun l => A l ∨ l=i.succAbove k) B (vertices p) ↔
    old i A B (vertices p) ∨ p ∈ (SSet.Subcomplex.range (sideChart i k)).obj a
  rw [side_range]
  constructor
  · rintro (h | ⟨l,bel|rfl,fit⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl ⟨l,bel,fit⟩))
    · exact Or.inr fit
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | ⟨l,bel,fit⟩ | h)|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨l,Or.inl bel,fit⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨i.succAbove k,Or.inr rfl,h⟩)

theorem stage_congr {n : Nat} (i : Fin (n+1)) {A B A' B' : Fin (n+1) → Prop}
    (a : ∀ l, A l ↔ A' l) (b : ∀ l, B l ↔ B' l) :
    stage.{u} i A B=stage i A' B' := by
  congr 1
  · funext l; exact propext (a l)
  · funext l; exact propext (b l)

end SSet.MixedPrism
