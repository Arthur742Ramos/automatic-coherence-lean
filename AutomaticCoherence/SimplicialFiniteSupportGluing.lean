module

public import Mathlib
public import AutomaticCoherence.NativeSubdivisionCylinderRelabel

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.SimplicialFiniteSupportGluing
universe u
variable {P : Type} {Y K : SSet.{u}}

structure Datum (P : Type) (Y : SSet.{u}) where
  support : ∀ a, Y.obj a → Finset P
  restrict : ∀ {a b} (f : a⟶b) (p : Y.obj a), support b (Y.map f p)⊆support a p

namespace Datum
variable (D : Datum P Y)

def cell (T : Finset P) : Y.Subcomplex where
  obj a := {p | D.support a p ⊆ T}
  map f p h := (D.restrict f p).trans h

def layer (old : Y.Subcomplex) (n : Nat) : Y.Subcomplex where
  obj a := {p | p∈old.obj a ∨ (D.support a p).card ≤ n}
  map f p h := by
    rcases h with oldH | num
    · exact Or.inl (old.map f oldH)
    · exact Or.inr ((Finset.card_le_card (D.restrict f p)).trans num)

theorem layer_inclusion (old : Y.Subcomplex) {n m : Nat} (h : n ≤ m) :
    D.layer old n ≤ D.layer old m := by
  intro a p hp
  exact hp.imp id (fun k => k.trans h)

theorem layer_old (old : Y.Subcomplex) (n : Nat) : old ≤ D.layer old n :=
  fun _ _ h => Or.inl h

theorem layer_zero (old : Y.Subcomplex) (ne : ∀ a p, (D.support a p).Nonempty) :
    D.layer old 0=old := by
  ext a p
  change (p∈old.obj a ∨ (D.support a p).card≤0) ↔ p∈old.obj a
  exact ⟨fun h => h.resolve_right (Nat.not_le_of_gt (Finset.card_pos.mpr (ne a p))),Or.inl⟩

def Requirement (old : Y.Subcomplex) (n : Nat) (f : (D.layer old n).toSSet ⟶ K)
    (T : Finset P) (g : (D.cell T).toSSet ⟶ K) : Prop :=
  ∀ (a : SimplexCategoryᵒᵖ) (p : (D.cell T).toSSet.obj a)
    (e : p.val∈(D.layer old n).obj a), g.app a p=f.app a ⟨p.val,e⟩

def NewCell (old : Y.Subcomplex) (n : Nat) (T : Finset P) : Prop :=
  ∃ (a : SimplexCategoryᵒᵖ) (p : Y.obj a), p∈(D.layer old (n+1)).obj a ∧
    p∉(D.layer old n).obj a ∧ D.support a p=T

variable {D}

theorem new_card {old : Y.Subcomplex} {n : Nat} {a : SimplexCategoryᵒᵖ}
    {p : Y.obj a} (hi : p∈(D.layer old (n+1)).obj a)
    (lo : p∉(D.layer old n).obj a) : (D.support a p).card=n+1 := by
  have b : (D.support a p).card ≤ n+1 :=
    hi.resolve_left (fun h => lo (Or.inl h))
  have c : ¬(D.support a p).card ≤ n := fun h => lo (Or.inr h)
  omega

theorem new_not_old {old : Y.Subcomplex} {n : Nat} {T : Finset P}
    (v : D.NewCell old n T) :
    T.card=n+1 ∧ ∃ (a : SimplexCategoryᵒᵖ) (p : Y.obj a), D.support a p=T ∧ p∉old.obj a := by
  obtain ⟨a,p,new,prev,h⟩ := v
  exact ⟨h ▸ new_card new prev,⟨a,p,h,fun x => prev (Or.inl x)⟩⟩

variable {old : Y.Subcomplex} {n : Nat} {f : (D.layer old n).toSSet ⟶ K}
  (localExtension : ∀ T : Finset P, D.NewCell old n T →
    ∃ g : (D.cell T).toSSet ⟶ K, D.Requirement old n f T g)

private noncomputable def localValue (a : SimplexCategoryᵒᵖ)
    (p : (D.layer old (n+1)).toSSet.obj a)
    (lo : p.val∉(D.layer old n).obj a) : K.obj a :=
  (localExtension (D.support a p.val) ⟨a,p.val,p.property,lo,rfl⟩).choose.app a ⟨p.val,fun _ h => h⟩

private noncomputable def globalValue (a : SimplexCategoryᵒᵖ)
    (p : (D.layer old (n+1)).toSSet.obj a) : K.obj a := by
  classical
  exact if h : p.val∈(D.layer old n).obj a then f.app a ⟨p.val,h⟩
    else localValue localExtension a p h

private theorem localValue_eq {a : SimplexCategoryᵒᵖ} (p : (D.layer old (n+1)).toSSet.obj a)
    (lo : p.val∉(D.layer old n).obj a) (T : Finset P) (new : D.NewCell old n T)
    (e : D.support a p.val=T) (h : D.support a p.val⊆T) :
    localValue localExtension a p lo = (localExtension T new).choose.app a ⟨p.val,h⟩ := by
  subst T
  rfl

include localExtension in
/-- Purely native simultaneous gluing along the chosen physical supports;
every restriction of a new support either stays in the same chosen cell or
returns to a supplied old value. -/
theorem extendStep :
    ∃ g : (D.layer old (n+1)).toSSet ⟶ K,
      inclusionOfLE (D.layer_inclusion old (Nat.le_succ n)) ≫ g=f := by
  classical
  let g : (D.layer old (n+1)).toSSet ⟶ K :=
    { app := globalValue localExtension
      naturality := by
        intro a b e
        funext p
        let q := (D.layer old (n+1)).toSSet.map e p
        change globalValue localExtension b q = K.map e (globalValue localExtension a p)
        by_cases oldp : p.val∈(D.layer old n).obj a
        · have oldq : q.val∈(D.layer old n).obj b := (D.layer old n).map e oldp
          simp only [globalValue,dif_pos oldp,dif_pos oldq]
          exact ConcreteCategory.congr_hom (f.naturality e) ⟨p.val,oldp⟩
        · let T := D.support a p.val
          have new : D.NewCell old n T := ⟨a,p.val,p.property,oldp,rfl⟩
          let M := (localExtension T new).choose
          have agree := (localExtension T new).choose_spec
          have contained : D.support b q.val⊆T := D.restrict e p.val
          have natural := ConcreteCategory.congr_hom (M.naturality e) ⟨p.val,fun _ h => h⟩
          change M.app b ⟨q.val,contained⟩=K.map e (M.app a ⟨p.val,fun _ h => h⟩) at natural
          simp only [globalValue,dif_neg oldp]
          rw [localValue_eq localExtension p oldp T new rfl (fun _ h => h),←natural]
          by_cases oldq : q.val∈(D.layer old n).obj b
          · rw [dif_pos oldq]
            exact (agree b ⟨q.val,contained⟩ oldq).symm
          · rw [dif_neg oldq]
            have eq : D.support b q.val=T :=
              Finset.eq_of_subset_of_card_le contained
                ((new_card p.property oldp).trans (new_card q.property oldq).symm).le
            exact localValue_eq localExtension q oldq T new eq contained }
  refine ⟨g,?_⟩
  apply NatTrans.ext
  funext a
  ext p
  change globalValue localExtension a ((inclusionOfLE (D.layer_inclusion old (Nat.le_succ n))).app a p)=_
  have pp : ((inclusionOfLE (D.layer_inclusion old (Nat.le_succ n))).app a p).val∈(D.layer old n).obj a :=
    p.property
  unfold globalValue
  rw [dif_pos pp]
  rfl

end Datum
end SSet.SimplicialFiniteSupportGluing
