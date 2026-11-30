module

public import AutomaticCoherence.NativeHornAttachmentInterpreter
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet
universe u
private structure RelativeChartRangeGluing (Y V K : SSet.{u}) (A : Y.Subcomplex) (c : V ⟶ Y) where
  injective : ∀ a, Function.Injective (c.app a)
  old : A.toSSet ⟶ K
  top : V ⟶ K
  agree : ∀ a x (h : c.app a x∈A.obj a), old.app a ⟨c.app a x,h⟩=top.app a x

namespace RelativeChartRangeGluing
variable {Y V K : SSet.{u}} {A : Y.Subcomplex} {c : V ⟶ Y} (D : RelativeChartRangeGluing Y V K A c)

private theorem chosen_of_new {a : SimplexCategoryᵒᵖ}
    (v : (A ⊔ SSet.Subcomplex.range c).toSSet.obj a) (h : v.val∉A.obj a) :
    ∃ s : V.obj a, c.app a s=v.val := by
  rcases (show v.val∈A.obj a ∨ v.val∈Set.range (c.app a) from v.property) with e|e
  · exact False.elim (h e)
  · exact e

private noncomputable def glueSlot (a : SimplexCategoryᵒᵖ)
    (v : (A ⊔ SSet.Subcomplex.range c).toSSet.obj a) : K.obj a := by
  classical
  exact if h : v.val∈A.obj a then D.old.app a ⟨v.val,h⟩
      else D.top.app a (chosen_of_new v h).choose

theorem slot_old (a : SimplexCategoryᵒᵖ) (p : A.toSSet.obj a) :
    D.glueSlot a ((inclusionOfLE (B := A ⊔ SSet.Subcomplex.range c) le_sup_left).app a p) =
    D.old.app a p := by
  classical
  let q := (inclusionOfLE (B := A ⊔ SSet.Subcomplex.range c) le_sup_left).app a p
  have h : q.val∈A.obj a := p.property
  change D.glueSlot a q = _
  rw [glueSlot,dif_pos h]
  rfl

theorem slot_top (a : SimplexCategoryᵒᵖ) (p : V.obj a) :
    D.glueSlot a ⟨c.app a p,Or.inr (Set.mem_range_self p)⟩=D.top.app a p := by
  classical
  let q : (A ⊔ SSet.Subcomplex.range c).toSSet.obj a := ⟨c.app a p,Or.inr (Set.mem_range_self p)⟩
  change D.glueSlot a q = _
  by_cases h : q.val∈A.obj a
  · rw [glueSlot,dif_pos h]
    exact D.agree a p h
  · rw [glueSlot,dif_neg h]
    exact congrArg (D.top.app a) (D.injective _ (chosen_of_new q h).choose_spec)

noncomputable def glue : (A ⊔ SSet.Subcomplex.range c).toSSet ⟶ K where
  app a := ↾D.glueSlot a
  naturality a b f := by
    ext p
    let B := A ⊔ SSet.Subcomplex.range c
    change D.glueSlot b (B.toSSet.map f p)=K.map f (D.glueSlot a p)
    by_cases h : p.val∈A.obj a
    · let r : A.toSSet.obj a := ⟨p.val,h⟩
      let j := inclusionOfLE (B := B) le_sup_left
      have pr : j.app a r=p := Subtype.ext rfl
      have pe : B.toSSet.map f (j.app a r)=j.app b (A.toSSet.map f r) :=
        (ConcreteCategory.congr_hom (j.naturality f) r).symm
      rw [←pr,pe,D.slot_old,D.slot_old]
      exact ConcreteCategory.congr_hom (D.old.naturality f) r
    · obtain ⟨x,hx⟩ := chosen_of_new p h
      have pe : (⟨c.app a x,Or.inr (Set.mem_range_self x)⟩ : B.toSSet.obj a)=p := Subtype.ext hx
      have new : B.toSSet.map f (⟨c.app a x,Or.inr (Set.mem_range_self x)⟩ : B.toSSet.obj a) =
          ⟨c.app b (V.map f x),Or.inr (Set.mem_range_self _)⟩ :=
        Subtype.ext ((ConcreteCategory.congr_hom (c.naturality f) x).symm)
      rw [←pe,new,D.slot_top,D.slot_top]
      exact ConcreteCategory.congr_hom (D.top.naturality f) x

theorem glue_old : inclusionOfLE (B := A ⊔ SSet.Subcomplex.range c) le_sup_left ≫ D.glue = D.old := by
  apply NatTrans.ext
  funext a
  ext p
  exact D.slot_old a p

end RelativeChartRangeGluing

private theorem RelativeChartRangeGluing.glue_over {Y V K L : SSet.{u}} {A : Y.Subcomplex}
    {c : V ⟶ Y} (D : RelativeChartRangeGluing Y V K A c) (p : K ⟶ L)
    (v : (A ⊔ Subcomplex.range c).toSSet ⟶ L)
    (ha : D.old ≫ p=inclusionOfLE le_sup_left ≫ v)
    (ht : D.top ≫ p=
      ({ app := fun a => ↾fun x => ⟨c.app a x, Or.inr (Set.mem_range_self x)⟩
         naturality := by
           intro a b f; ext x; apply Subtype.ext; exact ConcreteCategory.congr_hom (c.naturality f) x } :
          V ⟶ (A ⊔ Subcomplex.range c).toSSet) ≫ v) :
    D.glue ≫ p=v := by
  apply NatTrans.ext
  funext a
  ext x
  rcases (show x.val∈A.obj a ∨ x.val∈Set.range (c.app a) from x.property) with old|⟨t,ht'⟩
  · let z : A.toSSet.obj a := ⟨x.val,old⟩
    have e : (inclusionOfLE (B:=A ⊔ Subcomplex.range c) le_sup_left).app a z=x := Subtype.ext rfl
    rw [←e]
    change p.app a (D.glueSlot a ((inclusionOfLE (B:=A ⊔ Subcomplex.range c) le_sup_left).app a z)) =
      v.app a ((inclusionOfLE (B:=A ⊔ Subcomplex.range c) le_sup_left).app a z)
    rw [D.slot_old]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ha a) z
  · have e : (⟨c.app a t,Or.inr (Set.mem_range_self t)⟩ : (A ⊔ Subcomplex.range c).toSSet.obj a)=x :=
      Subtype.ext ht'
    rw [←e]
    change p.app a (D.glueSlot a ⟨c.app a t,Or.inr (Set.mem_range_self t)⟩) =
      v.app a ⟨c.app a t,Or.inr (Set.mem_range_self t)⟩
    rw [D.slot_top]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ht a) t

theorem exact_horn_attachment_rlp {Y K L : SSet.{u}} (A : Y.Subcomplex)
    {d : Nat} (i : Fin (d+2)) (c : Δ[d+1] ⟶ Y) (p : K ⟶ L)
    (inj : ∀ a, Function.Injective (c.app a))
    (inter : ∀ a x, c.app a x∈A.obj a ↔ x∈(SSet.horn (d+1) i).obj a)
    [HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p] :
    HasLiftingProperty (inclusionOfLE (B:=A ⊔ Subcomplex.range c) le_sup_left) p := by
  constructor
  intro u v square
  let fromHorn : (SSet.horn (d+1) i).toSSet ⟶ A.toSSet :=
    { app := fun a => ↾fun x => ⟨c.app a x.val,(inter a x.val).mpr x.property⟩
      naturality := by
        intro a b e; ext x; apply Subtype.ext; exact ConcreteCategory.congr_hom (c.naturality e) x.val }
  let fromChart : Δ[d+1] ⟶ (A ⊔ Subcomplex.range c).toSSet :=
    { app := fun a => ↾fun x => ⟨c.app a x,Or.inr (Set.mem_range_self x)⟩
      naturality := by
        intro a b e; ext x; apply Subtype.ext; exact ConcreteCategory.congr_hom (c.naturality e) x }
  have comp : fromHorn ≫ (inclusionOfLE (B:=A ⊔ Subcomplex.range c) le_sup_left) =
      (SSet.horn (d+1) i).ι ≫ fromChart := rfl
  have sq : CommSq (fromHorn≫u) (SSet.horn (d+1) i).ι p (fromChart≫v) := ⟨by
    rw [Category.assoc,square.w,←Category.assoc,comp,Category.assoc]⟩
  let D : RelativeChartRangeGluing Y Δ[d+1] K A c :=
    { injective := inj
      old := u
      top := sq.lift
      agree := fun a x hx => (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left a)
        ⟨x,(inter a x).mp hx⟩).symm }
  exact ⟨⟨D.glue,D.glue_old,D.glue_over p v square.w sq.fac_right⟩⟩

/-- Exact horn filtrations lift over a prescribed target, not merely into a
Kan complex. Useful for obtaining model-free relative homotopies. -/
theorem NativeHornFiltration.rlp {Y K L : SSet.{u}} (p : K ⟶ L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    {A B : Y.Subcomplex} (F : NativeHornFiltration A B) :
    HasLiftingProperty (inclusionOfLE F.le) p := by
  induction F with
  | refl =>
    constructor
    intro u v square
    exact ⟨⟨u,rfl,square.w⟩⟩
  | @extend B d F i c inj inter ih =>
    let j := inclusionOfLE (B:=B ⊔ Subcomplex.range c) le_sup_left
    haveI := horns d i
    letI := exact_horn_attachment_rlp B i c p inj inter
    have eq : inclusionOfLE F.le ≫ j = inclusionOfLE (F.le.trans le_sup_left) := rfl
    rw [←eq]
    letI := ih
    infer_instance

end SSet
