module

public import AutomaticCoherence.OrderedCylinderCertificate
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet
universe u

/-- Inclusion from the smaller of two genuine simplicial subcomplexes. -/
def inclusionOfLE {X : SSet.{u}} {A B : X.Subcomplex} (h : A ≤ B) :
    A.toSSet ⟶ B.toSSet where
  app a := ↾fun x => ⟨x.val,h a x.property⟩
  naturality _ _ _ := rfl

private structure ChartRangeGluing (Y V K : SSet.{u}) (A : Y.Subcomplex) (c : V ⟶ Y) where
  injective : ∀ a, Function.Injective (c.app a)
  old : A.toSSet ⟶ K
  top : V ⟶ K
  agree : ∀ a x (h : c.app a x∈A.obj a), old.app a ⟨c.app a x,h⟩=top.app a x

namespace ChartRangeGluing
variable {Y V K : SSet.{u}} {A : Y.Subcomplex} {c : V ⟶ Y} (D : ChartRangeGluing Y V K A c)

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

end ChartRangeGluing

/-- A single exact oriented horn attachment, interpreted inside the
native simplicial category. The old intersection must be exactly
the specified horn. A closed geometric homotopy is not used here. -/
theorem KanComplex.extend_of_exact_horn_intersection {Y K : SSet.{u}} [SSet.KanComplex K]
    (A : Y.Subcomplex) {d : Nat} (i : Fin (d+2)) (c : Δ[d+1] ⟶ Y)
    (inj : ∀ a, Function.Injective (c.app a))
    (inter : ∀ a p, c.app a p∈A.obj a ↔ p∈(SSet.horn (d+1) i).obj a)
    (f : A.toSSet ⟶ K) :
    ∃ g : (A ⊔ SSet.Subcomplex.range c).toSSet ⟶ K,
      inclusionOfLE (B := A ⊔ SSet.Subcomplex.range c) le_sup_left ≫ g=f := by
  let fromHorn : (SSet.horn (d+1) i).toSSet ⟶ A.toSSet :=
    { app := fun a => ↾fun x => ⟨c.app a x.val,(inter a x.val).mpr x.property⟩
      naturality := by
        intro a b e
        funext x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (c.naturality e) x.val }
  obtain ⟨fill,he⟩ := SSet.KanComplex.hornFilling (fromHorn ≫ f)
  let D : ChartRangeGluing Y Δ[d+1] K A c :=
    { injective := inj
      old := f
      top := fill
      agree := fun a p hp => ConcreteCategory.congr_hom (NatTrans.congr_app he a) ⟨p,(inter a p).mp hp⟩ }
  exact ⟨D.glue,D.glue_old⟩

/-- A sequence already interpreted as exact original horn attachments.
The data are not accepted based merely on a claimed combinatorial
collapse count. -/
inductive NativeHornFiltration {Y : SSet.{u}} : Y.Subcomplex → Y.Subcomplex → Prop
  | refl (A) : NativeHornFiltration A A
  | extend {A B : Y.Subcomplex} {d : Nat} (F : NativeHornFiltration A B)
      (i : Fin (d+2)) (c : Δ[d+1] ⟶ Y)
      (inj : ∀ a, Function.Injective (c.app a))
      (inter : ∀ a p, c.app a p∈B.obj a ↔ p∈(SSet.horn (d+1) i).obj a) :
      NativeHornFiltration A (B ⊔ SSet.Subcomplex.range c)

theorem NativeHornFiltration.le {Y : SSet.{u}} {A B : Y.Subcomplex}
    (F : NativeHornFiltration A B) : A ≤ B := by
  induction F with
  | refl => rfl
  | extend _ _ _ _ _ ih => exact ih.trans le_sup_left

theorem NativeHornFiltration.extend_map {Y K : SSet.{u}} [SSet.KanComplex K] {A B : Y.Subcomplex}
    (F : NativeHornFiltration A B) (f : A.toSSet ⟶ K) :
    ∃ g : B.toSSet ⟶ K, inclusionOfLE F.le ≫ g=f := by
  induction F with
  | refl => exact ⟨f,rfl⟩
  | @extend B d F i c inj inter ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨g',he⟩ := KanComplex.extend_of_exact_horn_intersection B i c inj inter g
    refine ⟨g',?_⟩
    have comp : inclusionOfLE F.le ≫ inclusionOfLE (B := B ⊔ SSet.Subcomplex.range c) le_sup_left =
      inclusionOfLE (B := B ⊔ SSet.Subcomplex.range c) (F.le.trans le_sup_left) := rfl
    rw [←comp,Category.assoc,he,hg]

end SSet
