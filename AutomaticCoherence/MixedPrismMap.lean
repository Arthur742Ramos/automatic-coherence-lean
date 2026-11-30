module

public import Mathlib
public import AutomaticCoherence.MixedPrismFiltration
public import AutomaticCoherence.OrdinaryKanMappingFactor

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism MixedPrism
universe u
variable {Y : SSet.{u}} {d : Nat} {i : Fin (d+2)}

def inSpatialHorn {a : SimplexCategoryᵒᵖ} (p : (Prism.{u} (mk (d+1))).obj a) : Prop :=
    ∃ j : Fin (d+2), j≠i ∧ ∀ k, (p.down k).1≠j

def hornLabel {a : SimplexCategoryᵒᵖ} (p : (Prism.{u} (mk (d+1))).obj a)
    (h : inSpatialHorn (i:=i) p) : (SSet.horn.{u} (d+1) i).toSSet.obj a := by
  refine ⟨projectedLabel p,?_⟩
  rw [OrderedCylinderCertificate.hornSlots]
  unfold projectedLabel
  rw [Equiv.apply_symm_apply]
  exact h

def fixedTime {a : SimplexCategoryᵒᵖ} (p : (Prism.{u} (mk (d+1))).obj a)
    (t : Fin 2) : Prop := ∀ k, (p.down k).2=t

theorem start_cases {a : SimplexCategoryᵒᵖ} (p : (start.{u} i).toSSet.obj a) :
    inSpatialHorn (i:=i) p.val ∨ ∃ t, fixedTime p.val t := by
  have h : old i (fun _ => False) (fun _ => False) (vertices p.val) := p.property
  rcases h with (⟨j,ne,m⟩|⟨t,c⟩)|⟨_,e,_⟩|⟨_,e,_⟩
  · exact Or.inl ⟨j,ne,fun k => m _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)⟩
  · exact Or.inr ⟨t,fun k => c _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)⟩
  · exact False.elim e
  · exact False.elim e

theorem start_horn {a : SimplexCategoryᵒᵖ} {p : (Prism.{u} (mk (d+1))).obj a}
    (h : inSpatialHorn (i:=i) p) : p∈(start.{u} i).obj a := by
  change old i (fun _ => False) (fun _ => False) (vertices p)
  obtain ⟨j,ne,m⟩ := h
  exact Or.inl (Or.inl ⟨j,ne,fun y hy => by obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy; exact m k⟩)

theorem start_time {a : SimplexCategoryᵒᵖ} {p : (Prism.{u} (mk (d+1))).obj a}
    {t : Fin 2} (h : fixedTime p t) : p∈(start.{u} i).obj a := by
  change old i (fun _ => False) (fun _ => False) (vertices p)
  exact Or.inl (Or.inr ⟨t,fun y hy => by obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy; exact h k⟩)

variable (U : (SSet.horn.{u} (d+1) i).toSSet ⟶ pathObject Y) (V : Fin 2 → (Δ[d+1] ⟶ Y))
    (overlap : ∀ t, U ≫ eval Y t = (SSet.horn.{u} (d+1) i).ι ≫ V t)

private theorem start_not_horn {a : SimplexCategoryᵒᵖ} (p : (start.{u} i).toSSet.obj a)
    (h : ¬inSpatialHorn (i:=i) p.val) : ∃ t, fixedTime p.val t :=
  (start_cases p).resolve_left h

noncomputable def mixedSlot (a : SimplexCategoryᵒᵖ) (p : (start.{u} i).toSSet.obj a) :
    Y.obj a := by
  classical
  exact if h : inSpatialHorn (i:=i) p.val then
    (U.app a (hornLabel p.val h)).app a (prismPoint a.unop (time (a:=a.unop) (b:=mk (d+1)) p.val))
    else (V (start_not_horn p h).choose).app a (projectedLabel p.val)

theorem mixedSlot_horn (a : SimplexCategoryᵒᵖ) (p : (start.{u} i).toSSet.obj a)
    (h : inSpatialHorn (i:=i) p.val) :
    mixedSlot U V a p =
      (U.app a (hornLabel p.val h)).app a (prismPoint a.unop (time (a:=a.unop) (b:=mk (d+1)) p.val)) := by
  simp [mixedSlot,h]

include overlap in
theorem mixedSlot_time (a : SimplexCategoryᵒᵖ) (p : (start.{u} i).toSSet.obj a)
    (t : Fin 2) (h : fixedTime p.val t) : mixedSlot U V a p=(V t).app a (projectedLabel p.val) := by
  classical
  by_cases hh : inSpatialHorn (i:=i) p.val
  · rw [mixedSlot_horn U V a p hh]
    have times : time (a:=a.unop) (b:=mk (d+1)) p.val=timeConstant a.unop t :=
      OrderHom.ext _ _ (funext h)
    rw [times]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (overlap t) a) (hornLabel p.val hh)
  · rw [mixedSlot,dif_neg hh]
    have e : (start_not_horn p hh).choose=t :=
      ((start_not_horn p hh).choose_spec 0).symm.trans (h 0)
    rw [e]

private theorem hornLabel_map {a b : SimplexCategoryᵒᵖ} (f : a⟶b)
    (p : (Prism.{u} (mk (d+1))).obj a) (hp : inSpatialHorn (i:=i) p) :
    ∃ h : inSpatialHorn (i:=i) ((Prism.{u} (mk (d+1))).map f p),
      (SSet.horn.{u} (d+1) i).toSSet.map f (hornLabel p hp)=
        hornLabel ((Prism.{u} (mk (d+1))).map f p) h := by
  obtain ⟨j,hj,m⟩ := hp
  exact ⟨⟨j,hj,fun k => m (f.unop.toOrderHom k)⟩,Subtype.ext rfl⟩

/-- The prism data prescribed on the whole spatial horn and both actual end
simplices glue to a native map, with correct compatibility for degeneracies. -/
noncomputable def mixedOldMap : (start.{u} i).toSSet ⟶ Y where
  app := mixedSlot U V
  naturality a b f := by
    ext p
    let q := (start.{u} i).toSSet.map f p
    change mixedSlot U V b q=Y.map f (mixedSlot U V a p)
    rcases start_cases p with proper|⟨t,ht⟩
    · obtain ⟨h,heq⟩ := hornLabel_map f p.val proper
      change (SSet.horn.{u} (d+1) i).toSSet.map f (hornLabel p.val proper)=hornLabel q.val h at heq
      rw [mixedSlot_horn U V a p proper,mixedSlot_horn U V b q h,←heq]
      have eq := ConcreteCategory.congr_hom (U.naturality f) (hornLabel p.val proper)
      change U.app b ((SSet.horn.{u} (d+1) i).toSSet.map f (hornLabel p.val proper)) =
          prismMap f.unop ≫ U.app a (hornLabel p.val proper) at eq
      rw [eq]
      exact ConcreteCategory.congr_hom ((U.app a (hornLabel p.val proper)).naturality f)
        (prismPoint a.unop (time (a:=a.unop) (b:=mk (d+1)) p.val))
    · have hq : fixedTime q.val t := fun k => ht (f.unop.toOrderHom k)
      rw [mixedSlot_time U V overlap a p t ht,mixedSlot_time U V overlap b q t hq]
      exact ConcreteCategory.congr_hom ((V t).naturality f) (projectedLabel p.val)

end SSet.OrdinaryKanMappingPath
