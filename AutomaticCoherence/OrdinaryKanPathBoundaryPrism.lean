module

public import Mathlib
public import AutomaticCoherence.OrdinaryKanMappingPath

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

variable {Y : SSet.{u}} {n : Nat}

def projectedLabel {a : SimplexCategoryᵒᵖ} (p : (Prism.{u} (mk n)).obj a) :
    (Δ[n] : SSet.{u}).obj a := stdSimplex.objEquiv.symm (projection p)

def isProper {a : SimplexCategoryᵒᵖ} (p : (Prism.{u} (mk n)).obj a) : Prop :=
  ¬ Function.Surjective (projection p).toOrderHom

def bottomOnly {a : SimplexCategoryᵒᵖ} (p : (Prism.{u} (mk n)).obj a) : Prop :=
  ∀ i, (p.down i).2=0

def markedLabel {a : SimplexCategoryᵒᵖ} (p : (Prism.{u} (mk n)).obj a) (h : isProper p) :
    (SSet.boundary.{u} n).toSSet.obj a :=
  ⟨projectedLabel p,by
    change ¬Function.Surjective (stdSimplex.objEquiv (projectedLabel p)).toOrderHom
    rw [projectedLabel,Equiv.apply_symm_apply]
    exact h⟩

theorem oldCases {a : SimplexCategoryᵒᵖ} (p : (layer.{u} n (n+1)).toSSet.obj a) :
    isProper p.val ∨ bottomOnly p.val := by
  rcases (layer_first p.val).mp p.property with ⟨j,hj⟩|h
  · exact Or.inl (fun e => let ⟨k,h⟩ := e j; hj k h)
  · exact Or.inr h

variable (U : (SSet.boundary.{u} n).toSSet ⟶ pathObject Y) (V : Δ[n] ⟶ Y)
  (overlap : U ≫ eval Y 0 = (SSet.boundary.{u} n).ι ≫ V)

private theorem oldProper (a : SimplexCategoryᵒᵖ) (p : (layer.{u} n (n+1)).toSSet.obj a)
    (h : ¬bottomOnly p.val) : isProper p.val := (oldCases p).resolve_right h

noncomputable def oldSlot (a : SimplexCategoryᵒᵖ) (p : (layer.{u} n (n+1)).toSSet.obj a) : Y.obj a := by
  classical
  exact if h : bottomOnly p.val then V.app a (projectedLabel p.val) else
    (U.app a (markedLabel p.val (oldProper a p h))).app a (prismPoint a.unop (time (a:=a.unop) (b:=mk n) p.val))

theorem oldSlot_bottom (a : SimplexCategoryᵒᵖ) (p : (layer.{u} n (n+1)).toSSet.obj a)
    (h : bottomOnly p.val) :
    oldSlot U V a p = V.app a (projectedLabel p.val) := by simp [oldSlot,h]

include overlap in
theorem oldSlot_proper (a : SimplexCategoryᵒᵖ) (p : (layer.{u} n (n+1)).toSSet.obj a)
    (h : isProper p.val) :
    oldSlot U V a p =
      (U.app a (markedLabel p.val h)).app a (prismPoint a.unop (time (a:=a.unop) (b:=mk n) p.val)) := by
  classical
  by_cases bot : bottomOnly p.val
  · rw [oldSlot_bottom U V a p bot]
    have times : time (a:=a.unop) (b:=mk n) p.val=timeConstant a.unop 0 := by
      apply OrderHom.ext
      funext i
      exact bot i
    rw [times]
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app overlap a) (markedLabel p.val h)
    exact eq.symm
  · simp [oldSlot,bot]

private theorem markedLabel_map {a b : SimplexCategoryᵒᵖ} (f : a⟶b)
    (p : (Prism.{u} (mk n)).obj a) (hp : isProper p) :
    ∃ h : isProper ((Prism.{u} (mk n)).map f p),
      (SSet.boundary.{u} n).toSSet.map f (markedLabel p hp)=
        markedLabel ((Prism.{u} (mk n)).map f p) h := by
  have hh : isProper ((Prism.{u} (mk n)).map f p) := by
    change ¬Function.Surjective ((projection p).toOrderHom.comp f.unop.toOrderHom)
    intro h
    exact hp (fun x => let ⟨j,hj⟩ := h x; ⟨f.unop.toOrderHom j,hj⟩)
  refine ⟨hh,?_⟩
  apply Subtype.ext
  rfl

/-- Glue a prescribed natural boundary family of prisms with the
literal time-zero simplex, using its endpoint agreement. -/
noncomputable def oldPrismMap : (layer.{u} n (n+1)).toSSet ⟶ Y where
  app := oldSlot U V
  naturality a b f := by
    ext p
    let q := (layer.{u} n (n+1)).toSSet.map f p
    change oldSlot U V b q=Y.map f (oldSlot U V a p)
    rcases oldCases p with proper|bot
    · obtain ⟨h,hmark⟩ := markedLabel_map f p.val proper
      change (SSet.boundary.{u} n).toSSet.map f (markedLabel p.val proper)=markedLabel q.val h at hmark
      rw [oldSlot_proper U V overlap a p proper,oldSlot_proper U V overlap b q h,←hmark]
      have eq := ConcreteCategory.congr_hom (U.naturality f) (markedLabel p.val proper)
      change U.app b ((SSet.boundary.{u} n).toSSet.map f (markedLabel p.val proper)) =
        prismMap f.unop ≫ U.app a (markedLabel p.val proper) at eq
      rw [eq]
      have ev := ConcreteCategory.congr_hom ((U.app a (markedLabel p.val proper)).naturality f)
        (prismPoint a.unop (time (a:=a.unop) (b:=mk n) p.val))
      exact ev
    · have h : bottomOnly q.val := fun i => bot (f.unop.toOrderHom i)
      rw [oldSlot_bottom U V a p bot,oldSlot_bottom U V b q h]
      exact ConcreteCategory.congr_hom (V.naturality f) (projectedLabel p.val)

end SSet.OrdinaryKanMappingPath
