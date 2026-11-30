module

public import Mathlib
public import AutomaticCoherence.OrdinaryKanPathBoundaryPrism

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

variable {Y : SSet.{u}} {n : Nat}

def zeroIntoOld (n : Nat) : Δ[n] ⟶ (layer.{u} n (n+1)).toSSet where
  app a := ↾fun x => ⟨(zeroPrism n).app a x,(layer_first _).mpr (Or.inr (fun _ => rfl))⟩
  naturality _ _ _ := rfl

theorem zeroIntoOld_eval (U : (SSet.boundary.{u} n).toSSet ⟶ pathObject Y)
    (V : Δ[n] ⟶ Y) (overlap : U ≫ eval Y 0 = (SSet.boundary.{u} n).ι ≫ V) :
    zeroIntoOld n ≫ oldPrismMap U V overlap=V := by
  apply NatTrans.ext
  funext a
  ext x
  change oldSlot U V a ((zeroIntoOld n).app a x)=V.app a x
  rw [oldSlot_bottom U V _ _ (fun _ => rfl)]
  apply congrArg (V.app a)
  apply stdSimplex.objEquiv.injective
  unfold projectedLabel
  rw [Equiv.apply_symm_apply]
  apply Hom.ext
  apply OrderHom.ext
  funext i
  rfl

def properIntoOld {a : SimplexCategoryᵒᵖ} (x : (SSet.boundary.{u} n).toSSet.obj a) :
    Prism.{u} a.unop ⟶ (layer.{u} n (n+1)).toSSet where
  app b := ↾fun p => ⟨(prismMap (stdSimplex.objEquiv x.val)).app b p,by
    apply (layer_first _).mpr
    left
    have non : ¬Function.Surjective (stdSimplex.objEquiv x.val).toOrderHom := x.property
    unfold Function.Surjective at non
    push_neg at non
    obtain ⟨j,hj⟩ := non
    exact ⟨j,fun k => hj (p.down k).1⟩⟩
  naturality _ _ _ := rfl

theorem properIntoOld_eval (U : (SSet.boundary.{u} n).toSSet ⟶ pathObject Y)
    (V : Δ[n] ⟶ Y) (overlap : U ≫ eval Y 0 = (SSet.boundary.{u} n).ι ≫ V)
    (a : SimplexCategoryᵒᵖ) (x : (SSet.boundary.{u} n).toSSet.obj a) :
    properIntoOld x ≫ oldPrismMap U V overlap=U.app a x := by
  apply NatTrans.ext
  funext b
  ext p
  let q := (properIntoOld x).app b p
  let f := projection (a:=b.unop) (b:=a.unop) p
  have hp : isProper q.val := by
    intro surj
    have original : ¬Function.Surjective (stdSimplex.objEquiv x.val).toOrderHom := x.property
    exact original (fun v => let ⟨j,hj⟩ := surj v; ⟨(p.down j).1,hj⟩)
  have pred : (SSet.boundary.{u} n).toSSet.map f.op x=markedLabel q.val hp := by
    apply Subtype.ext
    change stdSimplex.objEquiv.symm (f ≫ stdSimplex.objEquiv x.val) =
      stdSimplex.objEquiv.symm (projection (a:=b.unop) (b:=mk n) q.val)
    rfl
  have eq := ConcreteCategory.congr_hom (U.naturality f.op) x
  change U.app b ((SSet.boundary.{u} n).toSSet.map f.op x)=prismMap f ≫ U.app a x at eq
  change oldSlot U V b q=(U.app a x).app b p
  rw [oldSlot_proper U V overlap b q hp,←pred,eq]
  rfl

/-- The ordinary path object's time-zero evaluation has the actual
right lifting property against all ordinary standard boundary
inclusions, for every Kan target. This gives the q₀ leg of the
mapping-path argument without assuming a simplicial model structure. -/
theorem eval_zero_boundary_lifts (Y : SSet.{u}) [SSet.KanComplex Y] (n : Nat) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (eval Y 0) := by
  constructor
  intro U V sq
  obtain ⟨G,g⟩ := (finitePrism_filtration.{u} n).extend_map (oldPrismMap U V sq.w)
  let incl : Prism.{u} (mk n) ⟶ (⊤ : (Prism.{u} (mk n)).Subcomplex).toSSet :=
    { app := fun _ => ↾fun p => ⟨p,trivial⟩, naturality := fun _ _ _ => rfl }
  let full := incl ≫ G
  refine ⟨⟨mapOfCell Y n full,?_,?_⟩⟩
  · apply NatTrans.ext
    funext a
    ext x
    change prismMap (stdSimplex.objEquiv x.val) ≫ full = U.app a x
    have fact : prismMap (stdSimplex.objEquiv x.val) ≫ incl =
        properIntoOld x ≫ inclusionOfLE (finitePrism_filtration.{u} n).le := rfl
    unfold full
    rw [←Category.assoc,fact,Category.assoc,g,properIntoOld_eval U V sq.w a x]
  · rw [cell_eval_zero]
    have fact : zeroPrism n ≫ incl = zeroIntoOld n ≫ inclusionOfLE (finitePrism_filtration.{u} n).le := rfl
    unfold full
    rw [←Category.assoc,fact,Category.assoc,g,zeroIntoOld_eval U V sq.w]

end SSet.OrdinaryKanMappingPath
