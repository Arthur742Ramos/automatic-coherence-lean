module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.OrdinaryBoundaryFacets

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet
open SimplexCategory
universe u

/-- Actual compatible ordinary facet data in native ordinal notation. -/
structure OrdinaryBoundaryData (Y : SSet.{u}) (n : Nat) where
  facet : Fin (n+2) → Y.obj (op (SimplexCategory.mk n))
  compatible : match n with
    | 0 => True
    | m+1 => ∀ (i j : Fin (m+3)), i < j → ∀ (i' j' : Fin (m+2)),
      i'.val=i.val → j'.val=j.val-1 →
      Y.map (δ i').op (facet j)=Y.map (δ j').op (facet i)

namespace OrdinaryBoundaryData
variable {Y : SSet.{u}} {n : Nat} (B : OrdinaryBoundaryData Y n)

theorem facet_values_agree {a : SimplexCategory} {i j : Fin (n+2)} {g h : a⟶SimplexCategory.mk n}
    (E : g≫δ i=h≫δ j) : Y.map g.op (B.facet i)=Y.map h.op (B.facet j) := by
  suffices ord : ∀ (i j : Fin (n+2)), i < j → ∀ (g h : a⟶SimplexCategory.mk n),
      g≫δ i=h≫δ j → Y.map g.op (B.facet i)=Y.map h.op (B.facet j) by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ord i j lt g h E
    · subst j
      rw [ordinalFactor_unique E]
    · exact (ord j i gt h g E.symm).symm
  intro i j lt g h E
  cases n with
  | zero =>
    have at0 (f : a⟶SimplexCategory.mk 0) : f.toOrderHom 0=0 := by
      apply Fin.ext
      have I := (f.toOrderHom 0).isLt
      change (f.toOrderHom 0).val=0
      change (f.toOrderHom 0).val<1 at I
      omega
    have e : i.succAbove 0=j.succAbove 0 := by
      have w := congrArg (fun f : a⟶SimplexCategory.mk 1 => f.toOrderHom 0) E
      change i.succAbove (g.toOrderHom 0)=j.succAbove (h.toOrderHom 0) at w
      rwa [at0,at0] at w
    have i0 : i=0 := Fin.ext (by change i.val=0; have I := i.isLt; have J := j.isLt; change i.val < j.val at lt; omega)
    have j1 : j=1 := Fin.ext (by change j.val=1; have I := i.isLt; have J := j.isLt; change i.val < j.val at lt; omega)
    rw [i0,j1] at e
    exact False.elim ((show (0 : Fin 2).succAbove (0 : Fin 1) ≠ (1 : Fin 2).succAbove (0 : Fin 1) by decide) e)
  | succ m =>
    obtain ⟨i',j',hi,hj,k,kh,kg⟩ := ordinalFacet_overlap lt E
    rw [←kg,←kh,op_comp,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]
    exact congrArg (Y.map k.op) (B.compatible i j lt i' j' hi hj).symm

private noncomputable def glueApp (a : SimplexCategoryᵒᵖ) (x : (SSet.boundary.{u} (n+1)).toSSet.obj a) :
    Y.obj a :=
  let data := boundary_has_facet x
  Y.map data.choose_spec.choose.op (B.facet data.choose)

theorem glueApp_eq {a : SimplexCategoryᵒᵖ} (x : (SSet.boundary.{u} (n+1)).toSSet.obj a)
    (i : Fin (n+2)) (g : a.unop⟶SimplexCategory.mk n) (e : g≫δ i=stdSimplex.objEquiv x.val) :
    B.glueApp a x=Y.map g.op (B.facet i) :=
  B.facet_values_agree ((boundary_has_facet x).choose_spec.choose_spec.trans e.symm)

/-- All compatible facet data glue to a literal simplicial map out of
the actual standard boundary, in every simplex degree. -/
noncomputable def glueMap : (SSet.boundary.{u} (n+1)).toSSet⟶Y where
  app a := ↾B.glueApp a
  naturality a b f := by
    ext x
    obtain ⟨i,g,e⟩ := boundary_has_facet x
    let y := (SSet.boundary.{u} (n+1)).toSSet.map f x
    have e' : (f.unop≫g)≫δ i=stdSimplex.objEquiv y.val := by
      rw [Category.assoc,e]
      rfl
    change B.glueApp b y=Y.map f (B.glueApp a x)
    rw [B.glueApp_eq y i (f.unop≫g) e', B.glueApp_eq x i g e,op_comp,FunctorToTypes.map_comp_apply]
    rfl

def facetID (i : Fin (n+2)) : (SSet.boundary.{u} (n+1)).toSSet.obj (op (SimplexCategory.mk n)) :=
  ⟨stdSimplex.objEquiv.symm (δ i),by
    change ¬Function.Surjective (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (δ i))).toOrderHom
    rw [Equiv.apply_symm_apply]
    intro surj
    obtain ⟨k,h⟩ := surj i
    exact Fin.succAbove_ne i k h⟩

theorem glueMap_facetID (i : Fin (n+2)) :
    B.glueMap.app _ (facetID i)=B.facet i := by
  change B.glueApp _ (facetID i)=B.facet i
  rw [B.glueApp_eq (facetID i) i (𝟙 _) (by
    change 𝟙 _≫δ i=stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (δ i))
    rw [Equiv.apply_symm_apply,Category.id_comp]),op_id,FunctorToTypes.map_id_apply]

/-- Translate genuine ordinary boundary RLP into the exact finite
face-extension problem needed for endpoint pinching. -/
theorem face_lift {U V : SSet.{u}} (p : U⟶V) {n : Nat} (B : OrdinaryBoundaryData U n)
    [HasLiftingProperty (SSet.boundary.{u} (n+1)).ι p]
    (y : V.obj (op (SimplexCategory.mk (n+1))))
    (agreement : ∀ i, p.app _ (B.facet i)=V.map (δ i).op y) :
    ∃ x : U.obj (op (SimplexCategory.mk (n+1))), p.app _ x=y ∧ ∀ i, U.map (δ i).op x=B.facet i := by
  let yMap : Δ[n+1]⟶V :=
    { app := fun a => ↾fun x => V.map (stdSimplex.objEquiv x).op y
      naturality := by
        intro a b f; ext x
        change V.map (f.unop≫stdSimplex.objEquiv x).op y=V.map f (V.map _ y)
        rw [op_comp,FunctorToTypes.map_comp_apply]; rfl }
  have square : CommSq B.glueMap (SSet.boundary.{u} (n+1)).ι p yMap := ⟨by
    apply NatTrans.ext; funext a x
    obtain ⟨i,g,e⟩ := boundary_has_facet x
    change p.app a (B.glueApp a x)=V.map (stdSimplex.objEquiv x.val).op y
    rw [B.glueApp_eq x i g e,←e,op_comp,FunctorToTypes.map_comp_apply]
    have pe := ConcreteCategory.congr_hom (p.naturality g.op) (B.facet i)
    change p.app a (U.map g.op (B.facet i))=V.map g.op (p.app _ (B.facet i)) at pe
    rw [pe,agreement]⟩
  let I := stdSimplex.objEquiv.{u}.symm (𝟙 (SimplexCategory.mk (n+1)))
  let x := square.lift.app _ I
  refine ⟨x,?_,fun i => ?_⟩
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app square.fac_right (op (SimplexCategory.mk (n+1)))) I
    change p.app _ x=V.map (stdSimplex.objEquiv I).op y at e
    have e0 : stdSimplex.objEquiv I=𝟙 (SimplexCategory.mk (n+1)) := Equiv.apply_symm_apply _ _
    rw [e0] at e
    exact e.trans (ConcreteCategory.congr_hom (V.map_id (op (SimplexCategory.mk (n+1)))) y)
  · have e := ConcreteCategory.congr_hom (square.lift.naturality (δ i).op) I
    change square.lift.app _ ((Δ[n+1] : SSet.{u}).map (δ i).op I)=U.map (δ i).op x at e
    have e0 : (Δ[n+1] : SSet.{u}).map (δ i).op I=(facetID.{u} i).val := by
      apply stdSimplex.objEquiv.injective
      change stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (δ i≫𝟙 _))=
        stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (δ i))
      rw [Category.comp_id]
    rw [e0] at e
    have hh := ConcreteCategory.congr_hom (NatTrans.congr_app square.fac_left (op (SimplexCategory.mk n))) (facetID i)
    change square.lift.app _ (facetID i).val=B.glueMap.app _ (facetID i) at hh
    rw [B.glueMap_facetID] at hh
    exact e.symm.trans hh

end OrdinaryBoundaryData
end SSet
