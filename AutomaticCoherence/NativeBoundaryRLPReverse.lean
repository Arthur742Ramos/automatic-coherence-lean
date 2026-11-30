module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.NativeOrdinaryMap

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory

private def idLabel (n : Nat) : (Δ[n] : SSet.{0}).obj (op (SimplexCategory.mk n)) := SSet.stdSimplex.objEquiv.symm (𝟙 _)

private theorem opp_label (n : Nat) {a : SimplexCategory} (f : a⟶SimplexCategory.mk n) :
    (Δ[n] : SSet.{0}).map f.op (idLabel n)=SSet.stdSimplex.objEquiv.symm f := by
  apply SSet.stdSimplex.objEquiv.injective
  change SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (f≫𝟙 _))=_
  rw [Category.comp_id]

private theorem eq_on_characteristic {X : SSet.{0}} {n : Nat} {F G : Δ[n]⟶X}
    (h : F.app _ (idLabel n)=G.app _ (idLabel n)) : F=G := by
  apply NatTrans.ext; funext a x
  let f := SSet.stdSimplex.objEquiv x
  have e : (Δ[n] : SSet.{0}).map f.op (idLabel n)=x := by
    rw [opp_label,Equiv.symm_apply_apply]
  have f' := ConcreteCategory.congr_hom (F.naturality f.op) (idLabel n)
  have g' := ConcreteCategory.congr_hom (G.naturality f.op) (idLabel n)
  change F.app a ((Δ[n] : SSet.{0}).map f.op (idLabel n))=X.map f.op (F.app _ (idLabel n)) at f'
  change G.app a ((Δ[n] : SSet.{0}).map f.op (idLabel n))=X.map f.op (G.app _ (idLabel n)) at g'
  rw [e,h] at f'
  rw [e] at g'
  exact f'.trans g'.symm

private def fromLabel {Y : SSet.{0}} {n : Nat} (y : Y.obj (op (SimplexCategory.mk n))) : Δ[n]⟶Y where
  app _ := ↾fun x => Y.map (SSet.stdSimplex.objEquiv x).op y
  naturality a b f := by
    ext x
    change Y.map (f.unop≫SSet.stdSimplex.objEquiv x).op y=Y.map f (Y.map _ y)
    rw [op_comp,FunctorToTypes.map_comp_apply]; rfl

private theorem fromLabel_at {Y : SSet.{0}} {n : Nat} (y : Y.obj (op (SimplexCategory.mk n))) :
    (fromLabel y).app _ (idLabel n)=y := by
  change Y.map (SSet.stdSimplex.objEquiv (idLabel n)).op y=y
  unfold idLabel
  rw [Equiv.apply_symm_apply,op_id,FunctorToTypes.map_id_apply]

private theorem facet_id_characteristic {n : Nat} (i : Fin (n+2)) :
    ((Δ[n+1] : SSet.{0}).map (δ i).op (idLabel (n+1)))=
    (SSet.OrdinaryBoundaryData.facetID.{0} i).val := opp_label (n+1) (δ i)

private theorem facet_overlap_id {n : Nat} {i j : Fin (n+3)}
    (ij : i < j) :
    (∂Δ[n+2]).toSSet.map (δ (⟨i.val,by have := j.isLt; change i.val < j.val at ij; omega⟩ :
      Fin (n+2))).op (SSet.OrdinaryBoundaryData.facetID.{0} j)=
    (∂Δ[n+2]).toSSet.map (δ (⟨j.val-1,by have := j.isLt; omega⟩ :
      Fin (n+2))).op (SSet.OrdinaryBoundaryData.facetID.{0} i) := by
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  let a : Fin (n+2) := ⟨i.val,by have := j.isLt; have e : i.val < j.val := ij; omega⟩
  let b : Fin (n+2) := ⟨j.val-1,by have := j.isLt; omega⟩
  change SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (δ a≫δ j))=
    SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (δ b≫δ i))
  have ha : a.castSucc=i := rfl
  have hb : b.succ=j := Fin.ext (by change j.val-1+1=j.val; have e : i.val < j.val := ij; omega)
  have ab : a ≤ b := by change i.val ≤ j.val-1; have e : i.val < j.val := ij; omega
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,←ha,←hb,δ_comp_δ ab]

private theorem boundary_maps_ext {X : SSet.{0}} {n : Nat} {F G : (∂Δ[n+1]).toSSet⟶X}
    (h : ∀ i, F.app _ (SSet.OrdinaryBoundaryData.facetID.{0} i)=
      G.app _ (SSet.OrdinaryBoundaryData.facetID.{0} i)) : F=G := by
  apply NatTrans.ext; funext a x
  obtain ⟨i,f,ef⟩ := SSet.boundary_has_facet x
  let z := SSet.OrdinaryBoundaryData.facetID.{0} i
  have eq : (∂Δ[n+1]).toSSet.map f.op z=x := by
    apply Subtype.ext
    change SSet.stdSimplex.objEquiv.{0}.symm (f≫δ i)=x.val
    rw [ef,Equiv.symm_apply_apply]
  have ff := ConcreteCategory.congr_hom (F.naturality f.op) z
  have gg := ConcreteCategory.congr_hom (G.naturality f.op) z
  change F.app a ((∂Δ[n+1]).toSSet.map f.op z)=X.map f.op (F.app _ z) at ff
  change G.app a ((∂Δ[n+1]).toSSet.map f.op z)=X.map f.op (G.app _ z) at gg
  rw [eq,show F.app _ z=G.app _ z from h i] at ff
  rw [eq] at gg
  exact ff.trans gg.symm

/-- Exact converse: native facet extension implies literal Mathlib
boundary RLP for the actual ordinary presentation of the same map. -/
theorem NativeSimplicialMap.ordinary_rlp_of_boundaryLifts {S T : SimplicialSet}
    (p : NativeSimplicialMap S T) (h : NativeBoundary.Lifts p) (n : Nat) :
    HasLiftingProperty (SSet.boundary n).ι p.ordinary := by
  constructor
  intro U V sq
  let y := T.ordinaryDegree n (V.app _ (idLabel n))
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := h.vertex y
    let x' := (S.ordinaryDegree 0).symm x
    let F := fromLabel x'
    refine ⟨⟨F,?_,?_⟩⟩
    · apply NatTrans.ext; funext a z
      have absent := z.property
      apply False.elim
      apply absent
      intro i
      refine ⟨0,?_⟩
      apply Fin.ext
      have v := (SSet.stdSimplex.objEquiv z.val).toOrderHom 0 |>.isLt
      change ((SSet.stdSimplex.objEquiv z.val).toOrderHom 0).val < 1 at v
      have w := i.isLt
      change ((SSet.stdSimplex.objEquiv z.val).toOrderHom 0).val=i.val
      omega
    · apply eq_on_characteristic
      change p.ordinary.app _ (F.app _ (idLabel 0))=V.app _ (idLabel 0)
      rw [fromLabel_at]
      apply (T.ordinaryDegree 0).injective
      rw [p.ordinary_degree,Equiv.apply_symm_apply,hx]
  | succ n =>
    let B : NativeBoundary S n :=
      { facet := fun i => S.ordinaryDegree n (U.app _ (SSet.OrdinaryBoundaryData.facetID.{0} i))
        compatible := by
          cases n with
          | zero => exact True.intro
          | succ m =>
            intro i j ij
            let a : Fin (m+2) := ⟨i.val,by have := j.isLt; change i.val < j.val at ij; omega⟩
            let b : Fin (m+2) := ⟨j.val-1,by have := j.isLt; omega⟩
            change S.face m a.val (S.ordinaryDegree (m+1) (U.app _ _))=
              S.face m b.val (S.ordinaryDegree (m+1) (U.app _ _))
            rw [←S.ordinary_face m a,←S.ordinary_face m b]
            apply congrArg (S.ordinaryDegree m)
            let zi := SSet.OrdinaryBoundaryData.facetID.{0} i
            let zj := SSet.OrdinaryBoundaryData.facetID.{0} j
            have ff := ConcreteCategory.congr_hom (U.naturality (δ a).op) zj
            have gg := ConcreteCategory.congr_hom (U.naturality (δ b).op) zi
            change U.app _ ((∂Δ[m+2]).toSSet.map (δ a).op zj)=S.ordinary.map (δ a).op (U.app _ zj) at ff
            change U.app _ ((∂Δ[m+2]).toSSet.map (δ b).op zi)=S.ordinary.map (δ b).op (U.app _ zi) at gg
            rw [facet_overlap_id ij] at ff
            exact ff.symm.trans gg }
    have agree (i : Fin (n+2)) : p.simplex n (B.facet i)=T.face n i.val y := by
      change p.simplex n (S.ordinaryDegree n (U.app _ (SSet.OrdinaryBoundaryData.facetID.{0} i)))=_
      rw [← p.ordinary_degree,←T.ordinary_face n i]
      apply congrArg (T.ordinaryDegree n)
      have hc := ConcreteCategory.congr_hom (V.naturality (δ i).op) (idLabel (n+1))
      change V.app _ ((Δ[n+1] : SSet.{0}).map (δ i).op (idLabel (n+1)))=
        T.ordinary.map (δ i).op (V.app _ (idLabel (n+1))) at hc
      erw [facet_id_characteristic] at hc
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op (SimplexCategory.mk n)))
        (SSet.OrdinaryBoundaryData.facetID.{0} i)).trans hc
    obtain ⟨x,faces,hx⟩ := h.simplex n B y agree
    let x' := (S.ordinaryDegree (n+1)).symm x
    let F := fromLabel x'
    refine ⟨⟨F,?_,?_⟩⟩
    · apply boundary_maps_ext
      intro i
      apply (S.ordinaryDegree n).injective
      change S.ordinaryDegree n (S.ordinary.map
        (SSet.stdSimplex.objEquiv (SSet.OrdinaryBoundaryData.facetID.{0} i).val).op x')=B.facet i
      have e : SSet.stdSimplex.objEquiv (SSet.OrdinaryBoundaryData.facetID.{0} i).val=δ i :=
        Equiv.apply_symm_apply _ _
      rw [e,S.ordinary_face,Equiv.apply_symm_apply]
      exact faces i
    · apply eq_on_characteristic
      change p.ordinary.app _ (F.app _ (idLabel (n+1)))=V.app _ (idLabel (n+1))
      rw [fromLabel_at]
      apply (T.ordinaryDegree (n+1)).injective
      rw [p.ordinary_degree,Equiv.apply_symm_apply,hx]

end HigherLambdaModel.Lambda.ExtensionalKan
