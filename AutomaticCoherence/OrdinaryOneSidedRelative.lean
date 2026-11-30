module

public import Mathlib
public import AutomaticCoherence.OrdinaryVerticalBoundary

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

def cellOfMap {Y : SSet.{u}} {n : Nat} (W : Δ[n] ⟶ pathObject Y) : Prism.{u} (mk n) ⟶ Y :=
  W.app (op (mk n)) (stdSimplex.objEquiv.symm (𝟙 (mk n)))

theorem mapOfCell_cellOfMap {Y : SSet.{u}} {n : Nat} (W : Δ[n] ⟶ pathObject Y) :
    mapOfCell Y n (cellOfMap W)=W := by
  apply NatTrans.ext
  funext a
  ext x
  let k := stdSimplex.objEquiv x
  have wk := ConcreteCategory.congr_hom (W.naturality k.op) (stdSimplex.objEquiv.symm (𝟙 (mk n)))
  change W.app a ((Δ[n] : SSet.{u}).map k.op (stdSimplex.objEquiv.symm (𝟙 (mk n)))) =
    prismMap k≫W.app (op (mk n)) (stdSimplex.objEquiv.symm (𝟙 (mk n))) at wk
  have id : (Δ[n] : SSet.{u}).map k.op (stdSimplex.objEquiv.symm (𝟙 (mk n))) = x := by
    apply stdSimplex.objEquiv.injective
    change stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (k≫𝟙 _))= k
    rw [Equiv.apply_symm_apply,Category.comp_id]
  rw [id] at wk
  exact wk.symm

theorem mapOfCell_postcomp {K L : SSet.{u}} (p : K ⟶ L) (n : Nat) (G : Prism.{u} (mk n) ⟶ K) :
    mapOfCell K n G≫pathObjectMap p=mapOfCell L n (G≫p) := by
  apply NatTrans.ext
  funext a
  ext x
  change (prismMap (stdSimplex.objEquiv x)≫G)≫p=_
  exact Category.assoc _ _ _

/-- Genuine ordinary relative homotopy extension for every standard
simplex: the old spatial boundary and start are fixed, and the
entire prescribed base homotopy is retained. -/
theorem extend_path_on_boundary_over {K L : SSet.{u}} (p : K ⟶ L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (n : Nat) (U : (SSet.boundary.{u} n).toSSet ⟶ pathObject K)
    (V : Δ[n] ⟶ K) (W : Δ[n] ⟶ pathObject L)
    (compat : U≫eval K 0=(SSet.boundary.{u} n).ι≫V)
    (old_over : U≫pathObjectMap p=(SSet.boundary.{u} n).ι≫W)
    (start_over : V≫p=W≫eval L 0) :
    ∃ F : Δ[n] ⟶ pathObject K, (SSet.boundary.{u} n).ι≫F=U ∧ F≫eval K 0=V ∧ F≫pathObjectMap p=W := by
  let R := finitePrism_filtration.{u} n
  let incl : Prism.{u} (mk n) ⟶ (⊤ : (Prism.{u} (mk n)).Subcomplex).toSSet :=
    { app := fun _ => ↾fun p => ⟨p,trivial⟩, naturality := fun _ _ _ => rfl }
  let drop : (⊤ : (Prism.{u} (mk n)).Subcomplex).toSSet ⟶ Prism.{u} (mk n) :=
    { app := fun _ => ↾fun p => p.val, naturality := fun _ _ _ => rfl }
  let G := cellOfMap W
  have eqW : mapOfCell L n G=W := mapOfCell_cellOfMap W
  have incl_drop : incl≫drop=𝟙 _ := rfl
  let vTop := drop≫G
  have comm : CommSq (oldPrismMap U V compat) (inclusionOfLE R.le) p vTop := ⟨by
    apply NatTrans.ext
    funext a
    ext q
    change p.app a (oldSlot U V a q)=G.app a q.val
    rcases oldCases q with proper|bot
    · rw [oldSlot_proper U V compat _ _ proper]
      let z := markedLabel q.val proper
      let t := prismPoint a.unop (time (a:=a.unop) (b:=mk n) q.val)
      have base := ConcreteCategory.congr_hom (NatTrans.congr_app old_over a) z
      change U.app a z≫p=W.app a (projectedLabel q.val) at base
      rw [←eqW] at base
      have ev := ConcreteCategory.congr_hom (NatTrans.congr_app base a) t
      exact ev
    · rw [oldSlot_bottom U V _ _ bot]
      rw [←eqW,cell_eval_zero] at start_over
      have ev := ConcreteCategory.congr_hom (NatTrans.congr_app start_over a) (projectedLabel q.val)
      change p.app a (V.app a (projectedLabel q.val)) =
        G.app a ((zeroPrism n).app a (projectedLabel q.val)) at ev
      have qp : (zeroPrism n).app a (projectedLabel q.val)=q.val := by
        apply ULift.ext
        apply OrderHom.ext
        funext k
        apply Prod.ext
        · change ((stdSimplex.objEquiv (projectedLabel q.val)).toOrderHom k)=(q.val.down k).1
          rw [projectedLabel,Equiv.apply_symm_apply]
          rfl
        · exact (bot k).symm
      exact ev.trans (congrArg (G.app a) qp)⟩
  letI := R.rlp p horns
  let fill := comm.lift
  let F := mapOfCell K n (incl≫fill)
  refine ⟨F,?_,?_,?_⟩
  · apply NatTrans.ext
    funext a
    ext x
    change prismMap (stdSimplex.objEquiv x.val)≫(incl≫fill)=U.app a x
    have fact : prismMap (stdSimplex.objEquiv x.val)≫incl=
        properIntoOld x≫inclusionOfLE R.le := rfl
    rw [← Category.assoc,fact,Category.assoc,comm.fac_left,properIntoOld_eval U V compat a x]
  · unfold F
    rw [cell_eval_zero]
    have fact : zeroPrism n≫incl=zeroIntoOld n≫inclusionOfLE R.le := rfl
    rw [←Category.assoc,fact,Category.assoc,comm.fac_left,zeroIntoOld_eval U V compat]
  · have eq : (incl≫fill)≫p=G := by
      rw [Category.assoc,comm.fac_right]
      change incl≫drop≫G=G
      rw [←Category.assoc,incl_drop,Category.id_comp]
    unfold F
    rw [mapOfCell_postcomp,eq,eqW]

end SSet.OrdinaryKanMappingPath
