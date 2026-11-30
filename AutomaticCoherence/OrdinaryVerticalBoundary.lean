module

public import Mathlib
public import AutomaticCoherence.OrdinaryMixedPrismRelative

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

def pathObjectMap {K L : SSet.{u}} (p : K ⟶ L) : pathObject K ⟶ pathObject L where
  app _ := ↾fun H => H≫p
  naturality a b f := by
    ext H
    change (prismMap f.unop≫H)≫p=prismMap f.unop≫(H≫p)
    exact Category.assoc _ _ _

def spatialProjection (n : Nat) : Prism.{u} (mk n) ⟶ Δ[n] where
  app _ := projectedLabel
  naturality _ _ _ := rfl

private theorem spatialProjection_end_one (n : Nat) :
    (mapOfCell (Δ[n] : SSet.{u}) n (spatialProjection n)) ≫ eval _ 1=𝟙 _ := by
  apply NatTrans.ext
  funext a
  ext x
  change projectedLabel
    ((prismMap (stdSimplex.objEquiv x)).app a (prismPoint a.unop (timeConstant a.unop 1)))= x
  apply stdSimplex.objEquiv.injective
  unfold projectedLabel
  rw [Equiv.apply_symm_apply]
  apply Hom.ext
  apply OrderHom.ext
  funext k
  rfl

/-- For a horn-lifting map with a section and a vertical deformation toward
that section, solve every genuine ordinary boundary square. The deformation
is a map into the original native ordered path object, constant over the base. -/
theorem boundary_lifts_of_vertical_deformation {K L : SSet.{u}} (p : K ⟶ L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (s : L ⟶ K) (hs : s≫p=𝟙 L) (H : K ⟶ pathObject K)
    (h₀ : H≫eval K 0=p≫s) (h₁ : H≫eval K 1=𝟙 K)
    (over : H≫pathObjectMap p=p≫constantPath L) (n : Nat) :
    HasLiftingProperty (SSet.boundary.{u} n).ι p := by
  constructor
  intro u v square
  let U := u≫H
  let V := v≫s
  have compat : U≫eval K 0=(SSet.boundary.{u} n).ι≫V := by
    dsimp [U,V]
    rw [Category.assoc,h₀,←Category.assoc,square.w,Category.assoc]
  let R := finitePrism_filtration.{u} n
  let incl : Prism.{u} (mk n) ⟶ (⊤ : (Prism.{u} (mk n)).Subcomplex).toSSet :=
    { app := fun _ => ↾fun p => ⟨p,trivial⟩, naturality := fun _ _ _ => rfl }
  let vTop : (⊤ : (Prism.{u} (mk n)).Subcomplex).toSSet ⟶ L :=
    { app := fun a => ↾fun q => v.app a (projectedLabel q.val)
      naturality := fun _ _ f => funext fun q => ConcreteCategory.congr_hom (v.naturality f) (projectedLabel q.val) }
  have top : incl≫vTop=spatialProjection n≫v := rfl
  have comm : CommSq (oldPrismMap U V compat) (inclusionOfLE R.le) p vTop := ⟨by
    apply NatTrans.ext
    funext a
    ext q
    change p.app a (oldSlot U V a q)=v.app a (projectedLabel q.val)
    rcases oldCases q with proper|bot
    · rw [oldSlot_proper U V compat _ _ proper]
      let z := markedLabel q.val proper
      let t := prismPoint a.unop (time (a:=a.unop) (b:=mk n) q.val)
      have ge := ConcreteCategory.congr_hom (NatTrans.congr_app over a) (u.app a z)
      change (H.app a (u.app a z)≫p) =
        constantCell L a.unop (p.app a (u.app a z)) at ge
      have ev := ConcreteCategory.congr_hom (NatTrans.congr_app ge a) t
      change p.app a ((U.app a z).app a t) =
        L.map (projection (a:=a.unop) (b:=a.unop) t).op (p.app a (u.app a z)) at ev
      have id : projection (a:=a.unop) (b:=a.unop) t = 𝟙 a.unop := by
        apply Hom.ext; apply OrderHom.ext; funext k; rfl
      rw [id] at ev
      change p.app a ((U.app a z).app a t)=L.map (𝟙 a) (p.app a (u.app a z)) at ev
      have ee := ConcreteCategory.congr_hom (L.map_id a) (p.app a (u.app a z))
      exact ev.trans (ee.trans (ConcreteCategory.congr_hom (NatTrans.congr_app square.w a) z))
    · rw [oldSlot_bottom U V _ _ bot]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (show V≫p=v by
        dsimp [V]; rw [Category.assoc,hs,Category.comp_id]) a) (projectedLabel q.val)⟩
  letI := R.rlp p horns
  let fill := comm.lift
  let F := mapOfCell K n (incl≫fill)
  have first : (SSet.boundary.{u} n).ι≫F=U := by
    apply NatTrans.ext
    funext a
    ext x
    change prismMap (stdSimplex.objEquiv x.val)≫(incl≫fill)=U.app a x
    have fact : prismMap (stdSimplex.objEquiv x.val)≫incl=
        properIntoOld x≫inclusionOfLE R.le := rfl
    rw [← Category.assoc,fact,Category.assoc,comm.fac_left,properIntoOld_eval U V compat a x]
  let l := F≫eval K 1
  refine ⟨⟨l,?_,?_⟩⟩
  · dsimp [l]
    rw [←Category.assoc,first]
    dsimp [U]
    rw [Category.assoc,h₁,Category.comp_id]
  · have hl : F≫pathObjectMap p=mapOfCell L n (spatialProjection n≫v) := by
      unfold F
      have eq : (incl≫fill)≫p=spatialProjection n≫v := by
        rw [Category.assoc,comm.fac_right,top]
      apply NatTrans.ext
      funext a
      ext x
      change (prismMap (stdSimplex.objEquiv x)≫(incl≫fill))≫p=_
      rw [Category.assoc,eq]
      rfl
    have nat : eval K 1≫p=pathObjectMap p≫eval L 1 := rfl
    dsimp [l]
    rw [Category.assoc,nat,←Category.assoc,hl]
    have eq : mapOfCell L n (spatialProjection n≫v)=
        mapOfCell (Δ[n] : SSet.{u}) n (spatialProjection n)≫pathObjectMap v := by
      apply NatTrans.ext
      funext a
      ext x
      exact (Category.assoc _ _ _).symm
    rw [eq,Category.assoc,← show eval (Δ[n] : SSet.{u}) 1≫v=
      pathObjectMap v≫eval L 1 from rfl,←Category.assoc,spatialProjection_end_one,Category.id_comp]

end SSet.OrdinaryKanMappingPath
