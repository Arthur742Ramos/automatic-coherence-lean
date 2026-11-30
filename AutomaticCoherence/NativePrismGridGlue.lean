module

public import Mathlib
public import AutomaticCoherence.NativePrismGridFrame

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeOrdinaryPrism
universe u
variable {P : Type} [PartialOrder P] {B : Set P} {n : Nat}
variable {K : SSet.{u}} [SSet.KanComplex K]

private theorem fillExists (D : GridFrame B n) (f : (gridLayer.{u} B n).toSSet ⟶ K) :
    ∃ h : (⊤ : (orderedNerve.{u} (Fin (n+1)×Fin 2)).Subcomplex).toSSet ⟶ K,
      inclusionOfLE le_top ≫ h = localOldMap B D.ordinal ≫ f :=
  (finitePrism_filtration n).extend_map (localOldMap B D.ordinal ≫ f)

/-- One choice per literal projected source face, not per representative
simplex. Thus the same map is used on all of its degeneracies. -/
noncomputable def GridFrame.localFill (D : GridFrame B n) (f : (gridLayer.{u} B n).toSSet ⟶ K) :
    orderedNerve.{u} (↥D.support×Fin 2) ⟶ K :=
  ungridChart D.ordinal ≫
    { app := fun a => ↾fun p => (fillExists D f).choose.app a ⟨p,by trivial⟩
      naturality := by
        intro a b e
        funext p
        exact ConcreteCategory.congr_hom ((fillExists D f).choose.naturality e) ⟨p,by trivial⟩ }

theorem GridFrame.localFill_agree (D : GridFrame B n) (f : (gridLayer.{u} B n).toSSet ⟶ K)
    {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (P×Fin 2)).obj a)
    (sub : sourceSupport p⊆D.support) (old : p∈(gridLayer B n).obj a) :
    (D.localFill f).app a (restrictChain p sub) = f.app a ⟨p,old⟩ := by
  let H := fillExists D f
  let q := (ungridChart D.ordinal).app a (restrictChain p sub)
  have qold : q ∈ (layer n (n+1)).obj a := D.unmarked_restrict p sub old
  have agree := ConcreteCategory.congr_hom (NatTrans.congr_app H.choose_spec a) ⟨q,qold⟩
  have projected : (includeChain D.support).app a ((gridChart D.ordinal).app a q)=p := by
    change (includeChain D.support).app a
      ((ungridChart D.ordinal ≫ gridChart D.ordinal).app a (restrictChain p sub))=p
    rw [gridChart_ungrid]
    exact include_restrictChain p sub
  unfold GridFrame.localFill
  exact agree.trans (congrArg (f.app a) (Subtype.ext projected))

private theorem localFill_congr {D E : GridFrame B n} (h : D=E)
    (f : (gridLayer.{u} B n).toSSet ⟶ K) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a)
    (subD : sourceSupport p⊆D.support) (subE : sourceSupport p⊆E.support) :
    (D.localFill f).app a (restrictChain p subD) =
      (E.localFill f).app a (restrictChain p subE) := by
  cases h
  rfl

private noncomputable def selectedFrame {a : SimplexCategoryᵒᵖ}
    (p : (gridLayer.{u} B (n+1)).toSSet.obj a) (old : p.val∉(gridLayer B n).obj a) :
    GridFrame B n :=
  (gridFrame_new p.val p.property old).choose

private theorem selected_support {a : SimplexCategoryᵒᵖ}
    (p : (gridLayer.{u} B (n+1)).toSSet.obj a) (old : p.val∉(gridLayer B n).obj a) :
    (selectedFrame p old).support=sourceSupport p.val :=
  (gridFrame_new p.val p.property old).choose_spec

private noncomputable def gluedValue (f : (gridLayer.{u} B n).toSSet ⟶ K)
    (a : SimplexCategoryᵒᵖ) (p : (gridLayer.{u} B (n+1)).toSSet.obj a) : K.obj a := by
  classical
  exact if old : p.val∈(gridLayer B n).obj a then f.app a ⟨p.val,old⟩
    else (selectedFrame p old).localFill f |>.app a
      (restrictChain p.val (by rw [selected_support p old]))

theorem gridStep (f : (gridLayer.{u} B n).toSSet ⟶ K) :
    ∃ g : (gridLayer.{u} B (n+1)).toSSet ⟶ K,
      inclusionOfLE (gridLayer_mono B (Nat.le_succ n)) ≫ g=f := by
  classical
  let g : (gridLayer.{u} B (n+1)).toSSet ⟶ K :=
    { app := gluedValue f
      naturality := by
        intro a b e
        funext p
        let q := (gridLayer B (n+1)).toSSet.map e p
        change gluedValue f b q = K.map e (gluedValue f a p)
        by_cases hp : p.val∈(gridLayer B n).obj a
        · have hq : q.val∈(gridLayer B n).obj b :=
            (gridLayer B n).map e hp
          simp only [gluedValue,dif_pos hp,dif_pos hq]
          exact ConcreteCategory.congr_hom (f.naturality e) ⟨p.val,hp⟩
        · let D := selectedFrame p hp
          have sample : sourceSupport p.val⊆D.support := by change _⊆(selectedFrame p hp).support; rw [selected_support]
          have obs : sourceSupport q.val⊆D.support := (sourceSupport_comp e p.val).trans sample
          have natural := ConcreteCategory.congr_hom ((D.localFill f).naturality e) (restrictChain p.val sample)
          change (D.localFill f).app b ((orderedNerve (↥D.support×Fin 2)).map e (restrictChain p.val sample)) = _ at natural
          rw [restrictChain_natural] at natural
          change (D.localFill f).app b (restrictChain q.val obs) =
            K.map e ((D.localFill f).app a (restrictChain p.val sample)) at natural
          unfold gluedValue
          rw [dif_neg hp]
          change _ = K.map e ((D.localFill f).app a (restrictChain p.val sample))
          rw [←natural]
          by_cases hq : q.val∈(gridLayer B n).obj b
          · simpa only [dif_pos hq] using (D.localFill_agree f q.val obs hq).symm
          · simp only [dif_neg hq]
            have eq : (selectedFrame q hq).support=D.support := by
              change (selectedFrame q hq).support=(selectedFrame p hp).support
              rw [selected_support,selected_support]
              apply Finset.eq_of_subset_of_card_le (sourceSupport_comp e p.val)
              have pc := (selectedFrame p hp).card_eq
              have qc := (selectedFrame q hq).card_eq
              rw [selected_support] at pc qc
              exact le_of_eq (pc.trans qc.symm)
            have frames := GridFrame.support_ext
              (D := selectedFrame q hq) (E := D) eq
            exact localFill_congr frames f q.val _ obs }
  refine ⟨g,?_⟩
  apply NatTrans.ext
  funext a
  ext p
  change gluedValue f a ((inclusionOfLE (gridLayer_mono B (Nat.le_succ n))).app a p) = f.app a p
  unfold gluedValue
  have old : ((inclusionOfLE (gridLayer_mono B (Nat.le_succ n))).app a p).val∈(gridLayer B n).obj a :=
    p.property
  rw [dif_pos old]
  rfl

end SSet.NativeOrdinaryPrism
