module

public import Mathlib
public import AutomaticCoherence.OrderedPrismChamberCoordinates

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal
namespace SSet.OrderedPrismMass
open SimplexCategory NativeOrdinaryPrism
universe u
variable {P : Type} [PartialOrder P]

noncomputable def massDim (T : Finset P) := T.card-1

omit [PartialOrder P] in
theorem massCard {T : Finset P} (h : T.Nonempty) : massDim T+1=T.card := by
  have p := Finset.card_pos.mpr h
  unfold massDim
  omega

noncomputable def massIso {T : Finset P} (ch : IsChain T) (h : T.Nonempty) :
    Fin (massDim T+1) ≃o ↥T := (massCard h).symm ▸ chainIso T ch

noncomputable def finMassLabel {T : Finset P} (ch : IsChain T) (h : T.Nonempty) :
    (orderedNerve.{u} P).obj (op (mk (massDim T))) :=
  ULift.up ⟨fun i => (massIso ch h i).val,fun _ _ le => (massIso ch h).monotone le⟩

noncomputable def finMassPoint {T : Finset P} (ch : IsChain T) (h : T.Nonempty)
    (w : P→NNReal) (s : (∑ x ∈ T, w x)=1) : (mk (massDim T)).toTopObj := by
  let e := massIso ch h
  refine ⟨fun i => w (e i).val,?_⟩
  change (∑ i, w (e i).val)=1
  have t := Equiv.sum_comp e.toEquiv (fun p : ↥T => w p.val)
  rw [show (∑ i, w (e i).val)=(∑ p : ↥T, w p.val) from t, Finset.sum_coe_sort, s]

noncomputable def realizedFinMass {T : Finset P} (ch : IsChain T) (h : T.Nonempty)
    (w : P→NNReal) (s : (∑ x ∈ T, w x)=1) : SSet.nnToTop.obj (orderedNerve.{u} P) :=
  (orderedNerve.{u} P).characteristicMapAt _ (finMassLabel ch h) (finMassPoint ch h w s)

theorem realizedFinMass_subset {T U : Finset P} (ch : IsChain T) (h : T.Nonempty)
    (ch' : IsChain U) (h' : U.Nonempty) (sub : T⊆U)
    (w : P→NNReal) (s : (∑ x ∈ T, w x)=1) (s' : (∑ x ∈ U, w x)=1)
    (zero : ∀ x∈U, x∉T → w x=0) :
    realizedFinMass.{u} ch h w s=realizedFinMass.{u} ch' h' w s' := by
  classical
  let inc : ↥T →o ↥U := ⟨fun p => ⟨p.val,sub p.property⟩,fun _ _ le => le⟩
  let e := massIso ch h
  let e' := massIso ch' h'
  let f := (e'.symm.toOrderEmbedding.toOrderHom.comp inc).comp e.toOrderEmbedding.toOrderHom
  let g : mk (massDim T) ⟶ mk (massDim U) := Hom.mk f
  have slots (i : Fin (massDim T+1)) : e' (f i)=inc (e i) := e'.apply_symm_apply _
  have label : (orderedNerve.{u} P).map g.op (finMassLabel ch' h')=finMassLabel ch h := by
    apply ULift.ext
    apply OrderHom.ext
    funext i
    exact congrArg (fun p : ↥U => p.val) (slots i)
  have injective : Function.Injective f := fun i j hi => e.injective
    (Subtype.ext (congrArg (fun p : ↥U => p.val) ((slots i).symm.trans ((congrArg e' hi).trans (slots j)))))
  have point : toTopMap g (finMassPoint ch h w s)=finMassPoint ch' h' w s' := by
    apply toTopObj.ext
    funext i
    change (∑ j ∈ Finset.univ.filter (fun j => f j=i), w (e j).val)=w (e' i).val
    by_cases hh : (e' i).val∈T
    · let j := e.symm ⟨(e' i).val,hh⟩
      have ej : e j=⟨(e' i).val,hh⟩ := e.apply_symm_apply _
      have fj : f j=i := e'.injective ((slots j).trans (Subtype.ext (congrArg (fun p : ↥T => p.val) ej)))
      have fset : Finset.univ.filter (fun j => f j=i)={j} := by
        ext k
        simp [←fj,injective.eq_iff]
      rw [fset,Finset.sum_singleton]
      exact congrArg (fun x : ↥T => w x.val) ej
    · have fset : Finset.univ.filter (fun j => f j=i)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have fj := (Finset.mem_filter.mp hj).2
        have face : (e' i).val=(e j).val := congrArg (fun p : ↥U => p.val) ((congrArg e' fj).symm.trans (slots j))
        exact hh (face ▸ (e j).property)
      rw [fset,Finset.sum_empty,zero _ (e' i).property hh]
  unfold realizedFinMass
  erw [←label,(orderedNerve.{u} P).characteristicMapAt_naturality,point]

end SSet.OrderedPrismMass
