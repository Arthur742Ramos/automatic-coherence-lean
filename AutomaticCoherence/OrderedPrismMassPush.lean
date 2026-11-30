module

public import Mathlib
public import AutomaticCoherence.OrderedPrismPrefixPush

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory NativeOrdinaryPrism unitInterval
universe u
variable {P Q : Type} [DecidableEq Q] [PartialOrder P] [PartialOrder Q]

noncomputable def push (F : P → Q) (T : Finset P) (w : P → NNReal) (y : Q) : NNReal :=
  ∑ x ∈ T.filter (fun x => F x=y), w x

omit [PartialOrder P] [PartialOrder Q] in
theorem push_sum (F : P → Q) (T : Finset P) (w : P → NNReal) :
    (∑ y∈T.image F, push F T w y)=∑ x∈T,w x := by
  classical
  unfold push
  exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem F hi) w

theorem image_chain {F : P →o Q} {T : Finset P} (h : IsChain T) : IsChain (T.image F) := by
  classical
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact (h x hx y hy).imp (fun h => F.monotone h) (fun h => F.monotone h)

theorem realizedFinMass_push (F : P →o Q) {T : Finset P} (c : IsChain T) (h : T.Nonempty)
    (w : P→NNReal) (s : (∑ x∈T,w x)=1) :
    SSet.nnToTop.map (orderedNerveMap.{u} F) (realizedFinMass.{u} c h w s) =
      realizedFinMass.{u} (image_chain (F:=F) c) (h.image F) (push F T w) ((push_sum F T w).trans s) := by
  classical
  let U := T.image F
  let c' : IsChain U := image_chain (F:=F) c
  let h' : U.Nonempty := h.image F
  let inc : ↥T →o ↥U := ⟨fun p => ⟨F p.val,Finset.mem_image_of_mem F p.property⟩,fun _ _ le => F.monotone le⟩
  let e := massIso c h
  let e' := massIso c' h'
  let f := (e'.symm.toOrderEmbedding.toOrderHom.comp inc).comp e.toOrderEmbedding.toOrderHom
  let g : mk (massDim T) ⟶ mk (massDim U) := Hom.mk f
  have slots (i : Fin (massDim T+1)) : e' (f i)=inc (e i) := e'.apply_symm_apply _
  have label : (orderedNerve.{u} Q).map g.op (finMassLabel c' h') =
      (orderedNerveMap.{u} F).app _ (finMassLabel c h) := by
    apply ULift.ext
    apply OrderHom.ext
    funext i
    exact congrArg (fun p : ↥U => p.val) (slots i)
  have pt : toTopMap g (finMassPoint c h w s) =
      finMassPoint c' h' (push F T w) ((push_sum F T w).trans s) := by
    apply toTopObj.ext
    funext j
    change (∑ i∈Finset.univ.filter (fun i => f i=j), w (e i).val)=
      ∑ x∈T.filter (fun x => F x=(e' j).val),w x
    rw [Finset.sum_filter,Finset.sum_filter]
    let fn (p : ↥T) := if F p.val=(e' j).val then w p.val else 0
    have same (i : Fin (massDim T+1)) : f i=j ↔ F (e i).val=(e' j).val := by
      constructor
      · intro eq
        exact congrArg (fun p : ↥U => p.val) ((slots i).symm.trans (congrArg e' eq))
      · intro eq
        exact e'.injective ((slots i).trans (Subtype.ext eq))
    simp_rw [same]
    rw [show (∑ i, if F (e i).val=(e' j).val then w (e i).val else 0) =
      (∑ p : ↥T, fn p) from Equiv.sum_comp e.toEquiv fn]
    exact Finset.sum_coe_sort T (fun x => if F x=(e' j).val then w x else 0)
  unfold realizedFinMass
  erw [characteristicMapAt_map,←label,(orderedNerve.{u} Q).characteristicMapAt_naturality,pt]

end SSet.OrderedPrismMass
