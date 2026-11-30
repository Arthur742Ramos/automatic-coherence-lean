module

public import Mathlib
public import AutomaticCoherence.OrderedPrismRealization

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory NativeOrdinaryPrism unitInterval
universe u

def firstOrd (P : Type) [PartialOrder P] : (P×Fin 2) →o P :=
  ⟨Prod.fst,fun _ _ h => h.1⟩

theorem standardPrism_fst {n : ℕ} (z : I × (mk n).toTopObj) :
    SSet.nnToTop.map (orderedNerveMap.{u} (firstOrd (Fin (n+1)))) (standardPrism.{u} n z) =
      (orderedNerve.{u} (Fin (n+1))).characteristicMapAt (mk n) (ULift.up (OrderHom.id)) z.2 := by
  classical
  obtain ⟨j,hj⟩ := chamber_cover z
  let F := firstOrd (Fin (n+1))
  let T := (positions j).image F
  have all : T=Finset.univ := by
    ext i
    simp only [Finset.mem_univ,iff_true]
    by_cases h : i ≤ j
    · exact Finset.mem_image.mpr ⟨(i,0), mem_positions.mpr (Or.inl ⟨rfl,h⟩),rfl⟩
    · exact Finset.mem_image.mpr ⟨(i,1), mem_positions.mpr (Or.inr ⟨rfl,(le_of_not_ge h)⟩),rfl⟩
  let W := push F (positions j) (mass z)
  have w (i : Fin (n+1)) : W i=z.2.val i := by
    have e : W i=push F Finset.univ (mass z) i := by
      unfold W push
      apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
      intro a ha hnot
      exact mass_supported ⟨z,hj⟩ a (fun p => hnot (Finset.mem_filter.mpr ⟨p,(Finset.mem_filter.mp ha).2⟩))
    rw [e]
    unfold push
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have E (a : Fin (n+1)) : (∑ b : Fin 2, if F (a,b)=i then mass z (a,b) else 0) =
        if a=i then z.2.val a else 0 := by
      change (∑ b : Fin 2, if a=i then mass z (a,b) else 0)=_
      by_cases h : a=i
      · subst a
        simpa only [if_pos rfl, if_true, ite_true] using mass_slot_sum z i
      · simp [h]
    simp_rw [E]
    simp
  rw [standardPrism_chart j ⟨z,hj⟩,chamber_realizes_mass,realizedFinMass_push]
  let c : IsChain T := image_chain (F:=F) (positions_chain j)
  let h : T.Nonempty := (positions_nonempty j).image F
  let e := massIso c h
  let inc : Fin (n+1) →o ↥T := ⟨fun a => ⟨a, by rw [all]; simp⟩,fun _ _ h => h⟩
  let f : Fin (n+1) →o Fin (massDim T+1) := e.symm.toOrderEmbedding.toOrderHom.comp inc
  let g : mk n ⟶ mk (massDim T) := Hom.mk f
  have slots (i : Fin (n+1)) : e (f i)=inc i := e.apply_symm_apply _
  have labels : (orderedNerve.{u} (Fin (n+1))).map g.op (finMassLabel c h)=ULift.up OrderHom.id := by
    apply ULift.ext
    apply OrderHom.ext
    funext i
    exact congrArg (fun v : ↥T => v.val) (slots i)
  have fi : Function.Injective f := by
    intro a b same
    have h := (slots a).symm.trans ((congrArg e same).trans (slots b))
    exact congrArg (fun v : ↥T => v.val) h
  have pt : toTopMap g z.2= finMassPoint c h W
      ((push_sum F (positions j) (mass z)).trans (full_sum_of_support z (mass_supported ⟨z,hj⟩))) := by
    apply toTopObj.ext
    funext i
    let a := (e i).val
    have fa : f a=i := e.injective ((slots a).trans (Subtype.ext rfl))
    change (∑ j ∈ Finset.univ.filter (fun j => f j=i), z.2.val j)=W (e i).val
    have hs : Finset.univ.filter (fun j => f j=i)={a} := by ext b; simp [←fa,fi.eq_iff]
    rw [hs,Finset.sum_singleton,w]
  unfold realizedFinMass
  rw [←labels,(orderedNerve.{u} (Fin (n+1))).characteristicMapAt_naturality,pt]

theorem realizePrism_fst {P : Type} [PartialOrder P]
    (A : (orderedNerve.{u} P).Subcomplex) (t : I) (z : SSet.nnToTop.obj A.toSSet) :
    SSet.nnToTop.map (prismFst P) (realizePrism A (t,z))=SSet.nnToTop.map A.ι z := by
  obtain ⟨n,x,w,rfl⟩ := A.toSSet.exists_characteristic_preimage z
  rw [realizePrism_chart]
  have e : orderedNerveMap.{u} (pairOrd x.val.down) ≫ prismFst P =
      orderedNerveMap.{u} (firstOrd (Fin (n+1))) ≫ orderedNerveMap x.val.down := rfl
  have eq := congrArg (fun m => SSet.nnToTop.map m (standardPrism.{u} n (t,w))) e
  dsimp only at eq
  rw [Functor.map_comp,Functor.map_comp] at eq
  change SSet.nnToTop.map (prismFst P) (SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd x.val.down))
    (standardPrism.{u} n (t,w))) = SSet.nnToTop.map (orderedNerveMap.{u} x.val.down)
      (SSet.nnToTop.map (orderedNerveMap.{u} (firstOrd (Fin (n+1)))) (standardPrism.{u} n (t,w))) at eq
  change SSet.nnToTop.map (prismFst P) (SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd x.val.down))
    (standardPrism.{u} n (t,w))) = _
  rw [eq]
  rw [standardPrism_fst]
  change SSet.nnToTop.map (orderedNerveMap.{u} x.val.down)
    ((orderedNerve.{u} (Fin (n+1))).characteristicMapAt (mk n) (ULift.up OrderHom.id) w) = _
  rw [characteristicMapAt_map]
  exact characteristicMapAt_map (orderedNerveMap.{u} x.val.down) (mk n) (ULift.up OrderHom.id) w

end SSet.OrderedPrismMass
