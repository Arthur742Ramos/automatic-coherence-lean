module

public import Mathlib
public import AutomaticCoherence.OrderedPrismChamberGluing

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory NativeOrdinaryPrism unitInterval
universe u

private theorem mass_endpoint {n : ℕ} (x : (mk n).toTopObj) (t : Fin 2)
    (p : Fin (n+1) × Fin 2) :
    mass ((if t=0 then 0 else 1),x) p = if p.2=t then x.val p.1 else 0 := by
  have cases_t (a : Fin 2) : a=0 ∨ a=1 := by
    have ht := a.isLt
    rcases (show a.val=0 ∨ a.val=1 by omega) with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have w0 : lower 0 x p.1=(x.val p.1 : ℝ) := by
    have h := split_coord 0 x p.1
    rwa [upper_zero,add_zero] at h
  have w1 : upper 1 x p.1=(x.val p.1 : ℝ) := by
    have h := split_coord 1 x p.1
    rwa [lower_one,zero_add] at h
  rcases cases_t t with h|h <;> subst t <;> rcases cases_t p.2 with h|h
  all_goals
    apply NNReal.eq
    simp [mass,h,w0,w1,upper_zero,lower_one]

def endLabel (n : ℕ) (t : Fin 2) :
    (orderedNerve.{u} (Fin (n+1)×Fin 2)).obj (op (mk n)) :=
  ULift.up ⟨fun j => (j,t),fun _ _ h => ⟨h,le_rfl⟩⟩

theorem standardPrism_end {n : ℕ} (t : Fin 2) (x : (mk n).toTopObj) :
    standardPrism.{u} n ((if t=0 then 0 else 1),x) =
      (orderedNerve.{u} (Fin (n+1)×Fin 2)).characteristicMapAt _ (endLabel n t) x := by
  classical
  let z : I × (mk n).toTopObj := ((if t=0 then 0 else 1),x)
  let j : Fin (n+1) := if t=0 then Fin.last n else 0
  have hj : z∈chamber j := by
    by_cases h : t=0
    · have pr : prefixMass x n ≤ 1 := by rw [←prefix_last x]; exact prefix_mono x (by omega)
      exact ⟨by simpa [z,j,h] using pr,by simp [z,j,h,prefix_last]⟩
    · have pr : 0 ≤ prefixMass x 1 := by rw [←prefix_first x]; exact prefix_mono x (by omega)
      exact ⟨by simp [z,j,h,prefix_first],by simpa [z,j,h] using pr⟩
  let T := (Finset.univ : Finset (Fin (n+1))).image (fun i => (i,t))
  have memT (p : Fin (n+1)×Fin 2) : p∈T ↔ p.2=t := by simp [T,Prod.ext_iff,eq_comm]
  have sub : T⊆positions j := by
    intro p hp
    have ht := (memT p).mp hp
    by_cases h : t=0
    · exact mem_positions.mpr (Or.inl ⟨ht.trans h,by simpa [j,h] using Fin.le_last p.1⟩)
    · have h1 : t=1 := Fin.ext (by have e := t.isLt; have hh : t.val≠0 := fun a => h (Fin.ext a); omega)
      exact mem_positions.mpr (Or.inr ⟨ht.trans h1,by simp [j,h]⟩)
  have ch : IsChain T := fun u hu v hv => positions_chain j u (sub hu) v (sub hv)
  have zero (p : Fin (n+1)×Fin 2) (hp : p∉T) : mass z p=0 := by
    change mass ((if t=0 then 0 else 1),x) p=0
    rw [mass_endpoint,if_neg ((memT p).mpr.mt hp)]
  let sum := full_sum_of_support z zero
  let ne := nonempty_of_supported_sum sum
  erw [show standardPrism.{u} n ((if t=0 then 0 else 1),x)=chamberRealization j ⟨z,hj⟩ from
    standardPrism_chart j ⟨z,hj⟩,chamber_realizes_mass]
  rw [←realizedFinMass_subset.{u} ch ne (positions_chain j) (positions_nonempty j) sub
    (mass z) sum (full_sum_of_support z (mass_supported ⟨z,hj⟩)) (fun p _ => zero p)]
  let e := massIso ch ne
  let k : Fin (n+1) →o ↥T := ⟨fun i => ⟨(i,t),(memT (i,t)).mpr rfl⟩,fun _ _ h => ⟨h,le_rfl⟩⟩
  let f : Fin (n+1) →o Fin (massDim T+1) := e.symm.toOrderEmbedding.toOrderHom.comp k
  let g : mk n ⟶ mk (massDim T) := Hom.mk f
  have slots (i : Fin (n+1)) : e (f i)=k i := e.apply_symm_apply _
  have labels : (orderedNerve.{u} (Fin (n+1)×Fin 2)).map g.op (finMassLabel ch ne)=endLabel n t := by
    apply ULift.ext
    apply OrderHom.ext
    funext i
    exact congrArg (fun v : ↥T => v.val) (slots i)
  have fi : Function.Injective f := by
    intro a b same
    have h := (slots a).symm.trans ((congrArg e same).trans (slots b))
    exact congrArg (fun v : ↥T => v.val.1) h
  have point : toTopMap g x=finMassPoint ch ne (mass z) sum := by
    apply toTopObj.ext
    funext i
    let a := (e i).val.1
    have ee : e (f a)=e i := (slots a).trans (Subtype.ext (Prod.ext rfl ((memT _).mp (e i).property).symm))
    have fa : f a=i := e.injective ee
    change (∑ j ∈ Finset.univ.filter (fun j => f j=i), x.val j)=mass z (e i).val
    have hs : Finset.univ.filter (fun j => f j=i)={a} := by ext b; simp [←fa,fi.eq_iff]
    rw [hs,Finset.sum_singleton]
    change x.val a = mass ((if t=0 then 0 else 1),x) (e i).val
    rw [mass_endpoint,if_pos ((memT _).mp (e i).property)]
  unfold realizedFinMass
  erw [←labels,(orderedNerve.{u} (Fin (n+1)×Fin 2)).characteristicMapAt_naturality,point]

end SSet.OrderedPrismMass
