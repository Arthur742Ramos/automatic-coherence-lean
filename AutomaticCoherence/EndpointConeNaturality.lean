module

public import Mathlib
public import AutomaticCoherence.EndpointConeFamilies

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.EndpointCone
open SimplexCategory unitInterval

def coneOrd {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) : Fin (n+2) →o Fin (m+2) where
  toFun := Fin.cases 0 (fun i => (f i).succ)
  monotone' := by
    intro a b h
    revert h
    refine Fin.cases ?_ (fun i => ?_) a
    · exact fun _ => Fin.zero_le _
    · refine Fin.cases ?_ (fun j => ?_) b
      · intro h
        change i.val+1 ≤ 0 at h
        omega
      · exact fun h => Fin.succ_le_succ_iff.mpr (f.monotone (Fin.succ_le_succ_iff.mp h))

def coneHom {a b : SimplexCategory} (f : a ⟶ b) : mk (a.len+1) ⟶ mk (b.len+1) :=
  Hom.mk (coneOrd f.toOrderHom)

@[simp] theorem coneOrd_zero {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) :
    coneOrd f 0=0 := rfl

@[simp] theorem coneOrd_succ {n m : ℕ} (f : Fin (n+1) →o Fin (m+1)) (i : Fin (n+1)) :
    coneOrd f i.succ=(f i).succ := rfl

theorem coneHom_id (a : SimplexCategory) : coneHom (𝟙 a) = 𝟙 (mk (a.len+1)) := by
  apply Hom.ext
  apply OrderHom.ext
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem coneHom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    coneHom (f≫g)=coneHom f≫coneHom g := by
  apply Hom.ext
  apply OrderHom.ext
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem cone_natural {a b : SimplexCategory} (f : a ⟶ b) (x : a.toTopObj) (t : I) :
    toTopMap (coneHom f) (cone a.len (x,t)) = cone b.len (toTopMap f x,t) := by
  classical
  apply toTopObj.ext
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change (∑ k∈Finset.univ.filter (fun k => coneOrd f.toOrderHom k=0), (cone a.len (x,t)).val k) = _
    rw [Finset.sum_filter,Fin.sum_univ_succ]
    simp only [coneOrd_zero,coneOrd_succ,Fin.succ_ne_zero,if_pos,if_false,Finset.sum_const_zero,add_zero]
    rfl
  · change (∑ k∈Finset.univ.filter (fun k => coneOrd f.toOrderHom k=i.succ), (cone a.len (x,t)).val k) = _
    rw [Finset.sum_filter,Fin.sum_univ_succ]
    simp only [coneOrd_zero,coneOrd_succ,Ne.symm (Fin.succ_ne_zero i),if_false,zero_add,
      Fin.succ_inj,cone_tail]
    change (∑ k, if f.toOrderHom k=i then toNNReal t*x.val k else 0) =
      toNNReal t * (∑ k∈Finset.univ.filter (fun k => f.toOrderHom k=i), x.val k)
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all

end SSet.EndpointCone
