module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.NativeOrdinaryMap

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory

private def clip (n i : Nat) : Fin (n+1) := ⟨min i n, by have := Nat.min_le_right i n; omega⟩

private theorem clip_val {n i : Nat} (h : i ≤ n) : (clip n i).val=i := Nat.min_eq_left h

private theorem clip_eq {n i : Nat} (j : Fin (n+1)) (h : i=j.val) : clip n i=j := by
  apply Fin.ext
  subst i
  exact clip_val (Nat.le_of_lt_succ j.isLt)

set_option maxHeartbeats 1500000 in
/-- Every genuine ordinary simplicial set has a literal native degree
view; only the unused out-of-range natural indices are clipped. -/
def ordinaryNative (X : SSet.{0}) : SimplicialSet where
  Simplex n := X.obj (op (mk n))
  face n i x := X.map (δ (clip (n+1) i)).op x
  degen n i x := X.map (σ (clip n i)).op x
  face_degen0_eq x := by
    rw [←FunctorToTypes.map_comp_apply,←op_comp]
    have h : clip 1 0=(clip 0 0).castSucc := rfl
    rw [h,δ_comp_σ_self,op_id,FunctorToTypes.map_id_apply]
  face_degen0_succ x := by
    rw [←FunctorToTypes.map_comp_apply,←op_comp]
    have h : clip 1 1=(clip 0 0).succ := rfl
    rw [h,δ_comp_σ_succ,op_id,FunctorToTypes.map_id_apply]
  face_face n x i j ij hj := by
    let a := clip (n+1) i
    let b := clip (n+1) j
    have ei : a.val=i := clip_val (ij.trans hj)
    have ej : b.val=j := clip_val hj
    rw [←FunctorToTypes.map_comp_apply,←FunctorToTypes.map_comp_apply,←op_comp,←op_comp]
    rw [clip_eq b.succ (by simp [ej]),clip_eq a.castSucc ei.symm]
    rw [δ_comp_δ (show a ≤ b by change a.val ≤ b.val; rw [ei,ej]; exact ij)]
  face_degen_lt n x i j ij hj := by
    let a := clip (n+1) i
    let b := clip n (j-1)
    have ei : a.val=i := clip_val (ij.le.trans hj)
    have ej : b.val=j-1 := clip_val (by omega)
    rw [←FunctorToTypes.map_comp_apply,←FunctorToTypes.map_comp_apply,←op_comp,←op_comp]
    rw [clip_eq b.succ (by change j=b.val+1; omega),clip_eq a.castSucc ei.symm]
    exact congrArg (fun f : mk (n+1) ⟶ mk (n+1) => X.map f.op x) (δ_comp_σ_of_le
      (show a ≤ b.castSucc by change a.val ≤ b.val; omega))
  face_degen_eq n x i hi := by
    let a := clip (n+1) i
    rw [←FunctorToTypes.map_comp_apply,←op_comp,clip_eq a.castSucc (clip_val hi).symm,
      δ_comp_σ_self,op_id,FunctorToTypes.map_id_apply]
  face_degen_succ n x i hi := by
    let a := clip (n+1) i
    rw [←FunctorToTypes.map_comp_apply,←op_comp,clip_eq a.succ (by change i+1=a.val+1; rw [clip_val hi]),
      δ_comp_σ_succ,op_id,FunctorToTypes.map_id_apply]
  face_degen_gt n x i j ij hi := by
    let a := clip (n+1) (i-1)
    let b := clip n j
    have ei : a.val=i-1 := clip_val (by omega)
    have ej : b.val=j := clip_val (by omega)
    rw [←FunctorToTypes.map_comp_apply,←FunctorToTypes.map_comp_apply,←op_comp,←op_comp]
    rw [clip_eq a.succ (by change i=a.val+1; omega),clip_eq b.castSucc ej.symm]
    exact congrArg (fun f : mk (n+1) ⟶ mk (n+1) => X.map f.op x) (δ_comp_σ_of_gt
      (show b.castSucc < a by change b.val < a.val; omega))
  degen_degen n x i j ij hj := by
    let a := clip n i
    let b := clip n j
    have ei : a.val=i := clip_val (ij.trans hj)
    have ej : b.val=j := clip_val hj
    rw [←FunctorToTypes.map_comp_apply,←FunctorToTypes.map_comp_apply,←op_comp,←op_comp]
    rw [clip_eq b.succ (by change j+1=b.val+1; omega),clip_eq a.castSucc ei.symm]
    rw [σ_comp_σ (show a ≤ b by change a.val ≤ b.val; omega)]

theorem ordinaryNative_face (X : SSet.{0}) (n : Nat) (i : Fin (n+2))
    (x : X.obj (op (mk (n+1)))) :
    (ordinaryNative X).face n i.val x=X.map (δ i).op x := by
  change X.map (δ (clip (n+1) i.val)).op x=_
  rw [clip_eq i rfl]

theorem ordinaryNative_degen (X : SSet.{0}) (n : Nat) (i : Fin (n+1))
    (x : X.obj (op (mk n))) :
    (ordinaryNative X).degen n i.val x=X.map (σ i).op x := by
  change X.map (σ (clip n i.val)).op x=_
  rw [clip_eq i rfl]

def ordinaryNativeMap {X Y : SSet.{0}} (f : X⟶Y) : NativeSimplicialMap (ordinaryNative X) (ordinaryNative Y) where
  simplex n := f.app (op (mk n))
  face_comm n i _ x := ConcreteCategory.congr_hom (f.naturality (δ (clip (n+1) i)).op) x
  degen_comm n i _ x := ConcreteCategory.congr_hom (f.naturality (σ (clip n i)).op) x

end HigherLambdaModel.Lambda.ExtensionalKan
