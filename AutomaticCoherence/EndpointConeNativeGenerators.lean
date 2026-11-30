module

public import Mathlib
public import AutomaticCoherence.EndpointConeNative

@[expose] public section

open CategoryTheory Opposite
namespace SSet.EndpointCone
open SimplexCategory

theorem coneHom_face {n : ℕ} (i : Fin (n+2)) :
    coneHom (δ i) = δ i.succ := by
  apply Hom.ext
  apply OrderHom.ext
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · change (0 : Fin (n+3))=i.succ.succAbove 0
    exact (Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)).symm
  · change (i.succAbove j).succ=i.succ.succAbove j.succ
    apply Fin.ext
    unfold Fin.succAbove
    split_ifs <;> simp [Fin.lt_iff_val_lt_val] at * <;> omega

theorem coneHom_degen {n : ℕ} (i : Fin (n+1)) :
    coneHom (σ i) = σ i.succ := by
  apply Hom.ext
  apply OrderHom.ext
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · change (0 : Fin (n+2))=i.succ.predAbove 0
    rw [Fin.predAbove_right_zero]
  · change (i.predAbove j).succ=i.succ.predAbove j.succ
    by_cases h : i.val < j.val
    · have h' : i.castSucc < j := h
      have h'' : i.succ.castSucc < j.succ := by
        change i.val+1 < j.val+1
        omega
      rw [Fin.predAbove_of_castSucc_lt _ _ h',Fin.predAbove_of_castSucc_lt _ _ h'']
      apply Fin.ext
      change j.val-1+1=(j.val+1)-1
      omega
    · have h' : j ≤ i.castSucc := show j.val ≤ i.val from Nat.le_of_not_gt h
      have h'' : j.succ ≤ i.succ.castSucc := by
        change j.val+1 ≤ i.val+1
        omega
      rw [Fin.predAbove_of_le_castSucc _ _ h',Fin.predAbove_of_le_castSucc _ _ h'']
      rfl

end SSet.EndpointCone

namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory SSet.EndpointCone
variable {X : Type} [TopologicalSpace X]

theorem nativePinchedDegree_face {n : ℕ} (a b : X) (i : Fin (n+2))
    (F : Pinched.Cell (nativeSingularSimplicial X) (nativePoint a) (nativePoint b) (n+1)) :
    nativePinchedDegree n a b (Pinched.face _ _ _ n i.val F) =
      pinchedPrecomp (δ i) (nativePinchedDegree (n+1) a b F) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change nativeEval (Pinched.face _ _ _ n i.val F).val z =
    (pinchedPrecomp (δ i) (nativePinchedDegree (n+1) a b F)).val z
  erw [Pinched.face_val _ _ _ n i.val F (by have := i.isLt; omega),pinchedPrecomp_eval,coneHom_face]
  exact nativeSingular_face_apply X (n+1) i.succ F.val z

theorem nativePinchedDegree_degen {n : ℕ} (a b : X) (i : Fin (n+1))
    (F : Pinched.Cell (nativeSingularSimplicial X) (nativePoint a) (nativePoint b) n) :
    nativePinchedDegree (n+1) a b (Pinched.degen _ _ _ n i.val F) =
      pinchedPrecomp (σ i) (nativePinchedDegree n a b F) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change nativeEval (Pinched.degen _ _ _ n i.val F).val z =
    (pinchedPrecomp (σ i) (nativePinchedDegree n a b F)).val z
  erw [Pinched.degen_val _ _ _ n i.val F (by have := i.isLt; omega),pinchedPrecomp_eval,coneHom_degen]
  exact nativeSingular_degen_apply X (n+1) i.succ F.val z

end HigherLambdaModel.Lambda.ExtensionalKan
