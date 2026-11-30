module

public import Mathlib
public import AutomaticCoherence.EndpointConeSimplicial
public import AutomaticCoherence.NativeSingularCore
public import AutomaticCoherence.HigherLambdaModel.Lambda.PinchedKan

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory SSet.EndpointCone

variable {X : Type} [TopologicalSpace X]

def nativePoint (a : X) : (nativeSingularSimplicial X).Obj :=
  ContinuousMap.const _ a

def nativeEval {n : ℕ} (F : (nativeSingularSimplicial X).Simplex n) :
    C((mk n).toTopObj,X) := F

theorem nativeFirstVertex_eval (n : ℕ) (F : (nativeSingularSimplicial X).Simplex n)
    (z : (mk 0).toTopObj) :
    nativeEval (Pinched.firstVertex (nativeSingularSimplicial X) n F) z =
      nativeEval F (geometricVertex (mk n) 0) := by
  induction n with
  | zero =>
    apply congrArg (nativeEval F)
    exact Subsingleton.elim _ _
  | succ n ih =>
    change nativeEval (Pinched.firstVertex (nativeSingularSimplicial X) n
        ((nativeSingularSimplicial X).face n 1 F)) z=_
    rw [ih]
    have h := nativeSingular_face_apply X n (1 : Fin (n+2)) F (geometricVertex (mk n) 0)
    change nativeEval ((nativeSingularSimplicial X).face n 1 F) (geometricVertex (mk n) 0)=_ at h
    rw [h,toTopMap_geometricVertex]
    rfl

theorem nativeConstant_eval (n : ℕ) (b : X) (z : (mk n).toTopObj) :
    nativeEval (Pinched.constant (nativeSingularSimplicial X) (nativePoint b) n) z=b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let K := Pinched.constant (nativeSingularSimplicial X) (nativePoint b) n
    change nativeEval ((nativeSingularSimplicial X).degen n 0 K) z=_
    have h := nativeSingular_degen_apply X n (0 : Fin (n+1)) K z
    change nativeEval ((nativeSingularSimplicial X).degen n 0 K) z=
      nativeEval K (toTopMap (SimplexCategory.σ (0 : Fin (n+1))) z) at h
    rw [h]
    exact ih _

private theorem nativeFaceZero_eval (n : ℕ) (F : (nativeSingularSimplicial X).Simplex (n+1))
    (z : (mk n).toTopObj) :
    nativeEval ((nativeSingularSimplicial X).face n 0 F) z =
      nativeEval F (toTopMap (δ (0 : Fin (n+2))) z) :=
  nativeSingular_face_apply X n (0 : Fin (n+2)) F z

/-- The degreewise geometric pinching conditions are exactly the
repository's actual Pinched.Cell conditions for native singular
simplices, for every geometric pair of points. -/
noncomputable def nativePinchedDegree (n : ℕ) (a b : X) :
    Pinched.Cell (nativeSingularSimplicial X) (nativePoint a) (nativePoint b) n ≃
      PinnedSimplex n a b where
  toFun F := ⟨F.val,by
    constructor
    · have h := congrArg (fun f => nativeEval (n:=0) f default) F.property.1
      change nativeEval (Pinched.firstVertex (nativeSingularSimplicial X) (n+1) F.val) default=a at h
      rw [nativeFirstVertex_eval] at h
      exact h
    · intro z
      have h := congrArg (fun f => nativeEval (n:=n) f z) F.property.2
      change nativeEval ((nativeSingularSimplicial X).face n 0 F.val) z=
        nativeEval (Pinched.constant (nativeSingularSimplicial X) (nativePoint b) n) z at h
      rw [nativeFaceZero_eval,nativeConstant_eval] at h
      exact h⟩
  invFun F := ⟨F.val,by
    constructor
    · apply ContinuousMap.ext
      intro z
      change nativeEval (Pinched.firstVertex (nativeSingularSimplicial X) (n+1) F.val) z = _
      erw [nativeFirstVertex_eval]
      exact F.property.1
    · apply ContinuousMap.ext
      intro z
      change nativeEval ((nativeSingularSimplicial X).face n 0 F.val) z =
        nativeEval (Pinched.constant (nativeSingularSimplicial X) (nativePoint b) n) z
      erw [nativeFaceZero_eval,nativeConstant_eval]
      exact F.property.2 z⟩
  left_inv _ := rfl
  right_inv _ := rfl

end HigherLambdaModel.Lambda.ExtensionalKan
