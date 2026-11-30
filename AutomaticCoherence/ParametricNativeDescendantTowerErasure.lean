module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantOriginalMax

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {n : Nat}
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instParametricNativeDescendantTowerErasureLocalB1 (k : Nat) : LinearOrder (L n k) := stageOrder n k

theorem literalOriginalShell_comm (k : Nat) :
    fromPreviousBottomMarked.{u} (n:=n) k ≫ originalShell (k+1) =
      (PairAt n k).markedLast ≫ originalShell k := by
  apply NatTrans.ext
  funext a
  ext p
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change originalMax (k+1) (p.val.down i).val.val =
    originalMax k ((p.val.down i).val.val.max' (p.val.down i).val.property)
  exact originalMax_last (p.val.down i).val.property (p.val.down i).property

theorem eraseOneStage {X : SSet.{u}} [SSet.KanComplex X] (k : Nat)
    (shell : (SSet.boundary.{u} n).toSSet ⟶ X)
    (map : (Top.{u} n (k+1)).toSSet ⟶ X)
    (agree : (Marked.{u} n (k+1)).ι ≫ map = originalShell (k+1) ≫ shell) :
    ∃ out : (Top.{u} n k).toSSet ⟶ X, (Marked n k).ι ≫ out=originalShell k ≫ shell := by
  apply (PairAt n k).eraseMarkedSubdivision (fromPreviousBottom k ≫ map) (originalShell k ≫ shell)
  rw [←Category.assoc,previousBottom_face,Category.assoc,agree,
    ←Category.assoc,literalOriginalShell_comm, Category.assoc]

/-- A genuinely finite tower erases into the original stage while
preserving every prescribed original face exactly. -/
theorem eraseFullTower {X : SSet.{u}} [SSet.KanComplex X] (k : Nat)
    (shell : (SSet.boundary.{u} n).toSSet ⟶ X)
    (map : (Top.{u} n k).toSSet ⟶ X)
    (agree : (Marked.{u} n k).ι ≫ map = originalShell k ≫ shell) :
    ∃ out : (Top.{u} n 0).toSSet ⟶ X, (Marked n 0).ι ≫ out=originalShell 0 ≫ shell := by
  induction k with
  | zero => exact ⟨map,agree⟩
  | succ k ih =>
    obtain ⟨mid,hm⟩ := eraseOneStage k shell map agree
    exact ih mid hm

end
end SSet.NativeParametricDescendantPairs
