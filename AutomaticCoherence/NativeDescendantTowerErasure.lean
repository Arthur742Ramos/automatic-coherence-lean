module

public import Mathlib
public import AutomaticCoherence.NativeDescendantOriginalMax

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeDescendantPairs
universe u
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instNativeDescendantTowerErasureLocalC1 (k : Nat) : LinearOrder (L k) := stageOrder k

theorem literalOriginalShell_comm (k : Nat) :
    fromPreviousBottomMarked.{u} k ≫ originalShell (k+1) =
      (PairAt k).markedLast ≫ originalShell k := by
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
    (shell : (SSet.boundary.{u} 3).toSSet ⟶ X)
    (map : (Top.{u} (k+1)).toSSet ⟶ X)
    (agree : (Marked.{u} (k+1)).ι ≫ map = originalShell (k+1) ≫ shell) :
    ∃ out : (Top.{u} k).toSSet ⟶ X, (Marked k).ι ≫ out=originalShell k ≫ shell := by
  apply (PairAt k).eraseMarkedSubdivision (fromPreviousBottom k ≫ map) (originalShell k ≫ shell)
  rw [←Category.assoc,previousBottom_face,Category.assoc,agree,
    ←Category.assoc,literalOriginalShell_comm, Category.assoc]

/-- A genuinely finite tower erases into the original stage while
preserving every prescribed original face exactly. -/
theorem eraseFullTower {X : SSet.{u}} [SSet.KanComplex X] (k : Nat)
    (shell : (SSet.boundary.{u} 3).toSSet ⟶ X)
    (map : (Top.{u} k).toSSet ⟶ X)
    (agree : (Marked.{u} k).ι ≫ map = originalShell k ≫ shell) :
    ∃ out : (Top.{u} 0).toSSet ⟶ X, (Marked 0).ι ≫ out=originalShell 0 ≫ shell := by
  induction k with
  | zero => exact ⟨map,agree⟩
  | succ k ih =>
    obtain ⟨mid,hm⟩ := eraseOneStage k shell map agree
    exact ih mid hm

end
end SSet.NativeDescendantPairs
