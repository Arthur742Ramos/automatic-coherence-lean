module

public import Mathlib
public import AutomaticCoherence.NativeTrianglePhysicalShell
public import AutomaticCoherence.NativeSubdivisionRelativeTrack

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeTriangleDescendants
universe u
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instNativeTriangleStagePrismsLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k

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

/-- The ordinary last vertex of the actual successor stage. -/
def stageLast (k : Nat) : (Top.{u} (k+1)).toSSet ⟶ (Top.{u} k).toSSet :=
  toPreviousBottom k ≫ (PairAt k).bottomLast

def stageLastMarked (k : Nat) : (Marked.{u} (k+1)).toSSet ⟶ (Marked.{u} k).toSSet :=
  toPreviousBottomMarked k ≫ (PairAt k).markedLast

theorem stageLast_marked (k : Nat) :
    (Marked.{u} (k+1)).ι ≫ stageLast k = stageLastMarked k ≫ (Marked.{u} k).ι := by
  unfold stageLast stageLastMarked
  rfl

theorem stageLast_shell (k : Nat) :
    stageLastMarked.{u} k ≫ originalShell k = originalShell (k+1) := by
  unfold stageLastMarked
  rw [Category.assoc,←literalOriginalShell_comm,←Category.assoc]
  have inv : toPreviousBottomMarked.{u} k ≫ fromPreviousBottomMarked k = 𝟙 _ := rfl
  rw [inv,Category.id_comp]

/-- Iterated *literal* last-vertex projection, retaining its action on
the marked triangle throughout the entire finite erasure. -/
def toBase : (k : Nat) → (Top.{u} k).toSSet ⟶ (Top.{u} 0).toSSet
| 0 => 𝟙 _
| k+1 => stageLast k ≫ toBase k

def toBaseMarked : (k : Nat) → (Marked.{u} k).toSSet ⟶ (Marked.{u} 0).toSSet
| 0 => 𝟙 _
| k+1 => stageLastMarked k ≫ toBaseMarked k

theorem toBase_marked (k : Nat) :
    (Marked.{u} k).ι ≫ toBase k = toBaseMarked k ≫ (Marked.{u} 0).ι := by
  induction k with
  | zero => simp [toBase,toBaseMarked]
  | succ k ih => rw [toBase,toBaseMarked,←Category.assoc,stageLast_marked,Category.assoc,ih,Category.assoc]

theorem toBase_shell (k : Nat) :
    toBaseMarked.{u} k ≫ originalShell 0 = originalShell k := by
  induction k with
  | zero => simp [toBaseMarked]
  | succ k ih => rw [toBaseMarked,Category.assoc,ih,stageLast_shell]

structure EraseStage {X : SSet.{u}} (k : Nat) (shell : (SSet.boundary.{u} 2).toSSet ⟶ X)
    (map : (Top.{u} (k+1)).toSSet ⟶ X) where
  out : (Top.{u} k).toSSet ⟶ X
  H : orderedNerve.{u} ((PairAt k).BottomVertex×Fin 2) ⟶ X
  shell_eq : (Marked.{u} k).ι ≫ out=originalShell k ≫ shell
  start : OrdinalCarrierData.endpoint 0 ≫ H=fromPreviousBottom k ≫ map
  finish : OrdinalCarrierData.endpoint 1 ≫ H=(PairAt k).bottomLast ≫ out
  mark : (PairAt k).cancellationMarked.ι ≫ H=
    ((PairAt k).markedPrismProjection ≫ fromPreviousBottomMarked k) ≫ originalShell (k+1) ≫ shell

/-- One actual triangle subdivision is erased with its complete
geometric comparison diagram retained as a native simplicial prism. -/
theorem erase_stage {X : SSet.{u}} [SSet.KanComplex X] (k : Nat)
    (shell : (SSet.boundary.{u} 2).toSSet ⟶ X)
    (map : (Top.{u} (k+1)).toSSet ⟶ X)
    (agree : (Marked.{u} (k+1)).ι ≫ map = originalShell (k+1) ≫ shell) :
    Nonempty (EraseStage k shell map) := by
  have agree' : (PairAt k).BottomMarked.ι ≫ fromPreviousBottom k ≫ map =
      (PairAt k).markedLast ≫ originalShell k ≫ shell := by
    rw [←Category.assoc,previousBottom_face,Category.assoc,agree,
      ←Category.assoc,literalOriginalShell_comm,Category.assoc]
  obtain ⟨out,H,hout,bst,ben,bmarked⟩ := (PairAt k).eraseMarkedSubdivision_with_prism
    (fromPreviousBottom k ≫ map) (originalShell k ≫ shell) agree'
  refine ⟨⟨out,H,hout,bst,ben,?_⟩⟩
  rw [bmarked]
  have e := congrArg (fun F => (PairAt k).markedPrismProjection ≫ F ≫ shell)
    (literalOriginalShell_comm.{u} k).symm
  simpa only [Category.assoc] using e

/-- Iterated native cancellation with *every* actual relative prism
still available, one per finite subdivision level. -/
inductive EraseTower {X : SSet.{u}} (shell : (SSet.boundary.{u} 2).toSSet ⟶ X) :
    ∀ k, ((Top.{u} k).toSSet ⟶ X) → ((Top.{u} 0).toSSet ⟶ X) → Type (u+1)
| base (map) : EraseTower shell 0 map map
| succ {k map out} (stage : EraseStage k shell map)
      (rest : EraseTower shell k stage.out out) : EraseTower shell (k+1) map out

theorem erase_tower {X : SSet.{u}} [SSet.KanComplex X] (k : Nat)
    (shell : (SSet.boundary.{u} 2).toSSet ⟶ X)
    (map : (Top.{u} k).toSSet ⟶ X)
    (agree : (Marked.{u} k).ι ≫ map = originalShell k ≫ shell) :
    ∃ out : (Top.{u} 0).toSSet ⟶ X, (Marked.{u} 0).ι ≫ out=originalShell 0 ≫ shell ∧
      Nonempty (EraseTower shell k map out) := by
  induction k with
  | zero => exact ⟨map,agree,⟨.base map⟩⟩
  | succ k ih =>
    obtain ⟨step⟩ := erase_stage k shell map agree
    obtain ⟨out,hout,⟨rest⟩⟩ := ih step.out step.shell_eq
    exact ⟨out,hout,⟨.succ step rest⟩⟩

end
end SSet.NativeTriangleDescendants
