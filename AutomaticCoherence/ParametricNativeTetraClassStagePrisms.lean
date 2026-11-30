module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantOriginalTetrahedron
public import AutomaticCoherence.BoundedNativeSubdivisionRelativeTrack

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {m : Nat}
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instParametricNativeTetraClassStagePrismsLocalB1 (k : Nat) : LinearOrder (L (m+1) k) := stageOrder (m+1) k

/-- The ordinary last vertex of the actual successor stage. -/
def stageLast (k : Nat) : (Top.{u} (m+1) (k+1)).toSSet ⟶ (Top.{u} (m+1) k).toSSet :=
  toPreviousBottom k ≫ (PairAt (m+1) k).bottomLast

def stageLastMarked (k : Nat) : (Marked.{u} (m+1) (k+1)).toSSet ⟶ (Marked.{u} (m+1) k).toSSet :=
  toPreviousBottomMarked k ≫ (PairAt (m+1) k).markedLast

theorem stageLast_marked (k : Nat) :
    (Marked.{u} (m+1) (k+1)).ι ≫ stageLast (m:=m) k = stageLastMarked (m:=m) k ≫ (Marked.{u} (m+1) k).ι := by
  unfold stageLast stageLastMarked
  rfl

theorem stageLast_shell (k : Nat) :
    stageLastMarked.{u} (m:=m) k ≫ originalShell k = originalShell (k+1) := by
  unfold stageLastMarked
  rw [Category.assoc,←literalOriginalShell_comm,←Category.assoc]
  have inv : toPreviousBottomMarked.{u} (n:=m+1) k ≫ fromPreviousBottomMarked k = 𝟙 _ := rfl
  rw [inv,Category.id_comp]

/-- Iterated *literal* last-vertex projection, retaining its action on
the marked simplex throughout the entire finite erasure. -/
def toBase : (k : Nat) → (Top.{u} (m+1) k).toSSet ⟶ (Top.{u} (m+1) 0).toSSet
| 0 => 𝟙 _
| k+1 => stageLast (m:=m) k ≫ toBase k

def toBaseMarked : (k : Nat) → (Marked.{u} (m+1) k).toSSet ⟶ (Marked.{u} (m+1) 0).toSSet
| 0 => 𝟙 _
| k+1 => stageLastMarked (m:=m) k ≫ toBaseMarked k

theorem toBase_marked (k : Nat) :
    (Marked.{u} (m+1) k).ι ≫ toBase (m:=m) k = toBaseMarked (m:=m) k ≫ (Marked.{u} (m+1) 0).ι := by
  induction k with
  | zero => simp [toBase,toBaseMarked]
  | succ k ih => rw [toBase,toBaseMarked,←Category.assoc,stageLast_marked,Category.assoc,ih,Category.assoc]

theorem toBase_shell (k : Nat) :
    toBaseMarked.{u} (m:=m) k ≫ originalShell 0 = originalShell k := by
  induction k with
  | zero => simp [toBaseMarked]
  | succ k ih => rw [toBaseMarked,Category.assoc,ih,stageLast_shell]

structure EraseStage {X : SSet.{u}} (k : Nat) (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (map : (Top.{u} (m+1) (k+1)).toSSet ⟶ X) where
  out : (Top.{u} (m+1) k).toSSet ⟶ X
  H : orderedNerve.{u} ((PairAt (m+1) k).BottomVertex×Fin 2) ⟶ X
  shell_eq : (Marked.{u} (m+1) k).ι ≫ out=originalShell k ≫ shell
  start : OrdinalCarrierData.endpoint 0 ≫ H=fromPreviousBottom k ≫ map
  finish : OrdinalCarrierData.endpoint 1 ≫ H=(PairAt (m+1) k).bottomLast ≫ out
  mark : (PairAt (m+1) k).cancellationMarked.ι ≫ H=
    ((PairAt (m+1) k).markedPrismProjection ≫ fromPreviousBottomMarked k) ≫ originalShell (k+1) ≫ shell

/-- One actual subdivision is erased with its complete
geometric comparison diagram retained as a native simplicial prism. -/
theorem erase_stage {X : SSet.{u}} [SSet.KanComplex X] (k : Nat)
    (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (map : (Top.{u} (m+1) (k+1)).toSSet ⟶ X)
    (agree : (Marked.{u} (m+1) (k+1)).ι ≫ map = originalShell (k+1) ≫ shell) :
    Nonempty (EraseStage k shell map) := by
  have agree' : (PairAt (m+1) k).BottomMarked.ι ≫ fromPreviousBottom k ≫ map =
      (PairAt (m+1) k).markedLast ≫ originalShell k ≫ shell := by
    rw [←Category.assoc,previousBottom_face,Category.assoc,agree,
      ←Category.assoc,literalOriginalShell_comm,Category.assoc]
  obtain ⟨out,H,hout,bst,ben,bmarked⟩ := (PairAt (m+1) k).eraseMarkedSubdivision_with_prism
    (fromPreviousBottom k ≫ map) (originalShell k ≫ shell) agree'
  refine ⟨⟨out,H,hout,bst,ben,?_⟩⟩
  rw [bmarked]
  have e := congrArg (fun F => (PairAt (m+1) k).markedPrismProjection ≫ F ≫ shell)
    (literalOriginalShell_comm.{u} k).symm
  simpa only [Category.assoc] using e

/-- Iterated native cancellation with *every* actual relative prism
still available, one per finite subdivision level. -/
inductive EraseTower {X : SSet.{u}} (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X) :
    ∀ k, ((Top.{u} (m+1) k).toSSet ⟶ X) → ((Top.{u} (m+1) 0).toSSet ⟶ X) → Type (u+1)
| base (map) : EraseTower shell 0 map map
| succ {k map out} (stage : EraseStage k shell map)
      (rest : EraseTower shell k stage.out out) : EraseTower shell (k+1) map out

theorem erase_tower {X : SSet.{u}} [SSet.KanComplex X] (k : Nat)
    (shell : (SSet.boundary.{u} (m+1)).toSSet ⟶ X)
    (map : (Top.{u} (m+1) k).toSSet ⟶ X)
    (agree : (Marked.{u} (m+1) k).ι ≫ map = originalShell k ≫ shell) :
    ∃ out : (Top.{u} (m+1) 0).toSSet ⟶ X, (Marked.{u} (m+1) 0).ι ≫ out=originalShell 0 ≫ shell ∧
      Nonempty (EraseTower shell k map out) := by
  induction k with
  | zero => exact ⟨map,agree,⟨.base map⟩⟩
  | succ k ih =>
    obtain ⟨step⟩ := erase_stage k shell map agree
    obtain ⟨out,hout,⟨rest⟩⟩ := ih step.out step.shell_eq
    exact ⟨out,hout,⟨.succ step rest⟩⟩

end
end SSet.NativeParametricDescendantPairs
