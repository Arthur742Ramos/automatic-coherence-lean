module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantOriginalSupport

@[expose] public section

open CategoryTheory Opposite
namespace SSet.NativeParametricDescendantPairs
universe u
variable {n : Nat}
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instParametricNativeDescendantMarkedSuccessorLocalB1 (k : Nat) : LinearOrder (L n k) := stageOrder n k

theorem lastChild_is_marked {k : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (Marked.{u} n (k+1)).toSSet.obj a) :
    (toPreviousBottom k).app a p.val∈(BottomMarked n k).obj a := by
  obtain ⟨i,W,⟨V,prev,chain⟩,sub⟩ := p.property
  let last := Fin.last a.unop.len
  have hv : p.val.val.down last∈W :=
    sub ((BoundedSourcePair.pointSupport_mem p.val.val _).mpr ⟨last,rfl⟩)
  exact ⟨i,V,prev,(chain.2.1 _ hv).2⟩

def toPreviousBottomMarked (k : Nat) :
    (Marked.{u} n (k+1)).toSSet ⟶ (BottomMarked n k).toSSet where
  app a := ↾fun p => ⟨(toPreviousBottom k).app a p.val,lastChild_is_marked p⟩
  naturality _ _ _ := rfl

theorem markedFromBottom {k : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (BottomMarked.{u} n k).toSSet.obj a) :
    (fromPreviousBottom k).app a p.val∈(Marked n (k+1)).obj a := by
  let q := ((fromPreviousBottom k).app a p.val).val
  obtain ⟨i,W,prior,sub⟩ := p.property
  have ne : (BoundedSourcePair.pointSupport q).Nonempty :=
    ⟨q.down 0,(BoundedSourcePair.pointSupport_mem q _).mpr ⟨0,rfl⟩⟩
  refine ⟨i,BoundedSourcePair.pointSupport q,⟨W,prior,ne,?_,?_⟩,Finset.Subset.rfl⟩
  · intro A hA
    obtain ⟨j,hj⟩ := (BoundedSourcePair.pointSupport_mem q A).mp hA
    have hj' : (p.val.down j).val.val=A := hj
    rw [←hj']
    have lo : (p.val.down j).val.val⊆(p.val.down (Fin.last a.unop.len)).val.val :=
      p.val.down.monotone (Fin.le_last j)
    exact ⟨(p.val.down j).val.property,lo.trans sub⟩
  · intro A hA B hB
    obtain ⟨i,hi⟩ := (BoundedSourcePair.pointSupport_mem q A).mp hA
    obtain ⟨j,hj⟩ := (BoundedSourcePair.pointSupport_mem q B).mp hB
    have hi' : (p.val.down i).val.val=A := hi
    have hj' : (p.val.down j).val.val=B := hj
    rw [←hi',←hj']
    exact (le_total i j).imp (fun e => p.val.down.monotone e) (fun e => p.val.down.monotone e)

def fromPreviousBottomMarked (k : Nat) :
    (BottomMarked.{u} n k).toSSet ⟶ (Marked n (k+1)).toSSet where
  app a := ↾fun p => ⟨(fromPreviousBottom k).app a p.val,markedFromBottom p⟩
  naturality _ _ _ := rfl

theorem previousBottomMarked_iso (k : Nat) :
    toPreviousBottomMarked.{u} (n:=n) k ≫ fromPreviousBottomMarked k = 𝟙 _ ∧
      fromPreviousBottomMarked.{u} (n:=n) k ≫ toPreviousBottomMarked k = 𝟙 _ := ⟨rfl,rfl⟩

theorem previousBottom_face (k : Nat) :
    (BottomMarked.{u} n k).ι ≫ fromPreviousBottom k =
      fromPreviousBottomMarked k ≫ (Marked n (k+1)).ι := rfl

end
end SSet.NativeParametricDescendantPairs
