module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantOrder

@[expose] public section

open CategoryTheory Opposite
namespace SSet.NativeParametricDescendantPairs
universe u
variable {n : Nat}
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instParametricNativeDescendantSuccessorLocalB1 (k : Nat) : LinearOrder (L n k) := stageOrder n k

abbrev Top (n k : Nat) : (orderedNerve.{u} (L n k)).Subcomplex := (PairAt n k).topComplex
abbrev Marked (n k : Nat) : (Top.{u} n k).toSSet.Subcomplex := (PairAt n k).topMarked
abbrev Bottom (n k : Nat) := orderedNerve.{u} (PairAt n k).BottomVertex
abbrev BottomMarked (n k : Nat) : (Bottom.{u} n k).Subcomplex := (PairAt n k).BottomMarked

abbrev childFace {k : Nat} (x : L n (k+1)) : Finset (L n k) := x

theorem simplexParent {k : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (Top.{u} n (k+1)).toSSet.obj a) :
    ∃ W : Finset (L n k), Descendant Finset.univ k W ∧
      (∀ i, (childFace (p.val.down i)).Nonempty ∧ childFace (p.val.down i) ⊆ W) ∧
      ∀ i j, childFace (p.val.down i) ⊆ childFace (p.val.down j) ∨ childFace (p.val.down j) ⊆ childFace (p.val.down i) := by
  obtain ⟨V,⟨W,hw,chain⟩,sub⟩ := p.property
  have hp (i : Fin (a.unop.len+1)) : p.val.down i∈V :=
    sub ((BoundedSourcePair.pointSupport_mem p.val _).mpr ⟨i,rfl⟩)
  exact ⟨W,hw,fun i => chain.2.1 _ (hp i),fun i j => chain.2.2 _ (hp i) _ (hp j)⟩

/-- Actual successor grid regarded as the ordered face-poset subdivision
of the previous grid. The finite label set at a vertex is untouched. -/
noncomputable def toPreviousBottom (k : Nat) : (Top.{u} n (k+1)).toSSet ⟶ Bottom n k where
  app a := ↾fun p => by
    have par := simplexParent p
    have ne (i : Fin (a.unop.len+1)) : (childFace (p.val.down i)).Nonempty :=
      (par.choose_spec.2.1 i).1
    have valid (i : Fin (a.unop.len+1)) : (PairAt n k).allowed (p.val.down i) :=
      ⟨par.choose,par.choose_spec.1,(par.choose_spec.2.1 i).2⟩
    refine ULift.up ⟨fun i => ⟨⟨p.val.down i,ne i⟩,valid i⟩,?_⟩
    intro i j e
    exact order_subset_of_comp (par.choose_spec.2.2 i j) (p.val.down.monotone e)
  naturality _ _ _ := rfl

theorem bottomSlots_supported {k : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (Bottom.{u} n k).obj a) (S : Finset (Fin (n+1)))
    (h : supported S k ((p.down (Fin.last a.unop.len)).val.val))
    (q : (orderedNerve.{u} (L n (k+1))).obj a)
    (eq : ∀ i, q.down i=(p.down i).val.val) :
    supported S (k+1) (BoundedSourcePair.pointSupport q) := by
  classical
  obtain ⟨W,hw,sub⟩ := h
  have ne : (BoundedSourcePair.pointSupport q).Nonempty :=
    ⟨q.down 0,(BoundedSourcePair.pointSupport_mem q _).mpr ⟨0,rfl⟩⟩
  refine ⟨BoundedSourcePair.pointSupport q,⟨W,hw,ne,?_,?_⟩,Finset.Subset.rfl⟩
  · intro A hA
    obtain ⟨i,hi⟩ := (BoundedSourcePair.pointSupport_mem q A).mp hA
    rw [eq] at hi
    rw [←hi]
    have le : (p.down i).val.val⊆(p.down (Fin.last a.unop.len)).val.val :=
      p.down.monotone (Fin.le_last i)
    exact ⟨(p.down i).val.property,le.trans sub⟩
  · intro A hA B hB
    obtain ⟨i,hi⟩ := (BoundedSourcePair.pointSupport_mem q A).mp hA
    obtain ⟨j,hj⟩ := (BoundedSourcePair.pointSupport_mem q B).mp hB
    rw [eq] at hi hj
    rw [←hi,←hj]
    exact (le_total i j).imp (fun h => p.down.monotone h) (fun h => p.down.monotone h)

noncomputable def fromPreviousBottom (k : Nat) : Bottom.{u} n k ⟶ (Top n (k+1)).toSSet where
  app a := ↾fun p => by
    let q : (orderedNerve.{u} (L n (k+1))).obj a :=
      ULift.up ⟨fun i => (p.down i).val.val,fun _ _ h => subset_order (p.down.monotone h)⟩
    exact ⟨q,bottomSlots_supported p Finset.univ (p.down (Fin.last a.unop.len)).property q (fun _ => rfl)⟩
  naturality _ _ _ := rfl

theorem previousBottom_iso (k : Nat) :
    toPreviousBottom.{u} (n:=n) k ≫ fromPreviousBottom k = 𝟙 _ ∧
      fromPreviousBottom.{u} (n:=n) k ≫ toPreviousBottom k = 𝟙 _ := ⟨rfl,rfl⟩

end
end SSet.NativeParametricDescendantPairs
