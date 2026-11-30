module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantMarkedSuccessor

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {n : Nat}
open NativeSubdivisionCylinder
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instParametricNativeDescendantOriginalMaxLocalB1 (k : Nat) : LinearOrder (L n k) := stageOrder n k

def originalMax (k : Nat) (v : L n k) : Fin (n+1) := (originalSupport k v).sup id

theorem originalMax_eq_max {k : Nat} {v : L n k} (h : (originalSupport k v).Nonempty) :
    originalMax k v=(originalSupport k v).max' h := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    exact Finset.le_max' _ _ hx
  · exact Finset.le_sup (f := id) (Finset.max'_mem _ h)

theorem originalMax_zero (v : L n 0) : originalMax 0 v=v := by
  simp only [originalMax,originalSupport]
  exact Finset.sup_singleton

theorem originalMax_mono_on {k : Nat} {T : Finset (L n k)}
    (valid : supported Finset.univ k T) {x y : L n k} (hx : x∈T) (hy : y∈T) (le : x ≤ y) :
    originalMax k x ≤ originalMax k y := by
  classical
  cases k with
  | zero =>
    rw [originalMax_zero,originalMax_zero]
    exact le
  | succ k =>
    obtain ⟨W,⟨V,prev,chain⟩,sub⟩ := valid
    have cmp : childFace x ⊆ childFace y ∨ childFace y ⊆ childFace x :=
      chain.2.2 _ (sub hx) _ (sub hy)
    apply Finset.sup_mono
    exact originalSupport_parent_union (order_subset_of_comp cmp le)

theorem originalMax_last {k : Nat} {F : Finset (L n k)} (h : F.Nonempty)
    (valid : supported Finset.univ k F) :
    originalMax (k+1) F=originalMax k (F.max' h) := by
  have lastmem := Finset.max'_mem F h
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    change i∈F.biUnion (originalSupport k) at hi
    obtain ⟨v,hv,hi⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.le_sup (f := id) hi).trans
      (originalMax_mono_on valid hv lastmem (Finset.le_max' _ _ hv))
  · apply Finset.sup_mono
    intro i hi
    change i∈F.biUnion (originalSupport k)
    exact Finset.mem_biUnion.mpr ⟨_,lastmem,hi⟩

/-- Native original shell labelling of every marked physical grid. -/
def originalShell (k : Nat) : (Marked.{u} n k).toSSet ⟶ (SSet.boundary.{u} n).toSSet where
  app a := ↾fun p => by
    let q := p.val.val
    let f : Fin (a.unop.len+1) →o Fin (n+1) :=
      ⟨fun i => originalMax k (q.down i),fun i j h =>
        originalMax_mono_on p.val.property
          ((BoundedSourcePair.pointSupport_mem q _).mpr ⟨i,rfl⟩)
          ((BoundedSourcePair.pointSupport_mem q _).mpr ⟨j,rfl⟩) (q.down.monotone h)⟩
    refine ⟨stdSimplex.objMk f,?_⟩
    obtain ⟨deleted,face⟩ := p.property
    intro all
    obtain ⟨i,hi⟩ := all deleted
    have hs := originalSupport_in face ((BoundedSourcePair.pointSupport_mem q _).mpr ⟨i,rfl⟩)
    have mem : originalMax k (q.down i)∈originalSupport k (q.down i) := by
      rw [originalMax_eq_max hs.1]
      exact Finset.max'_mem _ _
    have avoid := hs.2 mem
    change originalMax k (q.down i)=deleted at hi
    rw [hi] at avoid
    simp at avoid
  naturality _ _ _ := rfl

end
end SSet.NativeParametricDescendantPairs
