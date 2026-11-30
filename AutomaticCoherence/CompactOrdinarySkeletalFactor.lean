module

public import Mathlib
public import AutomaticCoherence.FatSkeletalLeftBase

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

private theorem bounded_nonDegenerate_dimensions (X : SSet.{u}) [Finite (InteriorCellLabel X)] :
    ∃ N : Nat, ∀ (d : Nat), X.nonDegenerate d → d ≤ N := by
  classical
  letI : Fintype (InteriorCellLabel X) := Fintype.ofFinite _
  let N := Finset.univ.sup (fun c : InteriorCellLabel X => c.1)
  exact ⟨N,fun d x => Finset.le_sup (f := fun c : InteriorCellLabel X => c.1)
    (Finset.mem_univ ⟨d,x⟩)⟩

private theorem subcomplex_below_nativeSkeleton {X : SSet.{u}} (A : X.Subcomplex)
    (N : Nat) (bound : ∀ d, A.toSSet.nonDegenerate d → d ≤ N) :
    A ≤ X.nativeSkeleton N := by
  intro a x h
  let z : A.toSSet.obj a := ⟨x,h⟩
  obtain ⟨k,g,_,y,e⟩ := A.toSSet.exists_nonDegenerate (n := a.unop.len) z
  refine ⟨k,bound k y,g,y.val.val,?_⟩
  exact (congrArg Subtype.val e).symm

private def subcomplexMapOfLE {X : SSet.{u}} {A B : X.Subcomplex} (h : A ≤ B) :
    A.toSSet ⟶ B.toSSet where
  app a := ↾fun x => ⟨x.val,h a x.property⟩
  naturality _ _ _ := rfl

private theorem subcomplexMapOfLE_triangle {X : SSet.{u}} {A B : X.Subcomplex} (h : A ≤ B) :
    subcomplexMapOfLE h ≫ B.ι = A.ι := by
  ext a x
  rfl

/-- Compact maps into an arbitrary actual thin realization factor
through one finite-dimensional honest skeleton. Compact finite-cell
support is used, not an assumption that an open-star cover is finite. -/
theorem compact_continuous_factors_nativeSkeleton (X : SSet.{u})
    {T : Type v} [TopologicalSpace T] [CompactSpace T]
    (f : C(T,SSet.nnToTop.obj X)) :
    ∃ (N : Nat) (g : C(T,X.ThinStage N)),
      ∀ x, SSet.nnToTop.map (X.nativeSkeleton N).ι (g x)=f x := by
  obtain ⟨A,finite,_,⟨g,ge,_⟩⟩ := X.compact_continuous_factors_finite_subcomplex f ∅ isCompact_empty
  letI : Finite (InteriorCellLabel A.toSSet) := finite
  obtain ⟨N,bound⟩ := bounded_nonDegenerate_dimensions A.toSSet
  let i := subcomplexMapOfLE (subcomplex_below_nativeSkeleton A N bound)
  refine ⟨N,(SSet.nnToTop.map i).hom.comp g,?_⟩
  intro x
  have hI : i ≫ (X.nativeSkeleton N).ι=A.ι := subcomplexMapOfLE_triangle _
  change SSet.nnToTop.map (X.nativeSkeleton N).ι (SSet.nnToTop.map i (g x))=f x
  exact (congrFun (congrArg (fun mp => mp.hom) (SSet.nnToTop.map_comp i (X.nativeSkeleton N).ι)).symm (g x)).trans
    (by rw [hI]; exact ge x)

end SSet
