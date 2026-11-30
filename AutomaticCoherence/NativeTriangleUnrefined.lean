module

public import Mathlib
public import AutomaticCoherence.NativeTriangleOriginalMax

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeTriangleDescendants
universe u
open NativeSubdivisionCylinder SimplexCategory

noncomputable section
local instance instNativeTriangleUnrefinedLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k
local instance instNativeTriangleUnrefinedLocal1 : Fintype (L 0) := inferInstanceAs (Fintype (Fin 3))

def originalTriangle : Δ[2] ⟶ (Top.{u} 0).toSSet where
  app _ := ↾fun q => ⟨ULift.up (stdSimplex.objEquiv q).toOrderHom,⟨Finset.univ,rfl,Finset.subset_univ _⟩⟩
  naturality _ _ _ := rfl

def originalTriangleShell : (SSet.boundary.{u} 2).toSSet ⟶ (Marked.{u} 0).toSSet where
  app a := ↾fun p => ⟨originalTriangle.app a p.val,by
    classical
    have notAll : ¬Function.Surjective (stdSimplex.objEquiv p.val).toOrderHom := p.property
    unfold Function.Surjective at notAll
    push_neg at notAll
    obtain ⟨j,hj⟩ := notAll
    refine ⟨j,{j}ᶜ,rfl,?_⟩
    intro i hi
    obtain ⟨t,ht⟩ := (SourcePair.pointSupport_mem _ i).mp hi
    simp only [Finset.mem_compl,Finset.mem_singleton]
    intro eq
    exact hj t (ht.trans (Finset.mem_singleton.mp eq))⟩
  naturality _ _ _ := rfl

theorem originalTriangleShell_natural :
    originalTriangleShell.{u} ≫ (Marked 0).ι =
      (SSet.boundary 2).ι ≫ originalTriangle := rfl

theorem originalTriangleShell_identity :
    originalTriangleShell.{u} ≫ originalShell 0=𝟙 _ := by
  apply NatTrans.ext
  funext a
  ext p
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change originalMax 0 ((stdSimplex.objEquiv p.val).toOrderHom i) = (stdSimplex.objEquiv p.val).toOrderHom i
  exact originalMax_zero ((stdSimplex.objEquiv p.val).toOrderHom i)


end
end SSet.NativeTriangleDescendants
