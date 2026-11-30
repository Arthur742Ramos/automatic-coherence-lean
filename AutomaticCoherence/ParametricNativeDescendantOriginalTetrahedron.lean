module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantPhysicalShell

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {m : Nat}
open NativeSubdivisionCylinder SimplexCategory

noncomputable section
local instance instParametricNativeDescendantOriginalTetrahedronLocalB1 (k : Nat) : LinearOrder (L (m+1) k) := stageOrder (m+1) k
local instance instParametricNativeDescendantOriginalTetrahedronLocal1 : Fintype (L (m+1) 0) := inferInstanceAs (Fintype (Fin (m+2)))

def originalSimplex : Δ[m+1] ⟶ (Top.{u} (m+1) 0).toSSet where
  app _ := ↾fun q => ⟨ULift.up (stdSimplex.objEquiv q).toOrderHom,⟨Finset.univ,rfl,Finset.subset_univ _⟩⟩
  naturality _ _ _ := rfl

def originalSimplexShell : (SSet.boundary.{u} (m+1)).toSSet ⟶ (Marked.{u} (m+1) 0).toSSet where
  app a := ↾fun p => ⟨originalSimplex.app a p.val,by
    classical
    have notAll : ¬Function.Surjective (stdSimplex.objEquiv p.val).toOrderHom := p.property
    unfold Function.Surjective at notAll
    push_neg at notAll
    obtain ⟨j,hj⟩ := notAll
    refine ⟨j,{j}ᶜ,rfl,?_⟩
    intro i hi
    obtain ⟨t,ht⟩ := (BoundedSourcePair.pointSupport_mem _ i).mp hi
    simp only [Finset.mem_compl,Finset.mem_singleton]
    intro eq
    exact hj t (ht.trans (Finset.mem_singleton.mp eq))⟩
  naturality _ _ _ := rfl

theorem originalSimplexShell_natural :
    originalSimplexShell.{u} ≫ (Marked (m+1) 0).ι =
      (SSet.boundary (m+1)).ι ≫ originalSimplex := rfl

theorem originalSimplexShell_identity :
    originalSimplexShell.{u} (m:=m) ≫ originalShell 0=𝟙 _ := by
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
end SSet.NativeParametricDescendantPairs
