module

public import Mathlib
public import AutomaticCoherence.NativeIntervalOriginalMax

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeIntervalDescendants
universe u
open NativeSubdivisionCylinder SimplexCategory

noncomputable section
local instance instNativeIntervalUnrefinedLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k
local instance instNativeIntervalUnrefinedLocal1 : Fintype (L 0) := inferInstanceAs (Fintype (Fin 2))

def originalInterval : Δ[1] ⟶ (Top.{u} 0).toSSet where
  app _ := ↾fun q => ⟨ULift.up (stdSimplex.objEquiv q).toOrderHom,⟨Finset.univ,rfl,Finset.subset_univ _⟩⟩
  naturality _ _ _ := rfl

def originalIntervalShell : (SSet.boundary.{u} 1).toSSet ⟶ (Marked.{u} 0).toSSet where
  app a := ↾fun p => ⟨originalInterval.app a p.val,by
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

theorem originalIntervalShell_natural :
    originalIntervalShell.{u} ≫ (Marked 0).ι =
      (SSet.boundary 1).ι ≫ originalInterval := rfl

theorem originalIntervalShell_identity :
    originalIntervalShell.{u} ≫ originalShell 0=𝟙 _ := by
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
end SSet.NativeIntervalDescendants
