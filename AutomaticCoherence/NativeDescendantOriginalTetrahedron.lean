module

public import Mathlib
public import AutomaticCoherence.NativeDescendantPhysicalShell

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeDescendantPairs
universe u
open NativeSubdivisionCylinder SimplexCategory

noncomputable section
local instance instNativeDescendantOriginalTetrahedronLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k
local instance instNativeDescendantOriginalTetrahedronLocal1 : Fintype (L 0) := inferInstanceAs (Fintype (Fin 4))

def originalTetrahedron : Δ[3] ⟶ (Top.{u} 0).toSSet where
  app _ := ↾fun q => ⟨ULift.up (stdSimplex.objEquiv q).toOrderHom,⟨Finset.univ,rfl,Finset.subset_univ _⟩⟩
  naturality _ _ _ := rfl

def originalTetrahedronShell : (SSet.boundary.{u} 3).toSSet ⟶ (Marked.{u} 0).toSSet where
  app a := ↾fun p => ⟨originalTetrahedron.app a p.val,by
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

theorem originalTetrahedronShell_natural :
    originalTetrahedronShell.{u} ≫ (Marked 0).ι =
      (SSet.boundary 3).ι ≫ originalTetrahedron := rfl

theorem originalTetrahedronShell_identity :
    originalTetrahedronShell.{u} ≫ originalShell 0=𝟙 _ := by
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

/-- A corrected finite physical grid map with the prescribed original
shell yields an actual unrefined native tetrahedron with exactly that shell. -/
theorem erasePhysicalTet {X : SSet.{u}} [SSet.KanComplex X] {k : Nat}
    {G : C((SimplexCategory.mk 3).toTopObj,X.fatRealization)}
    {F : Fin 4 → (StdBlockSimplex.{u} 2 ⟶ X)}
    (D : ExactFacetSubdivisionTags X 2 k G F)
    (geom : ∀ (i : Fin 4) (p : (SimplexCategory.mk 2).toTopObj),
      G (toTopMap (SimplexCategory.δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} 2 p))
    (shell : (SSet.boundary.{u} 3).toSSet ⟶ X)
    (facets : ∀ i, standardCofaceToBoundary i ≫ shell=F i) :
    ∃ actual : Δ[3] ⟶ X, (SSet.boundary 3).ι ≫ actual=shell := by
  obtain ⟨top,ht⟩ := D.carrierCorrectedGrid geom shell facets
  have agree : (Marked.{u} (k+1+1)).ι ≫ (actualGrid k ≫ top) =
      originalShell (k+1+1) ≫ shell := by
    rw [←Category.assoc,actualGrid_boundary,Category.assoc,ht,
      ←Category.assoc,actualBoundaryGrid_canonical D geom]
  obtain ⟨base,hb⟩ := eraseFullTower (k+1+1) shell (actualGrid k ≫ top) agree
  refine ⟨originalTetrahedron ≫ base,?_⟩
  rw [←Category.assoc,←originalTetrahedronShell_natural,
    Category.assoc,hb,←Category.assoc,originalTetrahedronShell_identity,Category.id_comp]

end
end SSet.NativeDescendantPairs
