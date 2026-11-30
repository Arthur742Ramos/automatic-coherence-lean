module

public import Mathlib
public import AutomaticCoherence.ParametricNativeDescendantPhysicalTetrahedron

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeParametricDescendantPairs
universe u
variable {m : Nat}
open NativeSubdivisionCylinder
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

noncomputable section
local instance instParametricNativeDescendantPhysicalShellLocalB1 (k : Nat) : LinearOrder (L (m+1) k) := stageOrder (m+1) k

theorem actualBoundaryGrid_canonical {X : SSet.{u}} {k : Nat}
    {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
    {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)}
    (D : ExactFacetSubdivisionTags X m k G F)
    (geom : ∀ (i : Fin (m+2)) (p : (SimplexCategory.mk m).toTopObj),
      G (toTopMap (SimplexCategory.δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} m p)) :
    actualBoundaryGrid.{u} (m:=m) k ≫ (OrdinalCarrierData.endpoint 1 ≫ D.carrierPrism geom)
      = originalShell (k+1+1) := by
  classical
  apply NatTrans.ext
  funext a
  ext p
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  let actual := (actualBoundaryGrid (m:=m) k).app a p
  let face := ((toPreviousBottomMarked (k+1)).app a p).val.down i
  change (stdSimplex.objEquiv ((OrdinalCarrierData.endpoint 1 ≫ D.carrierPrism geom).app a actual).val).toOrderHom i =
    originalMax (k+1+1) face.val.val
  rw [D.carrierPrism_end_vertex geom actual i]
  let C : Finset (Fin (m+2)) := Finset.univ.filter
    (fun j => ∃ v∈activeFaceSet face, 0 < v.coord.val j)
  have he : C=originalSupport (k+1+1) face.val.val := by
    ext j
    change (j∈C ↔ j∈face.val.val.biUnion (originalSupport (k+1)))
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,positive⟩
      have mem := (mem_activeFaceSet face v).mp hv
      have positive' : 0<(v.coord.val j : ℝ) := by exact_mod_cast positive
      rw [v.coord_eq] at positive'
      exact ⟨v.val,mem,(originalSupport_geometric face.property mem j).mpr positive'⟩
    · rintro ⟨v,hv,mem⟩
      let V := activeFaceEmbedding face ⟨v,hv⟩
      refine ⟨V,(mem_activeFaceSet face V).mpr hv,?_⟩
      have positive := (originalSupport_geometric face.property hv j).mp mem
      rw [show 0 < V.coord.val j ↔ 0<(V.coord.val j : ℝ) from Iff.rfl,V.coord_eq]
      exact positive
  have neC : C.Nonempty := by
    obtain ⟨v,hv⟩ := face.val.property
    have ne := (originalSupport_in face.property hv).1
    obtain ⟨j,hj⟩ := ne
    refine ⟨j,?_⟩
    rw [he]
    exact Finset.mem_biUnion.mpr ⟨v,hv,hj⟩
  change C.max' neC=originalMax (k+1+1) face.val.val
  have ne : (originalSupport (k+1+1) face.val.val).Nonempty := he ▸ neC
  rw [originalMax_eq_max ne]
  congr 1

end
end SSet.NativeParametricDescendantPairs
