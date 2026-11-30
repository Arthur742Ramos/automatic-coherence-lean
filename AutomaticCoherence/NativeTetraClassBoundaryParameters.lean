module

public import Mathlib
public import AutomaticCoherence.NativeTetraClassFacetParameters

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
namespace SSet.NativeDescendantPairs
universe u
open NativeSubdivisionCylinder SimplexCategory FacetTracked

noncomputable section
local instance instNativeTetraClassBoundaryParametersLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k

abbrev P := (mk 3).toTopObj
abbrev A := simplexCoordinateBoundary 3

def stageBoundaryInc (k : Nat) :
    C(SSet.nnToTop.obj (Marked.{u} (k+1)).toSSet,SSet.nnToTop.obj (Top.{u} (k+1)).toSSet) :=
  (SSet.nnToTop.map (Marked.{u} (k+1)).ι).hom

theorem stage_boundary_iff (k : Nat) (p : SSet.nnToTop.obj (Top.{u} (k+1)).toSSet) :
    stageHomeomorph k p ∈ A ↔ p ∈ Set.range (stageBoundaryInc k) := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨q,hq⟩ := (stage_facet_iff k p i).mp hi
    refine ⟨SSet.nnToTop.map (stageFacetIntoMarked (k+1) i) q,?_⟩
    have e : stageFacetIntoMarked.{u} (k+1) i ≫ (Marked.{u} (k+1)).ι =
        (stageFacet.{u} (k+1) i).ι := rfl
    have E := congrArg (fun f => SSet.nnToTop.map f q) e
    simp only [Functor.map_comp] at E
    exact E.trans hq
  · rintro ⟨q,rfl⟩
    obtain ⟨d,F,w,rfl⟩ := (Marked.{u} (k+1)).toSSet.exists_characteristic_preimage q
    obtain ⟨i,hi⟩ := F.property
    let v := (stageFacet.{u} (k+1) i).toSSet.characteristicMapAt (mk d) ⟨F.val,hi⟩ w
    have vq : SSet.nnToTop.map (stageFacet.{u} (k+1) i).ι v =
        stageBoundaryInc k ((Marked.{u} (k+1)).toSSet.characteristicMapAt _ F w) := by
      unfold stageBoundaryInc
      change SSet.nnToTop.map (stageFacet.{u} (k+1) i).ι
        ((stageFacet.{u} (k+1) i).toSSet.characteristicMapAt _ ⟨F.val,hi⟩ w) =
        SSet.nnToTop.map (Marked.{u} (k+1)).ι ((Marked.{u} (k+1)).toSSet.characteristicMapAt _ F w)
      rw [characteristicMapAt_map,characteristicMapAt_map]
      rfl
    exact ⟨i,by rw [←vq]; exact stageHomeomorph_on_facet k i v⟩

def stageBoundaryHomeomorph (k : Nat) :
    SSet.nnToTop.obj (Marked.{u} (k+1)).toSSet ≃ₜ A := by
  let B := stageBoundaryInc.{u} k
  let H := stageHomeomorph.{u} k
  let f (q : SSet.nnToTop.obj (Marked.{u} (k+1)).toSSet) : A :=
    ⟨H (B q),(stage_boundary_iff k (B q)).mpr (Set.mem_range_self _)⟩
  have emb := (Marked.{u} (k+1)).realization_closedEmbedding.isEmbedding
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact emb.injective (H.injective (congrArg Subtype.val h))
    · intro x
      have h : H (H.symm x.val)∈A := (H.apply_symm_apply x.val).symm ▸ x.property
      obtain ⟨y,hy⟩ := (stage_boundary_iff k (H.symm x.val)).mp h
      exact ⟨y,Subtype.ext ((congrArg H hy).trans (H.apply_symm_apply _))⟩
  let E := Equiv.ofBijective f bij
  refine ⟨E,(H.continuous.comp B.continuous).subtype_mk _,?_⟩
  apply emb.isInducing.continuous_iff.mpr
  convert H.symm.continuous.comp continuous_subtype_val using 1
  funext q
  exact H.injective ((congrArg Subtype.val (E.apply_symm_apply q)).trans (H.apply_symm_apply _).symm)

theorem stageBoundaryHomeomorph_comm (k : Nat) (x : A) :
    stageBoundaryInc.{u} k ((stageBoundaryHomeomorph.{u} k).symm x) =
      (stageHomeomorph.{u} k).symm x.val := by
  apply (stageHomeomorph.{u} k).injective
  rw [(stageHomeomorph.{u} k).apply_symm_apply]
  exact congrArg Subtype.val ((stageBoundaryHomeomorph.{u} k).apply_symm_apply x)

theorem inverse_marked : (Marked.{u} 0).ι ≫ originalTetrahedronInverse =
    originalShell 0 ≫ (SSet.boundary.{u} 3).ι := by
  apply NatTrans.ext
  funext a
  ext p
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change p.val.val.down j=originalMax 0 (p.val.val.down j)
  exact (originalMax_zero _).symm

theorem toBase_originalShell (k : Nat) :
    (Marked.{u} k).ι ≫ toBase k ≫ originalTetrahedronInverse =
      originalShell k ≫ (SSet.boundary.{u} 3).ι := by
  rw [←Category.assoc,toBase_marked,Category.assoc,inverse_marked,←Category.assoc,toBase_shell]

/-- The end reparametrization's lift on the physical boundary is
exactly the realization of the canonical native shell map. -/
theorem endParameter_boundary (k : Nat) (x : A) :
    (endParameter.{u} k).boundary x =
      (standardThinBoundaryHomeomorph.{u} 3)
        (SSet.nnToTop.map (originalShell (k+1)) ((stageBoundaryHomeomorph.{u} k).symm x)) := by
  apply Subtype.ext
  let y := (stageBoundaryHomeomorph.{u} k).symm x
  change standardThinProjection.{u} 3 (SSet.nnToTop.map (toBase.{u} (k+1) ≫ originalTetrahedronInverse)
    ((stageHomeomorph.{u} k).symm x.val)) =
    standardThinProjection.{u} 3 (SSet.nnToTop.map (SSet.boundary.{u} 3).ι
      (SSet.nnToTop.map (originalShell (k+1)) y))
  rw [←stageBoundaryHomeomorph_comm k x]
  apply congrArg (standardThinProjection.{u} 3)
  have e := congrArg (fun f => SSet.nnToTop.map f y) (toBase_originalShell.{u} (k+1))
  simp only [Functor.map_comp] at e ⊢
  exact e

end
end SSet.NativeDescendantPairs
