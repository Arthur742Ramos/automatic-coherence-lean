module

public import Mathlib
public import AutomaticCoherence.ParametricNativeTetraClassFacetParameters

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
namespace SSet.NativeParametricDescendantPairs
universe u
variable {m : Nat}
open NativeSubdivisionCylinder SimplexCategory FacetTracked

noncomputable section
local instance instParametricNativeTetraClassBoundaryParametersLocalB1 (k : Nat) : LinearOrder (L (m+1) k) := stageOrder (m+1) k

abbrev P (m : Nat) := (mk (m+1)).toTopObj
abbrev A (m : Nat) := simplexCoordinateBoundary (m+1)

def stageBoundaryInc (k : Nat) :
    C(SSet.nnToTop.obj (Marked.{u} (m+1) (k+1)).toSSet,SSet.nnToTop.obj (Top.{u} (m+1) (k+1)).toSSet) :=
  (SSet.nnToTop.map (Marked.{u} (m+1) (k+1)).ι).hom

theorem stage_boundary_iff (k : Nat) (p : SSet.nnToTop.obj (Top.{u} (m+1) (k+1)).toSSet) :
    stageHomeomorph (m:=m) k p ∈ (A m) ↔ p ∈ Set.range (stageBoundaryInc (m:=m) k) := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨q,hq⟩ := (stage_facet_iff k p i).mp hi
    refine ⟨SSet.nnToTop.map (stageFacetIntoMarked (m:=m) (k+1) i) q,?_⟩
    have e : stageFacetIntoMarked.{u} (m:=m) (k+1) i ≫ (Marked.{u} (m+1) (k+1)).ι =
        (stageFacet.{u} (m:=m) (k+1) i).ι := rfl
    have E := congrArg (fun f => SSet.nnToTop.map f q) e
    simp only [Functor.map_comp] at E
    exact E.trans hq
  · rintro ⟨q,rfl⟩
    obtain ⟨d,F,w,rfl⟩ := (Marked.{u} (m+1) (k+1)).toSSet.exists_characteristic_preimage q
    obtain ⟨i,hi⟩ := F.property
    let v := (stageFacet.{u} (m:=m) (k+1) i).toSSet.characteristicMapAt (mk d) ⟨F.val,hi⟩ w
    have vq : SSet.nnToTop.map (stageFacet.{u} (m:=m) (k+1) i).ι v =
        stageBoundaryInc (m:=m) k ((Marked.{u} (m+1) (k+1)).toSSet.characteristicMapAt _ F w) := by
      unfold stageBoundaryInc
      change SSet.nnToTop.map (stageFacet.{u} (m:=m) (k+1) i).ι
        ((stageFacet.{u} (m:=m) (k+1) i).toSSet.characteristicMapAt _ ⟨F.val,hi⟩ w) =
        SSet.nnToTop.map (Marked.{u} (m+1) (k+1)).ι ((Marked.{u} (m+1) (k+1)).toSSet.characteristicMapAt _ F w)
      rw [characteristicMapAt_map,characteristicMapAt_map]
      rfl
    exact ⟨i,by rw [←vq]; exact stageHomeomorph_on_facet k i v⟩

def stageBoundaryHomeomorph (k : Nat) :
    SSet.nnToTop.obj (Marked.{u} (m+1) (k+1)).toSSet ≃ₜ (A m) := by
  let B := stageBoundaryInc.{u} (m:=m) k
  let H := stageHomeomorph.{u} (m:=m) k
  let f (q : SSet.nnToTop.obj (Marked.{u} (m+1) (k+1)).toSSet) : (A m) :=
    ⟨H (B q),(stage_boundary_iff k (B q)).mpr (Set.mem_range_self _)⟩
  have emb := (Marked.{u} (m+1) (k+1)).realization_closedEmbedding.isEmbedding
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact emb.injective (H.injective (congrArg Subtype.val h))
    · intro x
      have h : H (H.symm x.val)∈(A m) := (H.apply_symm_apply x.val).symm ▸ x.property
      obtain ⟨y,hy⟩ := (stage_boundary_iff k (H.symm x.val)).mp h
      exact ⟨y,Subtype.ext ((congrArg H hy).trans (H.apply_symm_apply _))⟩
  let E := Equiv.ofBijective f bij
  refine ⟨E,(H.continuous.comp B.continuous).subtype_mk _,?_⟩
  apply emb.isInducing.continuous_iff.mpr
  convert H.symm.continuous.comp continuous_subtype_val using 1
  funext q
  exact H.injective ((congrArg Subtype.val (E.apply_symm_apply q)).trans (H.apply_symm_apply _).symm)

theorem stageBoundaryHomeomorph_comm (k : Nat) (x : (A m)) :
    stageBoundaryInc.{u} (m:=m) k ((stageBoundaryHomeomorph.{u} (m:=m) k).symm x) =
      (stageHomeomorph.{u} (m:=m) k).symm x.val := by
  apply (stageHomeomorph.{u} (m:=m) k).injective
  rw [(stageHomeomorph.{u} (m:=m) k).apply_symm_apply]
  exact congrArg Subtype.val ((stageBoundaryHomeomorph.{u} (m:=m) k).apply_symm_apply x)

theorem inverse_marked : (Marked.{u} (m+1) 0).ι ≫ originalSimplexInverse =
    originalShell 0 ≫ (SSet.boundary.{u} (m+1)).ι := by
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
    (Marked.{u} (m+1) k).ι ≫ toBase (m:=m) k ≫ originalSimplexInverse =
      originalShell k ≫ (SSet.boundary.{u} (m+1)).ι := by
  rw [←Category.assoc,toBase_marked,Category.assoc,inverse_marked,←Category.assoc,toBase_shell]

/-- The end reparametrization's lift on the physical boundary is
exactly the realization of the canonical native shell map. -/
theorem endParameter_boundary (k : Nat) (x : (A m)) :
    (endParameter.{u} (m:=m) k).boundary x =
      (standardThinBoundaryHomeomorph.{u} (m+1))
        (SSet.nnToTop.map (originalShell (k+1)) ((stageBoundaryHomeomorph.{u} (m:=m) k).symm x)) := by
  apply Subtype.ext
  let y := (stageBoundaryHomeomorph.{u} (m:=m) k).symm x
  change standardThinProjection.{u} (m+1) (SSet.nnToTop.map (toBase.{u} (m:=m) (k+1) ≫ originalSimplexInverse)
    ((stageHomeomorph.{u} (m:=m) k).symm x.val)) =
    standardThinProjection.{u} (m+1) (SSet.nnToTop.map (SSet.boundary.{u} (m+1)).ι
      (SSet.nnToTop.map (originalShell (k+1)) y))
  rw [←stageBoundaryHomeomorph_comm k x]
  apply congrArg (standardThinProjection.{u} (m+1))
  have e := congrArg (fun f => SSet.nnToTop.map f y) (toBase_originalShell.{u} (k+1))
  simp only [Functor.map_comp] at e ⊢
  exact e

end
end SSet.NativeParametricDescendantPairs
