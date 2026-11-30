module

public import Mathlib
public import AutomaticCoherence.NativeIntervalCarrierCorrectionTrack

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval FacetTracked
universe u

noncomputable def realizedIntervalStandardMap {X : SSet.{u}} {n : Nat}
    (actual : StdBlockSimplex.{u} n ⟶ X) :
    C((mk n).toTopObj,SSet.nnToTop.obj X) :=
  (SSet.nnToTop.map actual).hom.comp (standardThinSection.{u} n)

noncomputable def realizedIntervalWithShell {X : SSet.{u}} (shell : (SSet.boundary.{u} 1).toSSet ⟶ X)
    (actual : Δ[1] ⟶ X) (face : (SSet.boundary.{u} 1).ι≫actual=shell) :
    FacetTracked.Map (realizedShellMap shell) where
  whole := realizedIntervalStandardMap actual
  boundary := ContinuousMap.id _
  marked x := by
    let p := (standardThinBoundaryHomeomorph.{u} 1).symm x
    have same : standardThinSection.{u} 1 x.val=SSet.nnToTop.map (SSet.boundary.{u} 1).ι p := by
      apply (standardThinHomeomorph.{u} 1).injective
      change standardThinProjection.{u} 1 (standardThinSection.{u} 1 x.val)=
        ((standardThinBoundaryHomeomorph.{u} 1) p).val
      rw [standardThinProjection_section,Homeomorph.apply_symm_apply]
    change SSet.nnToTop.map actual (standardThinSection.{u} 1 x.val)=SSet.nnToTop.map shell p
    rw [same]
    have e := congrArg (fun M => SSet.nnToTop.map M p) face
    simp only [Functor.map_comp] at e
    exact e
  facetwise := fun _ _ h => h

namespace NativeIntervalDescendants
open NativeSubdivisionCylinder
noncomputable section
local instance instNativeIntervalFatDiskClassLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k

private theorem mapPoint {W Y Z : SSet.{u}} (a : W ⟶ Y) (b : Y ⟶ Z) (w : SSet.nnToTop.obj W) :
    SSet.nnToTop.map (a≫b) w=SSet.nnToTop.map b (SSet.nnToTop.map a w) := by
  rw [Functor.map_comp]
  rfl

theorem base_has_shell {X : SSet.{u}} (shell : (SSet.boundary.{u} 1).toSSet ⟶ X)
    (base : (Top.{u} 0).toSSet ⟶ X) (matched : (Marked.{u} 0).ι≫base=originalShell 0≫shell) :
    (SSet.boundary.{u} 1).ι ≫ (originalInterval ≫ base) = shell := by
  rw [←Category.assoc,←originalIntervalShell_natural,Category.assoc,matched,
    ←Category.assoc,originalIntervalShell_identity,Category.id_comp]

theorem realized_base_comp_endParameter {X : SSet.{u}} (k : Nat) (base : (Top.{u} 0).toSSet ⟶ X)
    (x : P) :
    realizedIntervalStandardMap (originalInterval ≫ base) ((endParameter.{u} (k+1)).whole x)=
      physicalStageMap (k:=k) (toBase (k+2) ≫ base) x := by
  let p := physicalStageInput.{u} k x
  let j := SSet.nnToTop.map (toBase.{u} (k+2) ≫ originalIntervalInverse) p
  change SSet.nnToTop.map (originalInterval ≫ base)
    (standardThinSection.{u} 1 (standardThinProjection.{u} 1 j)) =
    SSet.nnToTop.map (toBase (k+2) ≫ base) p
  rw [standardThinSection_projection]
  change SSet.nnToTop.map (originalInterval ≫ base)
    (SSet.nnToTop.map (toBase (k+2)≫originalIntervalInverse) p) =_
  rw [←mapPoint]
  have eq : (toBase.{u} (k+2)≫originalIntervalInverse)≫(originalInterval≫base)=toBase (k+2)≫base := by
    rw [Category.assoc,←Category.assoc originalIntervalInverse,originalInterval_inverse.2,Category.id_comp]
  rw [eq]

/-- Exact interval class surjectivity from a fat filling carrying its
literal prescribed fat faces. Produces an original native edge,
not merely an approximation or another singular interval. -/
theorem fat_interval_class_full {X : SSet.{u}} [SSet.KanComplex X]
    (G : C((mk 1).toTopObj,X.fatRealization))
    (F : Fin 2 → (StdBlockSimplex.{u} 0 ⟶ X))
    (geom : ∀ (i : Fin 2) (p : (mk 0).toTopObj),
      G (toTopMap (δ i) p)=fatRealizationMap (F i) (standardFatSection.{u} 0 p))
    (shell : (SSet.boundary.{u} 1).toSSet ⟶ X)
    (faced : ∀ i, standardCofaceToBoundary.{u} i≫shell=F i) :
    ∃ actual : Δ[1] ⟶ X, (SSet.boundary.{u} 1).ι≫actual=shell ∧
      Nonempty ((X.fatToOrdinary.comp G).HomotopyRel (realizedIntervalStandardMap actual)
        (simplexCoordinateBoundary 1)) := by
  obtain ⟨k,⟨D⟩⟩ := exact_facet_subdivision_tags X 0 G F geom
  let A₀ := ExactFacetSubdivisionTags.projectedFatMap shell geom faced
  obtain ⟨approx,⟨T₁⟩,whole_approx,side_approx⟩ := D.approximate_facet_track shell geom faced
  obtain ⟨map,M,⟨T₂⟩,mm,hm,bm⟩ :=
    correctedCarrierTrack D geom shell faced approx whole_approx side_approx
  obtain ⟨base,bh,⟨tower⟩⟩ := erase_tower (k+2) shell map mm
  obtain ⟨E,em⟩ := tower.geometric bh
  let actual : Δ[1] ⟶ X := originalInterval ≫ base
  have act := base_has_shell shell base bh
  let Z := realizedIntervalWithShell shell actual act
  let r := endParameter.{u} (k+1)
  let B := Reparam.reparametrize Z r
  have Bside : B.boundary=r.boundary := rfl
  have h₀ : (SSet.nnToTop.map map).hom.comp (physicalStageInput.{u} k)=M.whole := hm.symm
  have h₁ : (SSet.nnToTop.map (toBase (k+2)≫base)).hom.comp (physicalStageInput.{u} k)=B.whole := by
    apply ContinuousMap.ext
    intro x
    exact (realized_base_comp_endParameter k base x).symm
  let W := (E.compContinuousMap (physicalStageInput.{u} k)).cast h₀ h₁
  have marked (t : I) (x : A) : W (t,x.val)=realizedShellMap shell (r.boundary x) := by
    let q := (stageBoundaryHomeomorph.{u} (k+1)).symm x
    change E (t,(stageHomeomorph.{u} (k+1)).symm x.val)=_
    rw [←stageBoundaryHomeomorph_comm]
    change E (t,SSet.nnToTop.map (Marked.{u} (k+2)).ι q)=_
    rw [em,mapPoint,endParameter_boundary]
    change SSet.nnToTop.map shell (SSet.nnToTop.map (originalShell (k+2)) q)=
      SSet.nnToTop.map shell ((standardThinBoundaryHomeomorph.{u} 1).symm
        ((standardThinBoundaryHomeomorph.{u} 1) (SSet.nnToTop.map (originalShell (k+2)) q)))
    rw [Homeomorph.symm_apply_apply]
  let T₃ : FacetTracked.Track M B :=
    ⟨W,(ContinuousMap.Homotopy.refl r.boundary).cast bm.symm Bside.symm,
      marked,fun t x i h => r.facetwise x.val i h⟩
  let go := Reparam.interpolate A₀ (Reparam.identity 1) (startParameter D)
  let ret := Reparam.interpolate Z r (Reparam.identity 1)
  have GO : FacetTracked.Track A₀ (Reparam.reparametrize A₀ (startParameter D)) := by
    simpa only [Reparam.reparametrize_identity] using go
  have RET : FacetTracked.Track B Z := by
    simpa only [Reparam.reparametrize_identity] using ret
  let whole := GO.trans ((Reparam.pullTrack T₁ (startParameter D)).trans (T₂.trans (T₃.trans RET)))
  exact ⟨actual,act,whole.relative (fun _ => rfl) (fun _ => rfl)⟩

end
end NativeIntervalDescendants
end SSet
