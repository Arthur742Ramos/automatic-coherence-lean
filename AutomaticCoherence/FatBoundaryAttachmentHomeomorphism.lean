module

public import Mathlib
public import AutomaticCoherence.FatSubcomplexEmbedding
public import AutomaticCoherence.FatStandardBoundaryNDR

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

theorem fatToOrdinary_map {X Y : SSet.{u}} (F : X ⟶ Y) (q : X.fatRealization) :
    Y.fatToOrdinary (fatRealizationMap F q)=SSet.nnToTop.map F (X.fatToOrdinary q) := by
  refine Quot.inductionOn q ?_
  rintro ⟨⟨d,x⟩,p⟩
  exact (characteristicMapAt_map F (mk d) x p).symm

theorem Subcomplex.fatRealization_range_iff {X : SSet.{u}} (A : X.Subcomplex)
    (q : X.fatRealization) :
    q ∈ Set.range (fatRealizationMap A.ι) ↔
      X.fatToOrdinary q ∈ Set.range (SSet.nnToTop.map A.ι) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨A.toSSet.fatToOrdinary v,(fatToOrdinary_map A.ι v).symm⟩
  · intro hx
    rcases X.fatInteriorEquiv.surjective q with ⟨⟨⟨d,x⟩,p⟩,rfl⟩
    have h := A.mem_of_characteristic_positive_in_range (mk d) x p.val p.property hx
    exact ⟨A.toSSet.fatCharacteristic ⟨x,h⟩ p.val,rfl⟩

private theorem ordinaryProjection_boundary_iff {d m : Nat} (f : mk d ⟶ mk m)
    (p : (mk d).toTopObj) (pos : ∀ j, 0 < p.val j) :
    toTopMap f p ∈ simplexCoordinateBoundary m ↔ ¬Function.Surjective f.toOrderHom := by
  classical
  have H (j : Fin (m+1)) : 0 < (toTopMap f p).val j ↔ ∃ i, f.toOrderHom i=j := by
    rw [←mem_barycentricSupport,←Set.mem_range,←barycentricSupport_range_of_positive f p pos]
    rfl
  unfold simplexCoordinateBoundary Function.Surjective
  push_neg
  change (∃ j, (toTopMap f p).val j=0) ↔ ∃ j, ∀ i, f.toOrderHom i≠j
  simp only [←not_exists,←H,not_lt,nonpos_iff_eq_zero]

/-- The fat realization of the actual simplicial boundary has exactly
the preboundary range of the verified standard fat projection. -/
theorem standardFatBoundary_range (m : Nat) :
    Set.range (fatRealizationMap (SSet.boundary.{u} m).ι) =
      (standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m := by
  ext q
  rw [Subcomplex.fatRealization_range_iff]
  rcases (StdBlockSimplex.{u} m).fatInteriorEquiv.surjective q with ⟨⟨⟨d,x⟩,p⟩,rfl⟩
  let f := stdSimplex.objEquiv x
  change (StdBlockSimplex.{u} m).characteristicMapAt (mk d) x p.val ∈
      Set.range (SSet.nnToTop.map (SSet.boundary.{u} m).ι) ↔
    toTopMap f p.val ∈ simplexCoordinateBoundary m
  rw [ordinaryProjection_boundary_iff f p.val p.property]
  constructor
  · intro h
    exact (SSet.boundary.{u} m).mem_of_characteristic_positive_in_range _ x p.val p.property h
  · intro h
    let v : (SSet.boundary.{u} m).toSSet.obj (op (mk d)) := ⟨x,h⟩
    exact ⟨(SSet.boundary.{u} m).toSSet.characteristicMapAt (mk d) v p.val,
      characteristicMapAt_map (SSet.boundary.{u} m).ι (mk d) v p.val⟩

private theorem stdFatBoundary_map_mem (m : Nat) (q : (SSet.boundary.{u} m).toSSet.fatRealization) :
    fatRealizationMap (SSet.boundary.{u} m).ι q ∈
      (standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m := by
  rw [←standardFatBoundary_range]
  exact Set.mem_range_self q

/-- Identify the literal fat attaching boundary with the preboundary
used by the checked NDR and HEP, continuously in both directions. -/
noncomputable def standardFatBoundaryHomeomorph (m : Nat) :
    (SSet.boundary.{u} m).toSSet.fatRealization ≃ₜ
      ((standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m :
        Set (StdBlockSimplex.{u} m).fatRealization) := by
  let f := fatRealizationMap (SSet.boundary.{u} m).ι
  let g := fun q => (⟨f q,stdFatBoundary_map_mem m q⟩ :
    ((standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m :
        Set (StdBlockSimplex.{u} m).fatRealization))
  have emb := (SSet.boundary.{u} m).fatRealization_closedEmbedding
  have bij : Function.Bijective g := by
    constructor
    · intro a b h
      exact emb.isEmbedding.injective (congrArg Subtype.val h)
    · intro p
      have E : p.val ∈ Set.range f :=
        (congrArg (fun S : Set (StdBlockSimplex.{u} m).fatRealization => p.val ∈ S)
          (standardFatBoundary_range.{u} m)).mpr p.property
      obtain ⟨q,hq⟩ := E
      exact ⟨q,Subtype.ext hq⟩
  let U := Equiv.ofBijective g bij
  refine ⟨U,f.continuous.subtype_mk _,?_⟩
  apply emb.isEmbedding.isInducing.continuous_iff.mpr
  convert continuous_subtype_val using 1
  funext p
  exact congrArg Subtype.val (U.apply_symm_apply p)

end SSet
