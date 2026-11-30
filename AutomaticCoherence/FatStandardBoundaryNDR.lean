module

public import Mathlib
public import AutomaticCoherence.FatStandardBoundaryFullVertices

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped NNReal unitInterval
namespace SSet
universe u
open SimplexCategory

/-- Explicit neighborhood deformation-retract data, with time starting
at zero. This packages a fixed boundary, not merely a homotopy
equivalence of spaces. -/
structure BoundaryNDR (T : Type*) [TopologicalSpace T] (A : Set T) where
  height : C(T,unitInterval)
  move : C(unitInterval × T,T)
  zero_iff : ∀ x, height x=0 ↔ x∈A
  start : ∀ x, move (0,x)=x
  fixed : ∀ t x, x∈A → move (t,x)=x
  end_in : ∀ x, height x<1 → move (1,x)∈A

noncomputable def fullVertexNDRHeight (a : NNReal) : unitInterval :=
  ⟨min 1 (2*(a : ℝ)),⟨le_min zero_le_one (by positivity),min_le_left _ _⟩⟩

theorem continuous_fullVertexNDRHeight : Continuous fullVertexNDRHeight := by
  unfold fullVertexNDRHeight
  exact (continuous_const.min (continuous_const.mul NNReal.continuous_coe)).subtype_mk _

theorem fullVertexNDRHeight_zero_iff (a : NNReal) : fullVertexNDRHeight a=0 ↔ a=0 := by
  constructor
  · intro h
    have E : min (1 : ℝ) (2*(a : ℝ))=0 := congrArg Subtype.val h
    by_cases h' : (1 : ℝ) ≤ 2*(a : ℝ)
    · rw [min_eq_left h'] at E
      norm_num at E
    · rw [min_eq_right (le_of_not_ge h')] at E
      exact_mod_cast (show (a : ℝ)=0 by linarith)
  · rintro rfl
    apply Subtype.ext
    simp [fullVertexNDRHeight]

theorem fullVertexNDRHeight_lt_one (a : NNReal) (h : fullVertexNDRHeight a<1) :
    a < (1/2 : NNReal) := by
  have h' : min (1 : ℝ) (2*(a : ℝ))<1 := h
  rw [min_lt_iff] at h'
  norm_num at h'
  exact_mod_cast (show (a : ℝ) < 1/2 by linarith)

noncomputable def fullVertexBoundaryNDR (X : SSet.{u}) (bad : X.obj (Opposite.op (mk 0)) → Bool) :
    BoundaryNDR (SSet.nnToTop.obj X) {x | X.realizationBadMass bad x=0} where
  height := ⟨fun x => fullVertexNDRHeight (X.realizationBadMass bad x),
    continuous_fullVertexNDRHeight.comp (X.realizationBadMass bad).continuous⟩
  move := X.realizationVertexNeighborhoodMove bad
  zero_iff _ := fullVertexNDRHeight_zero_iff _
  start := X.realizationVertexNeighborhoodMove_zero bad
  fixed := X.realizationVertexNeighborhoodMove_fixed bad
  end_in x h := X.realizationVertexNeighborhoodMove_end bad x (fullVertexNDRHeight_lt_one _ h)

/-- The preboundary inclusion of the full, infinite standard fat
simplex has literal NDR data. It follows by an actual homeomorphism
to a full vertex subcomplex, not contractibility of fibres. -/
noncomputable def standardFatBoundaryNDR (m : Nat) :
    BoundaryNDR (StdBlockSimplex.{u} m).fatRealization
      ((standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m) := by
  let X := StdBlockSimplex.{u} m
  let N := FatStandardFlagNerve.{u} m
  let h := X.monicFlagFatHomeomorph
  let B := fullVertexBoundaryNDR N (standardFatFlagBad.{u} m)
  have mem (p : X.fatRealization) :
      h.symm p ∈ {x | N.realizationBadMass (standardFatFlagBad.{u} m) x=0} ↔
      p ∈ (standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m := by
    have E := standardFat_boundary_iff_badMass_zero m (h.symm p)
    change (standardFatProjection m (h (h.symm p)) ∈ simplexCoordinateBoundary m ↔ _) at E
    rw [h.apply_symm_apply] at E
    exact E.symm
  let move : C(unitInterval × X.fatRealization,X.fatRealization) :=
    ⟨fun z => h (B.move (z.1,h.symm z.2)),h.continuous.comp (B.move.continuous.comp
      (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))⟩
  refine ⟨B.height.comp ⟨h.symm,h.symm.continuous⟩,move,?_,?_,?_,?_⟩
  · intro p
    exact (B.zero_iff (h.symm p)).trans (mem p)
  · intro p
    change h (B.move (0,h.symm p))=p
    rw [B.start,h.apply_symm_apply]
  · intro t p hp
    change h (B.move (t,h.symm p))=p
    rw [B.fixed t _ ((mem p).mpr hp),h.apply_symm_apply]
  · intro p hp
    apply (mem _).mp
    change h.symm (h (B.move (1,h.symm p))) ∈ _
    rw [h.symm_apply_apply]
    exact B.end_in _ hp

end SSet
