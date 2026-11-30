module

public import Mathlib
public import AutomaticCoherence.FatCompatibleNDRChart

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.FatCompatibleNDR
open SimplexCategory unitInterval

theorem mono_coord_image {b d : Nat} (f : mk b ⟶ mk d) [Mono f]
    (u : (mk b).toTopObj) (j : Fin (b+1)) :
    toTopMap f u (f.toOrderHom j)=u.val j := by
  classical
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (b+1) =>
    f.toOrderHom i=f.toOrderHom j), u.val i)=u.val j
  apply Finset.sum_eq_single_of_mem j (by simp)
  intro i hi ne
  have e : f.toOrderHom i=f.toOrderHom j := (Finset.mem_filter.mp hi).2
  exact False.elim (ne ((SimplexCategory.mono_iff_injective (f := f)).mp inferInstance e))

theorem mono_coord_absent {b d : Nat} (f : mk b ⟶ mk d)
    (u : (mk b).toTopObj) (j : Fin (d+1))
    (no : j∉Set.range f.toOrderHom) : toTopMap f u j=0 := by
  classical
  rw [coe_toTopMap]
  apply Finset.sum_eq_zero
  intro k hk
  exact False.elim (no ⟨k,(Finset.mem_filter.mp hk).2⟩)

theorem radialChartAt_mono_natural {b d m : Nat} (f : mk b ⟶ mk d) [Mono f]
    (g : mk d ⟶ mk m) (t : I) (u : (mk b).toTopObj) :
    radialChartAt g t (toTopMap f u) = toTopMap f (radialChartAt (f≫g) t u) := by
  classical
  apply SimplexCategory.toTopObj.ext
  funext j
  apply NNReal.eq
  by_cases image : j∈Set.range f.toOrderHom
  · obtain ⟨i,rfl⟩ := image
    rw [mono_coord_image f]
    change radialCoord g t (toTopMap f u) (f.toOrderHom i) = radialCoord (f≫g) t u i
    have E := toTopMap_comp_point f g u
    unfold radialCoord
    dsimp only
    rw [E,mono_coord_image]
    rfl
  · rw [mono_coord_absent f _ j image]
    change radialCoord g t (toTopMap f u) j=0
    unfold radialCoord
    dsimp only
    rw [mono_coord_absent f _ j image]
    simp [share]

/-- The same subtraction in the true thin simplex. -/
noncomputable def thinMove (m : Nat) : C(I×(mk m).toTopObj,(mk m).toTopObj) :=
  radialChart (𝟙 (mk m))

theorem thinMove_formula (m : Nat) (t : I) (p : (mk m).toTopObj) (i : Fin (m+1)) :
    ((thinMove m (t,p)).val i : ℝ) =
      ((p.val i : ℝ)-dropMass m t p)/normalizer m t p := by
  have h := radialChartAt_projection (𝟙 (mk m)) t p i
  have id (z : (mk m).toTopObj) : toTopMap (𝟙 (mk m)) z=z := by
    exact CategoryTheory.congr_fun (SimplexCategory.nnToTop₀.map_id (mk m)) z
  rw [id,id] at h
  exact h

theorem radialChartToThin (m : Nat) {d : Nat} (g : mk d ⟶ mk m) (t : I)
    (p : (mk d).toTopObj) :
    toTopMap g (radialChartAt g t p)=thinMove m (t,toTopMap g p) := by
  apply SimplexCategory.toTopObj.ext
  funext i
  apply NNReal.eq
  rw [thinMove_formula]
  exact radialChartAt_projection g t p i

end SSet.FatCompatibleNDR
