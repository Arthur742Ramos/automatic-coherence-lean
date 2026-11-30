module

public import Mathlib
public import AutomaticCoherence.FatCompatibleNDRNaturality

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.FatCompatibleNDR
universe u
open SimplexCategory unitInterval

noncomputable def thinHeight (m : Nat) : C((mk m).toTopObj,I) :=
  ⟨fun p => ⟨min 1 (minMass m p / cap m),
      ⟨le_min zero_le_one (div_nonneg (minMass_nonneg m p) (cap_pos m).le),min_le_left _ _⟩⟩,
    (continuous_const.min ((continuous_minMass m).div_const (cap m))).subtype_mk _⟩

theorem thinHeight_zero (m : Nat) (p : (mk m).toTopObj) :
    thinHeight m p=0 ↔ p∈simplexCoordinateBoundary m := by
  rw [←minMass_zero]
  constructor
  · intro h
    have e : min 1 (minMass m p / cap m)=0 := congrArg Subtype.val h
    by_cases ee : minMass m p / cap m≤1
    · rw [min_eq_right ee] at e
      exact (div_eq_zero_iff.mp e).resolve_right (cap_pos m).ne'
    · rw [min_eq_left (le_of_lt (lt_of_not_ge ee))] at e
      norm_num at e
  · intro h
    apply Subtype.ext
    change min 1 (minMass m p / cap m)=0
    simp [h]

theorem thinHeight_lt (m : Nat) (p : (mk m).toTopObj) (h : thinHeight m p<1) :
    minMass m p < cap m := by
  have e : min 1 (minMass m p / cap m)<1 := h
  rw [min_lt_iff] at e
  have d := e.resolve_left (lt_irrefl _)
  simpa using (div_lt_iff₀ (cap_pos m)).mp d

theorem radialChartAt_same {d m : Nat} (g : mk d ⟶ mk m) (t : I) (p : (mk d).toTopObj)
    (h : dropMass m t (toTopMap g p)=0) : radialChartAt g t p=p := by
  apply SimplexCategory.toTopObj.ext
  funext i
  apply NNReal.eq
  change radialCoord g t p i=_
  unfold radialCoord normalizer
  dsimp only
  rw [h]
  simp [share]

theorem thinMove_start (m : Nat) (p : (mk m).toTopObj) : thinMove m (0,p)=p := by
  apply radialChartAt_same
  simp [dropMass]

theorem thinMove_fixed (m : Nat) (t : I) (p : (mk m).toTopObj)
    (h : p∈simplexCoordinateBoundary m) : thinMove m (t,p)=p := by
  apply radialChartAt_same
  change dropMass m t (toTopMap (𝟙 (mk m)) p)=0
  have id : toTopMap (𝟙 (mk m)) p=p :=
    CategoryTheory.congr_fun (SimplexCategory.nnToTop₀.map_id (mk m)) p
  rw [id]
  simp [dropMass,(minMass_zero m p).mpr h,(cap_pos m).le]

theorem thinMove_end (m : Nat) (p : (mk m).toTopObj) (h : thinHeight m p<1) :
    thinMove m (1,p)∈simplexCoordinateBoundary m := by
  obtain ⟨i,hi⟩ := minMass_attained m p
  refine ⟨i,NNReal.eq ?_⟩
  rw [thinMove_formula,show dropMass m 1 p=minMass m p by
      simp [dropMass,(thinHeight_lt m p h).le]]
  simp [hi]

/-- A true NDR deformation of the boundary in the ordinary standard
simplex. The fat companion below is exactly over this same NDR. -/
noncomputable def thinPair (m : Nat) : BoundaryNDR (mk m).toTopObj (simplexCoordinateBoundary m) :=
  ⟨thinHeight m,thinMove m,thinHeight_zero m,thinMove_start m,thinMove_fixed m,thinMove_end m⟩

private noncomputable def fatRadialChartMap (m : Nat) :
    FatRealizationChartMap (StdBlockSimplex.{u} m) C(I,(StdBlockSimplex.{u} m).fatRealization) where
  chart d x := (((StdBlockSimplex.{u} m).fatCharacteristic x).comp
    ((radialChart (stdSimplex.objEquiv x)).comp ⟨Prod.swap,continuous_swap⟩)).curry
  agree := by
    intro b d f mono x p
    letI : Mono f := mono
    apply ContinuousMap.ext
    intro t
    let g := stdSimplex.objEquiv x
    change (StdBlockSimplex.{u} m).fatCharacteristic ((StdBlockSimplex m).map f.op x)
        (radialChartAt (f≫g) t p) =
      (StdBlockSimplex.{u} m).fatCharacteristic x (radialChartAt g t (toTopMap f p))
    rw [(StdBlockSimplex.{u} m).fatCharacteristic_mono_naturality,radialChartAt_mono_natural]

/-- The full fat deformation retains every literal slot including
repeated original vertices. Joint continuity was glued on actual
monic charts, not asserted by choosing a fibre representative. -/
noncomputable def fatMove (m : Nat) :
    C(I×(StdBlockSimplex.{u} m).fatRealization,(StdBlockSimplex.{u} m).fatRealization) :=
  (fatRadialChartMap.{u} m).descend.uncurry.comp ⟨Prod.swap,continuous_swap⟩

theorem fatMove_chart (m : Nat) {d : Nat} (g : mk d ⟶ mk m) (t : I) (p : (mk d).toTopObj) :
    fatMove.{u} m (t,(StdBlockSimplex m).fatCharacteristic (stdBlockLabel g) p) =
      (StdBlockSimplex m).fatCharacteristic (stdBlockLabel g) (radialChartAt g t p) := by
  change ((fatRadialChartMap.{u} m).descend
      ((StdBlockSimplex m).fatCharacteristic (stdBlockLabel g) p)) t = _
  rw [FatRealizationChartMap.descend_chart]
  simp only [fatRadialChartMap,ContinuousMap.curry_apply,ContinuousMap.comp_apply,radialChart,
    ContinuousMap.coe_mk,Prod.swap_prod_mk,stdBlockLabel,Equiv.apply_symm_apply]

theorem fatMove_projection (m : Nat) (t : I) (p : (StdBlockSimplex.{u} m).fatRealization) :
    standardFatProjection m (fatMove m (t,p))=thinMove m (t,standardFatProjection m p) := by
  induction p using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨⟨n,l⟩,q⟩
    let g := stdSimplex.objEquiv l
    have h : stdBlockLabel.{u} g=l := Equiv.symm_apply_apply _ l
    change standardFatProjection m (fatMove m (t,(StdBlockSimplex m).fatCharacteristic l q)) =
      thinMove m (t,standardFatProjection m ((StdBlockSimplex m).fatCharacteristic l q))
    rw [←h,fatMove_chart,standardFatProjection_chart,standardFatProjection_chart,radialChartToThin]

/-- A projection-compatible NDR pair on the full literal fat simplex.
The boundary is fixed pointwise, not merely after projecting. -/
noncomputable def fatPair (m : Nat) :
    BoundaryNDR (StdBlockSimplex.{u} m).fatRealization
      ((standardFatProjection.{u} m) ⁻¹' simplexCoordinateBoundary m) where
  height := (thinPair m).height.comp (standardFatProjection m)
  move := fatMove m
  zero_iff p := thinHeight_zero m (standardFatProjection m p)
  start p := by
    induction p using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨⟨n,l⟩,q⟩
      let g := stdSimplex.objEquiv l
      have h : stdBlockLabel.{u} g=l := Equiv.symm_apply_apply _ l
      change fatMove m (0,(StdBlockSimplex m).fatCharacteristic l q) =
        (StdBlockSimplex m).fatCharacteristic l q
      rw [←h,fatMove_chart,radialChartAt_same]
      simp [dropMass]
  fixed t p hp := by
    induction p using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨⟨n,l⟩,q⟩
      let g := stdSimplex.objEquiv l
      have h : stdBlockLabel.{u} g=l := Equiv.symm_apply_apply _ l
      change standardFatProjection m ((StdBlockSimplex m).fatCharacteristic l q) ∈
        simplexCoordinateBoundary m at hp
      rw [←h,standardFatProjection_chart] at hp
      change fatMove m (t,(StdBlockSimplex m).fatCharacteristic l q) =
        (StdBlockSimplex m).fatCharacteristic l q
      rw [←h,fatMove_chart,radialChartAt_same]
      simp [dropMass,(minMass_zero m (toTopMap g q)).mpr hp,(cap_pos m).le]
  end_in p h := by
    change standardFatProjection m (fatMove m (1,p))∈simplexCoordinateBoundary m
    rw [fatMove_projection]
    exact thinMove_end m _ h

theorem pairs_height (m : Nat) (p : (StdBlockSimplex.{u} m).fatRealization) :
    (fatPair m).height p=(thinPair m).height (standardFatProjection m p) := rfl

theorem pairs_move (m : Nat) (t : I) (p : (StdBlockSimplex.{u} m).fatRealization) :
    standardFatProjection m ((fatPair m).move (t,p)) =
      (thinPair m).move (t,standardFatProjection m p) :=
  fatMove_projection m t p

end SSet.FatCompatibleNDR
