module

public import Mathlib
public import AutomaticCoherence.FatCompatibleNDRWeights

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.FatCompatibleNDR
open SimplexCategory unitInterval
variable {d m : Nat} (g : mk d ⟶ mk m)

theorem groupMass_sum (u : (mk d).toTopObj) (i : Fin (m+1)) :
    (toTopMap g u i : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (d+1) => g.toOrderHom j=i), (u.val j : ℝ) := by
  rw [coe_toTopMap,NNReal.coe_sum]
  rfl

theorem groupMass_ge_own (u : (mk d).toTopObj) (j : Fin (d+1)) :
    (u.val j : ℝ)≤(toTopMap g u (g.toOrderHom j) : ℝ) := by
  rw [groupMass_sum]
  exact Finset.single_le_sum (fun i _ => (u.val i).property) (by simp)

theorem share_group_sum (t : I) (u : (mk d).toTopObj) (i : Fin (m+1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (d+1) => g.toOrderHom j=i),
      share (u.val j) (toTopMap g u i) (dropMass m t (toTopMap g u)) =
    dropMass m t (toTopMap g u) := by
  let p := toTopMap g u
  let k := dropMass m t p
  let v : ℝ := p.val i
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (d+1) => g.toOrderHom j=i),
      share (u.val j) v k)=k
  unfold share
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  rw [←groupMass_sum]
  change v*k/v=k
  by_cases z : v=0
  · have kLe : k ≤ v := (dropMass_le_min m t p).trans (minMass_le m p i)
    have k0 : k=0 := le_antisymm (z ▸ kLe) (dropMass_nonneg m t p)
    rw [k0]
    simp
  · field_simp

noncomputable def radialCoord (t : I) (u : (mk d).toTopObj) (j : Fin (d+1)) : ℝ :=
  let p := toTopMap g u
  ((u.val j : ℝ)-share (u.val j) (p.val (g.toOrderHom j)) (dropMass m t p)) /
    normalizer m t p

theorem radialCoord_nonnegative (t : I) (u : (mk d).toTopObj) (j : Fin (d+1)) :
    0 ≤ radialCoord g t u j := by
  unfold radialCoord
  apply div_nonneg _ (normalizer_positive _ _ _).le
  apply sub_nonneg.mpr
  exact share_le_own (u.val j).property ((toTopMap g u).val (g.toOrderHom j)).property
    ((dropMass_le_min _ _ _).trans (minMass_le _ _ _))

theorem radialCoord_group_sum (t : I) (u : (mk d).toTopObj) (i : Fin (m+1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (d+1) => g.toOrderHom j=i),
      radialCoord g t u j =
    ((toTopMap g u i : ℝ)-dropMass m t (toTopMap g u)) / normalizer m t (toTopMap g u) := by
  let C := Finset.univ.filter (fun j : Fin (d+1) => g.toOrderHom j=i)
  change ∑ j∈C, radialCoord g t u j=_
  rw [show (∑ j∈C, radialCoord g t u j) =
      ∑ j∈C, ((u.val j : ℝ)-share (u.val j) (toTopMap g u i) (dropMass m t (toTopMap g u))) /
        normalizer m t (toTopMap g u) by
    apply Finset.sum_congr rfl
    intro j hj
    have eq := (Finset.mem_filter.mp hj).2
    unfold radialCoord
    dsimp only
    rw [eq]]
  simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib]
  change ((∑ j∈C, (u.val j : ℝ)) - _) * _ = _
  rw [show (∑ j∈C, (u.val j : ℝ)) = (toTopMap g u i : ℝ) from (groupMass_sum g u i).symm,
    share_group_sum]

theorem radialCoord_total (t : I) (u : (mk d).toTopObj) :
    ∑ j : Fin (d+1), radialCoord g t u j=1 := by
  let f : Fin (d+1)→Fin (m+1) := fun j => g.toOrderHom j
  have part : (∑ i : Fin (m+1), ∑ j∈(Finset.univ.filter (fun j => g.toOrderHom j=i)),
      radialCoord g t u j) = ∑ j : Fin (d+1), radialCoord g t u j :=
    Finset.sum_fiberwise Finset.univ f (radialCoord g t u)
  refine part.symm.trans ((Finset.sum_congr rfl (fun i _ => radialCoord_group_sum g t u i)).trans ?_)
  simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : ∑ i : Fin (m+1), (toTopMap g u i : ℝ)=1 := by
    exact_mod_cast (toTopMap g u).property
  rw [h,show ((m+1 : Nat) : ℝ)=(m+1 : ℝ) from by push_cast; rfl]
  exact mul_inv_cancel₀ (normalizer_positive _ _ _).ne'

noncomputable def radialChartAt (t : I) (u : (mk d).toTopObj) : (mk d).toTopObj :=
  ⟨fun j => ⟨radialCoord g t u j,radialCoord_nonnegative g t u j⟩,
    NNReal.eq (by erw [NNReal.coe_sum]; exact radialCoord_total g t u)⟩

theorem radialChartAt_projection (t : I) (u : (mk d).toTopObj) (i : Fin (m+1)) :
    (toTopMap g (radialChartAt g t u) i : ℝ) =
      ((toTopMap g u i : ℝ)-dropMass m t (toTopMap g u)) / normalizer m t (toTopMap g u) := by
  rw [groupMass_sum]
  exact radialCoord_group_sum g t u i

theorem continuous_radialCoord (j : Fin (d+1)) :
    Continuous fun z : I×(mk d).toTopObj => radialCoord g z.1 z.2 j := by
  let p : I×(mk d).toTopObj→(mk m).toTopObj := fun z => toTopMap g z.2
  have cp : Continuous p := (continuous_toTopMap g).comp continuous_snd
  have pair : Continuous (fun z : I×(mk d).toTopObj => (z.1,p z)) := continuous_fst.prodMk cp
  have own : Continuous (fun z : I×(mk d).toTopObj => (z.2.val j : ℝ)) :=
    NNReal.continuous_coe.comp ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  have group : Continuous (fun z : I×(mk d).toTopObj => (p z (g.toOrderHom j) : ℝ)) :=
    NNReal.continuous_coe.comp ((continuous_apply _).comp (continuous_subtype_val.comp cp))
  have amount := (continuous_dropMass m).comp pair
  have cshare := continuous_share own group amount (fun z => (z.2.val j).property)
    (fun z => ((p z).val (g.toOrderHom j)).property)
    (fun z => dropMass_nonneg m z.1 (p z)) (fun z => groupMass_ge_own g z.2 j)
    (fun z => (dropMass_le_min _ _ _).trans (minMass_le _ _ _))
  exact (own.sub cshare).div ((continuous_normalizer m).comp pair)
    (fun z => (normalizer_positive m z.1 (p z)).ne')

noncomputable def radialChart : C(I×(mk d).toTopObj,(mk d).toTopObj) :=
  ⟨fun z => radialChartAt g z.1 z.2,
    (continuous_pi (fun j => (continuous_radialCoord g j).subtype_mk _)).subtype_mk _⟩

end SSet.FatCompatibleNDR
