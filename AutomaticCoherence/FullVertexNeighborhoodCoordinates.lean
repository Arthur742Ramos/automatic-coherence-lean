module

public import AutomaticCoherence.SimplexVertexReweight
public import AutomaticCoherence.TopologicalSimplexMix
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped BigOperators NNReal unitInterval
namespace SimplexCategory

noncomputable def vertexBadMass {a : SimplexCategory} (q : a.toTopObj)
    (bad : Fin (a.len+1) → Bool) : NNReal :=
  weightMass q (fun i => if bad i then 1 else 0)

theorem vertexBadMass_le_one {a : SimplexCategory} (q : a.toTopObj)
    (bad : Fin (a.len+1) → Bool) : vertexBadMass q bad ≤ 1 := by
  calc
    vertexBadMass q bad ≤ ∑ i : Fin (a.len+1),q.val i := by
      change (∑ i : Fin (a.len+1), q.val i*(if bad i then 1 else 0)) ≤ _
      apply Finset.sum_le_sum
      intro i _
      change q.val i * (if bad i then 1 else 0) ≤ q.val i
      split <;> simp
    _ = 1 := q.property

noncomputable def badVertexScale (t : unitInterval) (a : NNReal) : NNReal :=
  Real.toNNReal (1-(t.val : ℝ)*min 1 (2*(1-(a : ℝ))))

noncomputable def vertexNeighborhoodFactor {a : SimplexCategory} (t : unitInterval)
    (q : a.toTopObj) (bad : Fin (a.len+1) → Bool) (i : Fin (a.len+1)) : NNReal :=
  if bad i then badVertexScale t (vertexBadMass q bad) else 1

theorem vertexNeighborhood_mass_pos {a : SimplexCategory} (t : unitInterval)
    (q : a.toTopObj) (bad : Fin (a.len+1) → Bool) :
    0 < weightMass q (vertexNeighborhoodFactor t q bad) := by
  let M := vertexBadMass q bad
  let s := badVertexScale t M
  have Mle : M≤1 := vertexBadMass_le_one q bad
  by_cases h : M=1
  · have hs : s=1 := by simp [s,h,badVertexScale]
    have H (i : Fin (a.len+1)) : vertexNeighborhoodFactor t q bad i = 1 := by
      unfold vertexNeighborhoodFactor
      split
      · exact hs
      · rfl
    unfold weightMass
    simp_rw [H,mul_one]
    rw [q.property]
    exact zero_lt_one
  · have good : ∃ i, bad i=false ∧ 0 < q.val i := by
      by_contra! hA
      have e : M=1 := by
        calc
          M = ∑ i : Fin (a.len+1), q.val i := by
            change (∑ i : Fin (a.len+1), q.val i*(if bad i then 1 else 0)) = _
            apply Finset.sum_congr rfl
            intro i _
            change q.val i*(if bad i then 1 else 0)=q.val i
            by_cases hi : bad i=true
            · simp [hi]
            · have hf : bad i=false := Bool.eq_false_of_not_eq_true hi
              have hz : q.val i=0 := le_antisymm (hA i hf) (zero_le)
              simp [hf,hz]
          _ = 1 := q.property
      exact h e
    obtain ⟨i,bi,ip⟩ := good
    apply Finset.sum_pos'
    · intro j _
      exact zero_le
    · exact ⟨i,Finset.mem_univ _,by simpa [vertexNeighborhoodFactor,bi] using ip⟩

/-- Normalize after shrinking the unwanted coordinates. If almost all
weight lies on bad vertices, the cutoff turns the deformation off. -/
noncomputable def vertexNeighborhoodMove {a : SimplexCategory} (t : unitInterval)
    (q : a.toTopObj) (bad : Fin (a.len+1) → Bool) : a.toTopObj :=
  reweightedSimplex q (vertexNeighborhoodFactor t q bad) (vertexNeighborhood_mass_pos t q bad)

theorem continuous_vertexBadMass {a : SimplexCategory} (bad : Fin (a.len+1) → Bool) :
    Continuous (fun q : a.toTopObj => vertexBadMass q bad) :=
  continuous_weightMass _ _ continuous_id (fun _ => continuous_const)

theorem continuous_vertexNeighborhoodMove {a : SimplexCategory} (bad : Fin (a.len+1) → Bool) :
    Continuous (fun v : unitInterval × a.toTopObj => vertexNeighborhoodMove v.1 v.2 bad) := by
  apply continuous_reweightedSimplex _ _ _ continuous_snd
  intro i
  unfold vertexNeighborhoodFactor
  split
  · unfold badVertexScale
    exact continuous_real_toNNReal.comp (continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.min (continuous_const.mul
          (continuous_const.sub (NNReal.continuous_coe.comp ((continuous_vertexBadMass bad).comp continuous_snd)))))))
  · exact continuous_const

theorem vertexBadMass_pushforward {a b : SimplexCategory} (f : a ⟶ b)
    (q : a.toTopObj) (bad : Fin (b.len+1) → Bool) :
    vertexBadMass (toTopMap f q) bad = vertexBadMass q (bad ∘ f.toOrderHom) :=
  weightMass_pushforward f q _

theorem vertexNeighborhoodMove_pushforward {a b : SimplexCategory} (f : a ⟶ b)
    (t : unitInterval) (q : a.toTopObj) (bad : Fin (b.len+1) → Bool) :
    toTopMap f (vertexNeighborhoodMove t q (bad ∘ f.toOrderHom)) =
      vertexNeighborhoodMove t (toTopMap f q) bad := by
  have eq : vertexNeighborhoodFactor t q (bad ∘ f.toOrderHom) =
      vertexNeighborhoodFactor t (toTopMap f q) bad ∘ f.toOrderHom := by
    funext i
    unfold vertexNeighborhoodFactor
    rw [vertexBadMass_pushforward f q bad]
    rfl
  unfold vertexNeighborhoodMove
  convert reweightedSimplex_pushforward f q (vertexNeighborhoodFactor t (toTopMap f q) bad)
    (vertexNeighborhood_mass_pos t (toTopMap f q) bad) using 1
  apply congrArg (toTopMap f)
  have helper (C D : Fin (a.len+1) → NNReal) (pC : 0 < weightMass q C)
      (pD : 0 < weightMass q D) (e : C=D) :
      reweightedSimplex q C pC=reweightedSimplex q D pD := by
    subst D
    rfl
  exact helper _ _ _ _ eq

private theorem reweight_eq_of_products {a : SimplexCategory} (q : a.toTopObj)
    (c : Fin (a.len+1) → NNReal) (hc : 0 < weightMass q c)
    (E : ∀ i, q.val i*c i=q.val i) :
    reweightedSimplex q c hc=q := by
  have H : weightMass q c=1 := by unfold weightMass; simp_rw [E]; exact q.property
  apply toTopObj.ext
  funext i
  change (q.val i*c i)*(weightMass q c)⁻¹=q.val i
  simp [H,E]

theorem vertexNeighborhoodMove_zero {a : SimplexCategory}
    (q : a.toTopObj) (bad : Fin (a.len+1) → Bool) : vertexNeighborhoodMove 0 q bad=q := by
  apply reweight_eq_of_products
  intro i
  simp [vertexNeighborhoodFactor,badVertexScale]

theorem vertexNeighborhoodMove_fixed {a : SimplexCategory} (t : unitInterval)
    (q : a.toTopObj) (bad : Fin (a.len+1) → Bool) (hz : vertexBadMass q bad=0) :
    vertexNeighborhoodMove t q bad=q := by
  apply reweight_eq_of_products
  intro i
  by_cases bi : bad i=true
  · have e : (weightMass q (fun i => if bad i then 1 else 0))=0 := hz
    have nz : q.val i = 0 := by
      have bnd := Finset.single_le_sum (f := fun j => q.val j*(if bad j then 1 else 0))
        (fun i _ => zero_le) (Finset.mem_univ i)
      change q.val i*(if bad i then 1 else 0) ≤ weightMass q _ at bnd
      rw [e,if_pos bi,mul_one] at bnd
      exact le_antisymm bnd (zero_le)
    simp [nz]
  · have bf := Bool.eq_false_of_not_eq_true bi
    simp [vertexNeighborhoodFactor,bf]

theorem vertexNeighborhoodMove_end {a : SimplexCategory} (q : a.toTopObj)
    (bad : Fin (a.len+1) → Bool) (h : vertexBadMass q bad < (1/2 : NNReal)) :
    vertexBadMass (vertexNeighborhoodMove 1 q bad) bad=0 := by
  have h' : (vertexBadMass q bad : ℝ) < 1/2 := by exact_mod_cast h
  have hmin : min (1 : ℝ) (2*(1-(vertexBadMass q bad : ℝ)))=1 := min_eq_left (by linarith)
  have e : badVertexScale 1 (vertexBadMass q bad)=0 := by simp [badVertexScale,hmin]
  unfold vertexBadMass weightMass
  apply Finset.sum_eq_zero
  intro i _
  by_cases bi : bad i=true
  · simp [vertexNeighborhoodMove,reweightedSimplex,vertexNeighborhoodFactor,bi,e]
  · have bf := Bool.eq_false_of_not_eq_true bi
    simp [bf]

end SimplexCategory
