module

public import AutomaticCoherence.NativeRealizedPath2
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

private theorem edge_coords (t : I) :
    (edgeParameter t).val 0 = toNNReal (symm t) ∧
    (edgeParameter t).val 1 = toNNReal t := by
  simp [edgeParameter, toTopObjOneHomeo_symm_coe]

private theorem curve2_coords (t : I) :
    (SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter t)).val =
      ![toNNReal (symm t),toNNReal t,0] := by
  funext j
  fin_cases j
  · exact (SimplexCategory.topFace_atImage (2 : Fin 3) (edgeParameter t) 0).trans (edge_coords t).1
  · exact (SimplexCategory.topFace_atImage (2 : Fin 3) (edgeParameter t) 1).trans (edge_coords t).2
  · exact SimplexCategory.topFace_omitted (2 : Fin 3) (edgeParameter t)

private theorem curve1_coords (t : I) :
    (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter t)).val =
      ![toNNReal (symm t),0,toNNReal t] := by
  funext j
  fin_cases j
  · exact (SimplexCategory.topFace_atImage (1 : Fin 3) (edgeParameter t) 0).trans (edge_coords t).1
  · exact SimplexCategory.topFace_omitted (1 : Fin 3) (edgeParameter t)
  · exact (SimplexCategory.topFace_atImage (1 : Fin 3) (edgeParameter t) 1).trans (edge_coords t).2

theorem path2Cone_coordinates (s t : I) :
    (path2Cone (s,t)).val =
      ![toNNReal (symm t),toNNReal (symm s) * toNNReal t,toNNReal s * toNNReal t] := by
  have e := (path2Cone_atSource t)
  have f := (path2Cone_atTarget t)
  -- Rewrite the two interpolated endpoints by their named boundary values.
  have h : path2Cone (s,t) =
      SimplexCategory.mix (SimplexCategory.mk 2) s (path2Cone (0,t)) (path2Cone (1,t)) := by
    unfold path2Cone
    change SimplexCategory.mix _ s _ _ = SimplexCategory.mix _ s
      (SimplexCategory.mix _ 0 _ _) (SimplexCategory.mix _ 1 _ _)
    rw [SimplexCategory.mix_zero, SimplexCategory.mix_one]
  rw [h,e,f]
  funext j
  change toNNReal (symm s) * (SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter t)).val j +
    toNNReal s * (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter t)).val j = _
  rw [curve2_coords,curve1_coords]
  fin_cases j
  · have h₁ : toNNReal (symm s) + toNNReal s = 1 := by ext; simp
    change _ * toNNReal (symm t) + _ * toNNReal (symm t) = _
    rw [←add_mul,h₁,one_mul]
    rfl
  · simp
  · simp

theorem path2Cone_surjective : Function.Surjective path2Cone := by
  intro x
  let a := (x.val (0 : Fin 3) : ℝ)
  let b := (x.val (1 : Fin 3) : ℝ)
  let c := (x.val (2 : Fin 3) : ℝ)
  have sum : a+b+c=1 := by
    have h : ∑ i : Fin 3, x.val i = 1 := x.property
    rw [Fin.sum_univ_three] at h
    change (x.val (0 : Fin 3) : ℝ) + (x.val (1 : Fin 3) : ℝ) + (x.val (2 : Fin 3) : ℝ) = 1
    exact_mod_cast h
  have ha : 0≤a := (x.val 0).property
  have hb : 0≤b := (x.val 1).property
  have hc : 0≤c := (x.val 2).property
  let t : I := ⟨b+c,by constructor <;> linarith⟩
  by_cases z : b+c=0
  · refine ⟨(0,t), ?_⟩
    apply SimplexCategory.toTopObj.ext
    rw [path2Cone_coordinates]
    funext j
    apply NNReal.eq
    have ht : (t : ℝ)=0 := z
    fin_cases j
    · change 1-(t : ℝ)=a
      linarith
    · change (1-(0 : I).val)*(t : ℝ)=b
      rw [ht]
      linarith
    · change (0 : I).val*(t : ℝ)=c
      rw [ht]
      linarith
  · have hp : 0 < b+c := lt_of_le_of_ne (by linarith) (Ne.symm z)
    let s : I := ⟨c/(b+c), by
      constructor
      · exact div_nonneg hc hp.le
      · apply (div_le_iff₀ hp).2
        linarith⟩
    refine ⟨(s,t), ?_⟩
    apply SimplexCategory.toTopObj.ext
    rw [path2Cone_coordinates]
    funext j
    apply NNReal.eq
    fin_cases j
    · change 1-(t : ℝ)=a
      change 1-(b+c)=a
      linarith
    · change (1-c/(b+c))*(b+c)=b
      field_simp;
      ring
    · change (c/(b+c))*(b+c)=c
      exact div_mul_cancel₀ c z

theorem path2Cone_quotient : Topology.IsQuotientMap path2Cone :=
  Topology.IsQuotientMap.of_surjective_continuous path2Cone_surjective path2Cone.continuous

theorem path2Cone_fibers (u v : I×I) (h : path2Cone u = path2Cone v) :
    u=v ∨ (u.2=0 ∧ v.2=0) := by
  obtain ⟨s,t⟩ := u
  obtain ⟨q,w⟩ := v
  have e := congrArg Subtype.val h
  change (path2Cone (s,t)).val = (path2Cone (q,w)).val at e
  rw [path2Cone_coordinates,path2Cone_coordinates] at e
  have et := congrFun e (0 : Fin 3)
  have eq := congrFun e (2 : Fin 3)
  change toNNReal (symm t) = toNNReal (symm w) at et
  change toNNReal s * toNNReal t = toNNReal q * toNNReal w at eq
  have tw : t=w := by
    apply Subtype.ext
    have ee := congrArg NNReal.toReal et
    change 1-(t : ℝ)=1-(w : ℝ) at ee
    linarith
  subst w
  by_cases ht : t=0
  · exact Or.inr ⟨ht,ht⟩
  · left
    congr 1
    apply Subtype.ext
    have ee := congrArg NNReal.toReal eq
    change (s : ℝ)*(t : ℝ)=(q : ℝ)*(t : ℝ) at ee
    have ht' : (t : ℝ)≠0 := fun z => ht (Subtype.ext z)
    exact mul_right_cancel₀ ht' ee

/-- A genuine relative continuous track descends along the exact native cone
parameterization to a single continuous triangle. -/
noncomputable def triangleOfTrackExact {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} (H : Path.Homotopy p q) :
    {F : C((SimplexCategory.mk 2).toTopObj,Y) // ∀ z, F (path2Cone z) = H z} := by
  let decode : (SimplexCategory.mk 2).toTopObj → I×I := fun x => (path2Cone_surjective x).choose
  have decode_spec (x : (SimplexCategory.mk 2).toTopObj) : path2Cone (decode x)=x :=
    (path2Cone_surjective x).choose_spec
  have fiberEq (w : I×I) : H (decode (path2Cone w)) = H w := by
    rcases path2Cone_fibers _ _ (decode_spec (path2Cone w)) with h|⟨h1,h2⟩
    · rw [h]
    · have ep (z : I×I) (hz : z.2=0) : H z = a := by
        obtain ⟨s,t⟩ := z
        change t=0 at hz
        subst t
        rw [H.source]
      rw [ep _ h1,ep _ h2]
  refine ⟨⟨H ∘ decode, (path2Cone_quotient.continuous_iff).mpr ?_⟩,fiberEq⟩
  have he : (H ∘ decode) ∘ path2Cone = H := funext fiberEq
  rw [he]
  exact H.continuous


noncomputable def triangleOfTrack {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} (H : Path.Homotopy p q) : C((SimplexCategory.mk 2).toTopObj,Y) :=
  (triangleOfTrackExact H).val

theorem triangleOfTrack_eval {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} (H : Path.Homotopy p q) (z : I×I) :
    triangleOfTrack H (path2Cone z) = H z :=
  (triangleOfTrackExact H).property z

theorem triangleOfTrack_unique {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} (H : Path.Homotopy p q) (f : C((SimplexCategory.mk 2).toTopObj,Y))
    (h : ∀ z, f (path2Cone z) = H z) : f = triangleOfTrack H := by
  ext x
  obtain ⟨z,rfl⟩ := path2Cone_surjective x
  rw [h,triangleOfTrack_eval]

end HigherLambdaModel.Lambda.ExtensionalKan
