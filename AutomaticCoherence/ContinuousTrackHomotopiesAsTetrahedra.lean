module

public import Mathlib
public import AutomaticCoherence.TopologicalSimplexSplit
public import AutomaticCoherence.NativeRealizedPath3
public import AutomaticCoherence.NativeSingularUnit

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
open unitInterval

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The native pinched tetrahedron cone: split only the middle
coordinate of the two-dimensional native cone. -/
noncomputable def tetraTrackCone : C(I×(I×I),(SimplexCategory.mk 3).toTopObj) :=
  SimplexCategory.splitTriangle.comp (ContinuousMap.fst.prodMk (path2Cone.comp ContinuousMap.snd))

theorem tetraTrackCone_surjective : Function.Surjective tetraTrackCone := by
  intro x
  obtain ⟨⟨u,y⟩,e⟩ := SimplexCategory.splitTriangle_surjective x
  obtain ⟨z,rfl⟩ := path2Cone_surjective y
  exact ⟨(u,z),e⟩

theorem tetraTrackCone_quotient : Topology.IsQuotientMap tetraTrackCone :=
  Topology.IsQuotientMap.of_surjective_continuous tetraTrackCone_surjective tetraTrackCone.continuous

theorem cone_middle_zero (s t : I) (h : (path2Cone (s,t)).val (1 : Fin 3)=0) :
    s=1 ∨ t=0 := by
  rw [path2Cone_coordinates] at h
  change toNNReal (symm s) * toNNReal t = 0 at h
  rcases mul_eq_zero.mp h with hs|ht
  · left
    apply Subtype.ext
    have ee := congrArg NNReal.toReal hs
    change 1-(s : ℝ)=0 at ee
    change (s : ℝ)=1
    linarith
  · right
    exact Subtype.ext (congrArg NNReal.toReal ht)

theorem tetraTrackCone_atSource (z : I×I) :
    tetraTrackCone (0,z) = SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 4)) (path2Cone z) := by
  apply SimplexCategory.toTopObj.ext
  funext j
  have h0 : toNNReal (0 : I)=0 := by ext; simp
  have h1 : toNNReal (symm (0 : I))=1 := by ext; simp
  have hc : (tetraTrackCone (0,z)).val =
      ![(path2Cone z).val 0, toNNReal (symm (0 : I))*(path2Cone z).val 1,
        toNNReal (0 : I)*(path2Cone z).val 1, (path2Cone z).val 2] := rfl
  rw [hc,h0,h1,one_mul,zero_mul]
  fin_cases j
  · exact (SimplexCategory.topFace_atImage (2 : Fin 4) (path2Cone z) 0).symm
  · exact (SimplexCategory.topFace_atImage (2 : Fin 4) (path2Cone z) 1).symm
  · exact (SimplexCategory.topFace_omitted (2 : Fin 4) (path2Cone z)).symm
  · exact (SimplexCategory.topFace_atImage (2 : Fin 4) (path2Cone z) 2).symm

theorem tetraTrackCone_atTarget (z : I×I) :
    tetraTrackCone (1,z) = SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 4)) (path2Cone z) := by
  apply SimplexCategory.toTopObj.ext
  funext j
  have h0 : toNNReal (symm (1 : I))=0 := by ext; simp
  have h1 : toNNReal (1 : I)=1 := by ext; simp
  have hc : (tetraTrackCone (1,z)).val =
      ![(path2Cone z).val 0, toNNReal (symm (1 : I))*(path2Cone z).val 1,
        toNNReal (1 : I)*(path2Cone z).val 1, (path2Cone z).val 2] := rfl
  rw [hc,h0,h1,one_mul,zero_mul]
  fin_cases j
  · exact (SimplexCategory.topFace_atImage (1 : Fin 4) (path2Cone z) 0).symm
  · exact (SimplexCategory.topFace_omitted (1 : Fin 4) (path2Cone z)).symm
  · exact (SimplexCategory.topFace_atImage (1 : Fin 4) (path2Cone z) 1).symm
  · exact (SimplexCategory.topFace_atImage (1 : Fin 4) (path2Cone z) 2).symm

/-- An actual homotopy of tracks, relative to all four boundary edges,
descends through the pinched tetrahedron quotient. -/
noncomputable def tetrahedronOfRelativeTrackExact {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {p q : Path a b} {F G : Path.Homotopy p q}
    (R : F.toContinuousMap.HomotopyRel G.toContinuousMap trackBoundary) :
    {T : C((SimplexCategory.mk 3).toTopObj,Y) // ∀ z, T (tetraTrackCone z) = R z} := by
  let decode : (SimplexCategory.mk 3).toTopObj → I×(I×I) :=
    fun x => (tetraTrackCone_surjective x).choose
  have spec (x : (SimplexCategory.mk 3).toTopObj) : tetraTrackCone (decode x)=x :=
    (tetraTrackCone_surjective x).choose_spec
  have equal (v w : I×(I×I)) (h : tetraTrackCone v = tetraTrackCone w) : R v = R w := by
    obtain ⟨u,⟨s,t⟩⟩ := v
    obtain ⟨v,⟨q,w⟩⟩ := w
    change SimplexCategory.splitTriangle (u,path2Cone (s,t)) =
      SimplexCategory.splitTriangle (v,path2Cone (q,w)) at h
    obtain ⟨hC,hU⟩ := SimplexCategory.splitTriangle_fibers h
    have endpoint (l m : I) : R (l,(m,0)) = a := by
      exact (R.prop' l (m,0) (Or.inr (Or.inr (Or.inl rfl)))).trans (F.source m)
    rcases path2Cone_fibers _ _ hC with hE|⟨ht,hw⟩
    · injection hE with hs ht
      subst q
      subst w
      rcases hU with rfl|h0
      · rfl
      · rcases cone_middle_zero s t h0 with rfl|rfl
        · exact (R.prop' u (1,t) (Or.inr (Or.inl rfl))).trans
            (R.prop' v (1,t) (Or.inr (Or.inl rfl))).symm
        · rw [endpoint,endpoint]
    · change t=0 at ht
      change w=0 at hw
      subst t
      subst w
      rw [endpoint,endpoint]
  have fiberEq (z : I×(I×I)) : R (decode (tetraTrackCone z)) = R z :=
    equal _ _ (spec _)
  refine ⟨⟨R∘decode,(tetraTrackCone_quotient.continuous_iff).mpr ?_⟩, fiberEq⟩
  have eq : (R∘decode)∘tetraTrackCone = R := funext fiberEq
  rw [eq]
  exact R.continuous

end HigherLambdaModel.Lambda.ExtensionalKan
