module

public import Mathlib
public import AutomaticCoherence.NativeRealizedPath2

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan

private theorem topMap_comp_point {a b c : SimplexCategory} (f : a⟶b) (g : b⟶c)
    (x : a.toTopObj) :
    SimplexCategory.toTopMap (f≫g) x =
      SimplexCategory.toTopMap g (SimplexCategory.toTopMap f x) :=
  congrArg (fun h : SimplexCategory.nnToTop₀.obj a ⟶ SimplexCategory.nnToTop₀.obj c => h x)
    (SimplexCategory.nnToTop₀.map_comp f g)

private theorem topMap_id_point (a : SimplexCategory) (x : a.toTopObj) :
    SimplexCategory.toTopMap (𝟙 a) x = x :=
  congrArg (fun h : SimplexCategory.nnToTop₀.obj a ⟶ SimplexCategory.nnToTop₀.obj a => h x)
    (SimplexCategory.nnToTop₀.map_id a)

private noncomputable def tetraSide (i : Fin 4) (z : I×I) : (SimplexCategory.mk 3).toTopObj :=
  SimplexCategory.toTopMap (SimplexCategory.δ i) (path2Cone z)

private noncomputable def tetraMix : C(I×(I×I),(SimplexCategory.mk 3).toTopObj) :=
  ⟨fun z => SimplexCategory.mix (SimplexCategory.mk 3) z.1 (tetraSide 2 z.2) (tetraSide 1 z.2),
    (SimplexCategory.continuous_mix _).comp
      (continuous_fst.prodMk
        (((SimplexCategory.continuous_toTopMap (SimplexCategory.δ (2 : Fin 4))).comp
          (path2Cone.continuous.comp continuous_snd)).prodMk
         ((SimplexCategory.continuous_toTopMap (SimplexCategory.δ (1 : Fin 4))).comp
          (path2Cone.continuous.comp continuous_snd))))⟩

private theorem tetra_atTarget (t : I) : tetraSide 2 (1,t) = tetraSide 1 (1,t) := by
  unfold tetraSide
  rw [path2Cone_atTarget, ←topMap_comp_point, ←topMap_comp_point]
  apply congrArg (fun g => SimplexCategory.toTopMap g (edgeParameter t))
  exact SimplexCategory.δ_comp_δ (i:=(1 : Fin 3)) (j:=(1 : Fin 3)) le_rfl

private theorem tetra_atStart (s : I) : tetraSide 2 (s,0) = tetraSide 1 (s,0) := by
  unfold tetraSide
  rw [path2Cone_atStart]
  exact tetra_atTarget 0

private theorem tetraSide_end_zero (i : Fin 4) (hi : i=1 ∨ i=2) (s : I) :
    (tetraSide i (s,1)).val (0 : Fin 4) = 0 := by
  have hz : i.succAbove (0 : Fin 3) = 0 := by rcases hi with rfl|rfl <;> decide
  unfold tetraSide
  rw [←hz, SimplexCategory.topFace_atImage]
  exact path2Cone_atEnd s

private theorem tetraMix_end_zero (u s : I) :
    (tetraMix (u,(s,1))).val (0 : Fin 4)=0 := by
  change unitInterval.toNNReal (unitInterval.symm u) * (tetraSide 2 (s,1)).val 0 +
    unitInterval.toNNReal u * (tetraSide 1 (s,1)).val 0 = 0
  rw [tetraSide_end_zero 2 (Or.inr rfl), tetraSide_end_zero 1 (Or.inl rfl)]
  simp

private theorem tetraSide_source_left (t : I) :
    tetraSide 2 (0,t) =
      SimplexCategory.toTopMap (SimplexCategory.δ (3 : Fin 4))
        (SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter t)) := by
  unfold tetraSide
  rw [path2Cone_atSource, ←topMap_comp_point, ←topMap_comp_point]
  apply congrArg (fun g => SimplexCategory.toTopMap g (edgeParameter t))
  exact (SimplexCategory.δ_comp_δ (i:=(2 : Fin 3)) (j:=(2 : Fin 3)) le_rfl).symm

private theorem tetraSide_source_right (t : I) :
    tetraSide 1 (0,t) =
      SimplexCategory.toTopMap (SimplexCategory.δ (3 : Fin 4))
        (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter t)) := by
  unfold tetraSide
  rw [path2Cone_atSource, ←topMap_comp_point, ←topMap_comp_point]
  apply congrArg (fun g => SimplexCategory.toTopMap g (edgeParameter t))
  exact (SimplexCategory.δ_comp_δ (i:=(1 : Fin 3)) (j:=(2 : Fin 3)) (by decide)).symm

private theorem fullyDegenerate2_characteristic (K : KanComplex) (b : K.Obj)
    (z : (SimplexCategory.mk 2).toTopObj) :
    K.toSimplicialSet.characteristicMap 2 (K.reflPath2 (K.reflPath b)).simplex z =
      K.toSimplicialSet.realizedVertex b := by
  let S := K.toSimplicialSet
  have h := S.characteristicMap_degen 1 (1 : Fin 2) (K.degen 0 0 b) z
  change S.characteristicMap 2 (K.reflPath2 (K.reflPath b)).simplex z = _ at h
  rw [h]
  have h' := S.characteristicMap_degen 0 (0 : Fin 1) b
    (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) z)
  change S.characteristicMap 1 (K.degen 0 0 b)
    (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) z) = _ at h'
  rw [h']
  have hv : SimplexCategory.toTopMap (SimplexCategory.σ (0 : Fin 1))
    (SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) z) =
      (default : (SimplexCategory.mk 0).toTopObj) :=
    @Subsingleton.elim ((SimplexCategory.mk 0).toTopObj) inferInstance _ _
  rw [hv]
  rfl

private theorem tetraMix_source_deg (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    {η θ : K.Path2 p q} (ξ : K.Path3 η θ) (u t : I) :
    K.toSimplicialSet.characteristicMap 3 ξ.simplex (tetraMix (u,(0,t))) = K.realizedEdge p t := by
  let S := K.toSimplicialSet
  let l := SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter t)
  let r := SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter t)
  change S.characteristicMap 3 ξ.simplex
      (SimplexCategory.mix (SimplexCategory.mk 3) u (tetraSide 2 (0,t)) (tetraSide 1 (0,t))) =
    S.characteristicMap 1 p.simplex (edgeParameter t)
  rw [tetraSide_source_left, tetraSide_source_right, ←SimplexCategory.toTopMap_mix,
    ←S.characteristicMap_face 2 (3 : Fin 4)]
  change S.characteristicMap 2 (K.face 2 3 ξ.simplex) (SimplexCategory.mix (SimplexCategory.mk 2) u l r) = _
  rw [ξ.face3]
  have h := S.characteristicMap_degen 1 (1 : Fin 2) p.simplex (SimplexCategory.mix (SimplexCategory.mk 2) u l r)
  change S.characteristicMap 2 (K.reflPath2 p).simplex _ = _ at h
  rw [h, SimplexCategory.toTopMap_mix]
  have hl : SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) l = edgeParameter t := by
    dsimp [l]
    have hs : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ :=
      SimplexCategory.δ_comp_σ_succ (i:=(1 : Fin 2))
    rw [←topMap_comp_point, hs, topMap_id_point]
  have hr : SimplexCategory.toTopMap (SimplexCategory.σ (1 : Fin 2)) r = edgeParameter t := by
    dsimp [r]
    have hs : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ :=
      SimplexCategory.δ_comp_σ_self (i:=(1 : Fin 2))
    rw [←topMap_comp_point, hs, topMap_id_point]
  rw [hl,hr,SimplexCategory.mix_self]

/-- All four boundary edges of a path-homotopy square are fixed. -/
def trackBoundary : Set (I×I) := {z | z.1=0 ∨ z.1=1 ∨ z.2=0 ∨ z.2=1}

/-- One actual native Path3, with precisely the source-degenerate fourth
face and fully degenerate first face, realizes to a homotopy of the two
geometric track squares relative to all four boundary edges. -/
noncomputable def KanComplex.realizedPath3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} {η θ : K.Path2 p q} (ξ : K.Path3 η θ) :
    (K.realizedPath2 η).toContinuousMap.HomotopyRel
      (K.realizedPath2 θ).toContinuousMap trackBoundary := by
  let S := K.toSimplicialSet
  let F := (S.characteristicMap 3 ξ.simplex).comp tetraMix
  have left (z : I×I) :
      S.characteristicMap 3 ξ.simplex (tetraSide 2 z) = K.realizedPath2 η z := by
    unfold tetraSide
    rw [←S.characteristicMap_face 2 (2 : Fin 4), K.realizedPath2_apply]
    change S.characteristicMap 2 (K.face 2 2 ξ.simplex) _ = _
    rw [ξ.face2]
  have right (z : I×I) :
      S.characteristicMap 3 ξ.simplex (tetraSide 1 z) = K.realizedPath2 θ z := by
    unfold tetraSide
    rw [←S.characteristicMap_face 2 (1 : Fin 4), K.realizedPath2_apply]
    change S.characteristicMap 2 (K.face 2 1 ξ.simplex) _ = _
    rw [ξ.face1]
  refine { toHomotopy := ⟨F, ?_, ?_⟩, prop' := ?_ }
  · intro z
    change S.characteristicMap 3 ξ.simplex
      (SimplexCategory.mix (SimplexCategory.mk 3) 0 (tetraSide 2 z) (tetraSide 1 z)) = K.realizedPath2 η z
    rw [SimplexCategory.mix_zero, left]
  · intro z
    change S.characteristicMap 3 ξ.simplex
      (SimplexCategory.mix (SimplexCategory.mk 3) 1 (tetraSide 2 z) (tetraSide 1 z)) = K.realizedPath2 θ z
    rw [SimplexCategory.mix_one, right]
  · intro u z hz
    rcases z with ⟨s,t⟩
    rcases hz with hs|hs|ht|ht
    · change s=0 at hs
      subst s
      exact (tetraMix_source_deg K ξ u t).trans ((K.realizedPath2 η).apply_zero t).symm
    · change s=1 at hs
      subst s
      change S.characteristicMap 3 ξ.simplex
          (SimplexCategory.mix (SimplexCategory.mk 3) u (tetraSide 2 (1,t)) (tetraSide 1 (1,t))) = _
      rw [←tetra_atTarget t, SimplexCategory.mix_self, left]
      rfl
    · change t=0 at ht
      subst t
      change S.characteristicMap 3 ξ.simplex
          (SimplexCategory.mix (SimplexCategory.mk 3) u (tetraSide 2 (s,0)) (tetraSide 1 (s,0))) = _
      rw [←tetra_atStart s, SimplexCategory.mix_self, left]
      rfl
    · change t=1 at ht
      subst t
      change S.characteristicMap 3 ξ.simplex (tetraMix (u,(s,1))) = _
      obtain ⟨v,hv⟩ := SimplexCategory.topFace_image (0 : Fin 4) _ (tetraMix_end_zero u s)
      rw [←hv, ←S.characteristicMap_face 2 (0 : Fin 4)]
      change S.characteristicMap 2 (K.face 2 0 ξ.simplex) v = _
      rw [ξ.face0]
      exact (fullyDegenerate2_characteristic K b v).trans ((K.realizedPath2 η).target s).symm

end HigherLambdaModel.Lambda.ExtensionalKan
