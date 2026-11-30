module

public import AutomaticCoherence.NativeRealizedEdge
public import AutomaticCoherence.TopologicalFaceCoordinates
public import AutomaticCoherence.TopologicalSimplexMix
public import AutomaticCoherence.GeometricCollapsedFace
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Read a characteristic map as a continuous map on unlifted
barycentric coordinates. -/
noncomputable def SimplicialSet.characteristicMap (S : SimplicialSet) (n : Nat) (x : S.Simplex n) :
    C((SimplexCategory.mk n).toTopObj,S.realization) :=
  (S.characteristic n x).hom.comp ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩

theorem SimplicialSet.characteristicMap_face (S : SimplicialSet) (n : Nat)
    (i : Fin (n+2)) (x : S.Simplex (n+1)) (t : (SimplexCategory.mk n).toTopObj) :
    S.characteristicMap n (S.face n i.val x) t =
      S.characteristicMap (n+1) x (SimplexCategory.toTopMap (SimplexCategory.δ i) t) := by
  unfold SimplicialSet.characteristicMap
  rw [S.characteristic_face]
  rfl

theorem SimplicialSet.characteristicMap_degen (S : SimplicialSet) (n : Nat)
    (i : Fin (n+1)) (x : S.Simplex n) (t : (SimplexCategory.mk (n+1)).toTopObj) :
    S.characteristicMap (n+1) (S.degen n i.val x) t =
      S.characteristicMap n x (SimplexCategory.toTopMap (SimplexCategory.σ i) t) := by
  unfold SimplicialSet.characteristicMap
  rw [S.characteristic_degen]
  rfl

private noncomputable def faceCurve (i : Fin 3) : C(I,(SimplexCategory.mk 2).toTopObj) :=
  ⟨fun t => SimplexCategory.toTopMap (SimplexCategory.δ i) (edgeParameter t),
   (SimplexCategory.continuous_toTopMap _).comp
     (SimplexCategory.toTopObjOneHomeo.symm.continuous.comp unitInterval.continuous_symm)⟩

private theorem faceCurve_source :
    faceCurve 2 0 = faceCurve 1 0 := by
  change SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter 0) =
    SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter 0)
  rw [edgeParameter_zero]
  have h := SimplexCategory.δ_comp_δ (i:=(1 : Fin 2)) (j:=(1 : Fin 2)) le_rfl
  let x := (default : (SimplexCategory.mk 0).toTopObj)
  calc
    _ = SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) x :=
      (congrArg (fun f : SimplexCategory.nnToTop₀.obj (SimplexCategory.mk 0) ⟶
        SimplexCategory.nnToTop₀.obj (SimplexCategory.mk 2) => f x)
        (SimplexCategory.nnToTop₀.map_comp (SimplexCategory.δ (1 : Fin 2))
          (SimplexCategory.δ (2 : Fin 3)))).symm
    _ = SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) x := by
      exact congrArg (fun f => SimplexCategory.toTopMap f x) h
    _ = _ := congrArg (fun f : SimplexCategory.nnToTop₀.obj (SimplexCategory.mk 0) ⟶
        SimplexCategory.nnToTop₀.obj (SimplexCategory.mk 2) => f x)
        (SimplexCategory.nnToTop₀.map_comp (SimplexCategory.δ (1 : Fin 2))
          (SimplexCategory.δ (1 : Fin 3)))

private theorem faceCurve_target_in_face (i : Fin 3) (hi : i=1 ∨ i=2) :
    (faceCurve i 1).val (0 : Fin 3) = 0 := by
  have hz : i.succAbove (0 : Fin 2) = 0 := by rcases hi with rfl|rfl <;> decide
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) (edgeParameter 1)).val (0 : Fin 3) = 0
  rw [← hz, SimplexCategory.topFace_atImage]
  apply NNReal.eq
  simp [edgeParameter, SimplexCategory.toTopObjOneHomeo]

/-- The actual characteristic map of a native Path2 sends the face opposite
its initial vertex to the original target vertex, since that face is the
degenerate native edge at the target. -/
theorem KanComplex.path2_collapsed_face (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) (x : (SimplexCategory.mk 2).toTopObj)
    (hx : x.val (0 : Fin 3) = 0) :
    K.toSimplicialSet.characteristicMap 2 η.simplex x = K.toSimplicialSet.realizedVertex b := by
  obtain ⟨y,rfl⟩ := SimplexCategory.topFace_image (0 : Fin 3) x hx
  rw [←K.toSimplicialSet.characteristicMap_face 1 (0 : Fin 3) η.simplex y]
  change K.toSimplicialSet.characteristicMap 1 (K.face 1 0 η.simplex) y = _
  rw [η.face0]
  change K.toSimplicialSet.characteristicMap 1 (K.degen 0 0 b) y = _
  have h := K.toSimplicialSet.characteristicMap_degen 0 (0 : Fin 1) b y
  change K.toSimplicialSet.characteristicMap 1 (K.degen 0 0 b) y = _ at h
  rw [h]
  have he : SimplexCategory.toTopMap (SimplexCategory.σ (0 : Fin 1)) y =
      (default : (SimplexCategory.mk 0).toTopObj) :=
    @Subsingleton.elim ((SimplexCategory.mk 0).toTopObj) inferInstance _ _
  rw [he]
  rfl

/-- Realize an original native Path2 as the exact cone track between the
realized original edges. The cone interpolates the geometric face-2 and
face-1 paths in the native simplex and is constant along the collapsed
face-0 terminal edge. -/
noncomputable def KanComplex.realizedPath2 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    Path.Homotopy (K.realizedEdge p) (K.realizedEdge q) := by
  let S := K.toSimplicialSet
  let v := S.characteristicMap 2 η.simplex
  have hf : v.comp (faceCurve 2) = (K.realizedEdge p).toContinuousMap := by
    ext t
    change S.characteristicMap 2 η.simplex (SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter t)) =
      S.characteristicMap 1 p.simplex (edgeParameter t)
    rw [←S.characteristicMap_face 1 (2 : Fin 3)]
    change S.characteristicMap 1 (K.face 1 2 η.simplex) (edgeParameter t) = _
    rw [η.face2]
  have hg : v.comp (faceCurve 1) = (K.realizedEdge q).toContinuousMap := by
    ext t
    change S.characteristicMap 2 η.simplex (SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter t)) =
      S.characteristicMap 1 q.simplex (edgeParameter t)
    rw [←S.characteristicMap_face 1 (1 : Fin 3)]
    change S.characteristicMap 1 (K.face 1 1 η.simplex) (edgeParameter t) = _
    rw [η.face1]
  have h := AutomaticCoherence.Geometric.characteristicHomotopyRelOfCollapsedFace
    (SimplexCategory.mk 2) v 0
    (fun x y hx hy => (K.path2_collapsed_face η x hx).trans (K.path2_collapsed_face η y hy).symm)
    (faceCurve 2) (faceCurve 1) ({0,1} : Set I) (by
      intro t ht
      rcases ht with rfl|rfl
      · exact Or.inl faceCurve_source
      · exact Or.inr ⟨faceCurve_target_in_face 2 (Or.inr rfl),faceCurve_target_in_face 1 (Or.inl rfl)⟩)
  exact h.cast hf hg

/-- The barycentric cone in the actual standard triangle used by every
native Path2. -/
noncomputable def path2Cone : C(I×I,(SimplexCategory.mk 2).toTopObj) :=
  ⟨fun z => SimplexCategory.mix (SimplexCategory.mk 2) z.1 (faceCurve 2 z.2) (faceCurve 1 z.2),
    (SimplexCategory.continuous_mix _).comp
      (continuous_fst.prodMk
        (((faceCurve 2).continuous.comp continuous_snd).prodMk
          ((faceCurve 1).continuous.comp continuous_snd)))⟩

theorem path2Cone_atSource (t : I) :
    path2Cone (0,t) = SimplexCategory.toTopMap (SimplexCategory.δ (2 : Fin 3)) (edgeParameter t) := by
  exact SimplexCategory.mix_zero _ _ _

theorem path2Cone_atTarget (t : I) :
    path2Cone (1,t) = SimplexCategory.toTopMap (SimplexCategory.δ (1 : Fin 3)) (edgeParameter t) := by
  exact SimplexCategory.mix_one _ _ _

theorem path2Cone_atStart (s : I) :
    path2Cone (s,0) = path2Cone (1,0) := by
  change SimplexCategory.mix (SimplexCategory.mk 2) s (faceCurve 2 0) (faceCurve 1 0) =
    SimplexCategory.mix (SimplexCategory.mk 2) 1 (faceCurve 2 0) (faceCurve 1 0)
  rw [faceCurve_source, SimplexCategory.mix_self, SimplexCategory.mix_one]

theorem path2Cone_atEnd (s : I) : (path2Cone (s,1)).val (0 : Fin 3) = 0 := by
  change unitInterval.toNNReal (unitInterval.symm s) * (faceCurve 2 1).val (0 : Fin 3) +
    unitInterval.toNNReal s * (faceCurve 1 1).val (0 : Fin 3) = 0
  rw [faceCurve_target_in_face 2 (Or.inr rfl), faceCurve_target_in_face 1 (Or.inl rfl)]
  simp

theorem KanComplex.realizedPath2_apply (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) (z : I×I) :
    K.realizedPath2 η z = K.toSimplicialSet.characteristicMap 2 η.simplex (path2Cone z) :=
  rfl

end HigherLambdaModel.Lambda.ExtensionalKan
