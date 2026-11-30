module

public import Mathlib
public import AutomaticCoherence.TetrahedronStandardGeometricCharts
public import AutomaticCoherence.GeometricTrackCompositionNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.TetrahedronGeometry
open SimplexCategory unitInterval
open private curve firstEdge secondEdge diagonal triangleHomotopy from NativeRealizedComposition

theorem lifted_triangle_face (i : Fin 4) {a b c : (mk 3).toTopObj}
    (p : Path a b) (q : Path a c) (r : Path b c)
    (hp : ∀ t, toTopMap (δ i) (curve 2 t)=p t)
    (hq : ∀ t, toTopMap (δ i) (curve 1 t)=q t)
    (hr : ∀ t, toTopMap (δ i) (curve 0 t)=r t) (z : I×I) :
    toTopMap (δ i) (triangleHomotopy z) =
      AutomaticCoherence.Geometric.triangleTrack (mk 3) p q r z := by
  change toTopMap (δ i) (mix (mk 2) z.1 ((firstEdge.trans secondEdge) z.2) (diagonal z.2)) =
    mix (mk 3) z.1 ((p.trans r) z.2) (q z.2)
  have h := GeometricTrack.path_trans_eval ⟨toTopMap (δ i),continuous_toTopMap (δ i)⟩
    firstEdge secondEdge p r hp hr z.2
  change toTopMap (δ i) ((firstEdge.trans secondEdge) z.2)=(p.trans r) z.2 at h
  change ∀ t, toTopMap (δ i) (diagonal t)=q t at hq
  rw [toTopMap_mix,h,hq]

variable (K : KanComplex)
variable {a b c : K.Obj} {p : K.PathSpace a b} {q : K.PathSpace a c} {r : K.PathSpace b c}
variable (τ : K.Triangle p q r) (nativeTet : K.Simplex 3) (i : Fin 4)
variable (face : K.face 2 i.val nativeTet=τ.simplex)

private noncomputable abbrev charTet := K.toSimplicialSet.characteristicMap 3 nativeTet

include face
theorem face_characteristic (z : (mk 2).toTopObj) :
    charTet K nativeTet (toTopMap (δ i) z)=K.toSimplicialSet.characteristicMap 2 τ.simplex z := by
  rw [←K.toSimplicialSet.characteristicMap_face 2 i]
  change K.toSimplicialSet.characteristicMap 2 (K.face 2 i.val nativeTet) z=_
  rw [face]

theorem first_eval (t : I) :
    charTet K nativeTet (toTopMap (δ i) (curve 2 t))=K.realizedEdge p t := by
  rw [face_characteristic K τ nativeTet i face]
  change K.toSimplicialSet.characteristicMap 2 τ.simplex (toTopMap (δ (2:Fin 3)) (edgeParameter t))=_
  rw [←K.toSimplicialSet.characteristicMap_face 1 (2:Fin 3)]
  change K.toSimplicialSet.characteristicMap 1 (K.face 1 2 τ.simplex) (edgeParameter t)=_
  rw [τ.face2]
  rfl

theorem second_eval (t : I) :
    charTet K nativeTet (toTopMap (δ i) (curve 0 t))=K.realizedEdge r t := by
  rw [face_characteristic K τ nativeTet i face]
  change K.toSimplicialSet.characteristicMap 2 τ.simplex (toTopMap (δ (0:Fin 3)) (edgeParameter t))=_
  rw [←K.toSimplicialSet.characteristicMap_face 1 (0:Fin 3)]
  change K.toSimplicialSet.characteristicMap 1 (K.face 1 0 τ.simplex) (edgeParameter t)=_
  rw [τ.face0]
  rfl

theorem diagonal_eval (t : I) :
    charTet K nativeTet (toTopMap (δ i) (curve 1 t))=K.realizedEdge q t := by
  rw [face_characteristic K τ nativeTet i face]
  change K.toSimplicialSet.characteristicMap 2 τ.simplex (toTopMap (δ (1:Fin 3)) (edgeParameter t))=_
  rw [←K.toSimplicialSet.characteristicMap_face 1 (1:Fin 3)]
  change K.toSimplicialSet.characteristicMap 1 (K.face 1 1 τ.simplex) (edgeParameter t)=_
  rw [τ.face1]
  rfl

/-- Literal chart interpretation: the checked tetrahedral triangle
track projects exactly to the selected original native face track. -/
theorem triangle_eval {a' b' c' : (mk 3).toTopObj}
    (P : Path a' b') (Q : Path a' c') (R : Path b' c')
    (hp : ∀ t, toTopMap (δ i) (curve 2 t)=P t)
    (hq : ∀ t, toTopMap (δ i) (curve 1 t)=Q t)
    (hr : ∀ t, toTopMap (δ i) (curve 0 t)=R t) (z : I×I) :
    charTet K nativeTet (AutomaticCoherence.Geometric.triangleTrack (mk 3) P Q R z) =
      K.realizedTriangleHomotopy τ z := by
  rw [←lifted_triangle_face i P Q R hp hq hr,face_characteristic K τ nativeTet i face]
  rfl

end HigherLambdaModel.Lambda.ExtensionalKan.TetrahedronGeometry
