module

public import Mathlib
public import AutomaticCoherence.TetrahedronNativeFaceEvaluation
public import AutomaticCoherence.NativeRealizedTrackClasses

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory unitInterval TetrahedronGeometry

variable (K : KanComplex)
variable {a b c d : K.Obj}
variable {p01 : K.PathSpace a b} {p02 : K.PathSpace a c} {p03 : K.PathSpace a d}
variable {p12 : K.PathSpace b c} {p13 : K.PathSpace b d} {p23 : K.PathSpace c d}
variable {τ0 : K.Triangle p12 p13 p23} {τ1 : K.Triangle p02 p03 p23}
variable {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
variable (T : K.Tetrahedron τ0 τ1 τ2 τ3)

private noncomputable abbrev tet := K.toSimplicialSet.characteristicMap 3 T.simplex

private theorem eval01 (t : I) : tet K T (e01 t)=K.realizedEdge p01 t :=
  (congrArg (tet K T) (face3_edge2 t)).symm.trans (first_eval K τ3 T.simplex 3 T.face3 t)
private theorem eval02 (t : I) : tet K T (e02 t)=K.realizedEdge p02 t :=
  (congrArg (tet K T) (face3_edge1 t)).symm.trans (diagonal_eval K τ3 T.simplex 3 T.face3 t)
private theorem eval03 (t : I) : tet K T (e03 t)=K.realizedEdge p03 t :=
  (congrArg (tet K T) (face1_edge1 t)).symm.trans (diagonal_eval K τ1 T.simplex 1 T.face1 t)
private theorem eval12 (t : I) : tet K T (e12 t)=K.realizedEdge p12 t :=
  (congrArg (tet K T) (face3_edge0 t)).symm.trans (second_eval K τ3 T.simplex 3 T.face3 t)
private theorem eval13 (t : I) : tet K T (e13 t)=K.realizedEdge p13 t :=
  (congrArg (tet K T) (face2_edge0 t)).symm.trans (second_eval K τ2 T.simplex 2 T.face2 t)
private theorem eval23 (t : I) : tet K T (e23 t)=K.realizedEdge p23 t :=
  (congrArg (tet K T) (face0_edge0 t)).symm.trans (second_eval K τ0 T.simplex 0 T.face0 t)

private theorem eval012 (z : I×I) : tet K T (triangle012 z)=K.realizedTriangleHomotopy τ3 z :=
  triangle_eval K τ3 T.simplex 3 T.face3 e01 e02 e12 face3_edge2 face3_edge1 face3_edge0 z
private theorem eval023 (z : I×I) : tet K T (triangle023 z)=K.realizedTriangleHomotopy τ1 z :=
  triangle_eval K τ1 T.simplex 1 T.face1 e02 e03 e23 face1_edge2 face1_edge1 face1_edge0 z
private theorem eval123 (z : I×I) : tet K T (triangle123 z)=K.realizedTriangleHomotopy τ0 z :=
  triangle_eval K τ0 T.simplex 0 T.face0 e12 e13 e23 face0_edge2 face0_edge1 face0_edge0 z
private theorem eval013 (z : I×I) : tet K T (triangle013 z)=K.realizedTriangleHomotopy τ2 z :=
  triangle_eval K τ2 T.simplex 2 T.face2 e01 e03 e13 face2_edge2 face2_edge1 face2_edge0 z

include T in
/-- Manuscript Lemma 4.2: the literal four actual native triangle
faces and the standard ambient path associator satisfy the
tetrahedron equation as genuine classes relative to all four sides. -/
theorem KanComplex.geometric_tetrahedron_equation :
    let A := Path.Homotopy.transAssoc (K.realizedEdge p01) (K.realizedEdge p12) (K.realizedEdge p23)
    let left := ((K.realizedTriangleHomotopy τ3).hcomp (Path.Homotopy.refl (K.realizedEdge p23))).trans
      (K.realizedTriangleHomotopy τ1)
    let right := (A.trans ((Path.Homotopy.refl (K.realizedEdge p01)).hcomp (K.realizedTriangleHomotopy τ0))).trans
      (K.realizedTriangleHomotopy τ2)
    Nonempty (left.toContinuousMap.HomotopyRel right.toContinuousMap trackBoundary) := by
  intro A left right
  let f := tet K T
  let a := Path.Homotopy.transAssoc e01 e12 e23
  let L := (triangle012.hcomp (Path.Homotopy.refl e23)).trans triangle023
  let R := (a.trans ((Path.Homotopy.refl e01).hcomp triangle123)).trans triangle013
  have hL : f.comp L.toContinuousMap = left.toContinuousMap := by
    apply ContinuousMap.ext
    intro z
    exact GeometricTrack.trans_eval f _ _ _ _
      (GeometricTrack.hcomp_eval f _ _ _ _ (eval012 K T) (fun z => eval23 K T z.2))
      (eval023 K T) z
  have hR : f.comp R.toContinuousMap = right.toContinuousMap := by
    apply ContinuousMap.ext
    intro z
    exact GeometricTrack.trans_eval f _ _ _ _
      (GeometricTrack.trans_eval f _ _ _ _
        (GeometricTrack.associator_eval f e01 e12 e23
          (K.realizedEdge p01) (K.realizedEdge p12) (K.realizedEdge p23)
          (eval01 K T) (eval12 K T) (eval23 K T))
        (GeometricTrack.hcomp_eval f _ _ _ _ (fun z => eval01 K T z.2) (eval123 K T)))
      (eval013 K T) z
  let H := AutomaticCoherence.Geometric.tetrahedronTrackEquation (SimplexCategory.mk 3)
    f e01 e02 e03 e12 e13 e23 triangle012 triangle023 triangle123 triangle013 a
  exact ⟨H.cast hL hR⟩

end HigherLambdaModel.Lambda.ExtensionalKan
