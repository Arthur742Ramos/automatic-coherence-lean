module

public import Mathlib
public import AutomaticCoherence.NativeGeometricHorizontalTransport

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrack GeometricTrackClasses
variable (K : KanComplex)

/-! This file imposes only the literal constructor boundaries, not
any relation between selected interiors or a shared filler function. -/

theorem KanComplex.realized_left_whisker_of_boundary {x a b : K.Obj}
    (r : K.PathSpace x a) {p q : K.PathSpace a b} {m n : K.PathSpace x b}
    (η : K.Path2 p q) (F : K.Triangle r m p) (G : K.Triangle r n q)
    (ω : K.Path2 m n) (W : K.Tetrahedron η.toTriangle ω.toTriangle G F) :
    classOf (K.realizedTriangleHomotopy F) ≫ classOf (K.realizedPath2 ω) =
    horizontal (𝟙 (PObj (K.realizedEdge r))) (classOf (K.realizedPath2 η)) ≫
      classOf (K.realizedTriangleHomotopy G) := by
  let R := K.realizedEdge r
  let P := K.realizedEdge p
  let E := K.realizedEdge (K.reflPath b)
  let hE : E=Path.refl _ := K.realizedRefl b
  let U := rightUnitAt (R.trans P) E hE
  have h := (classOf_eq_iff _ _).mpr (K.geometric_tetrahedron_equation W)
  simp only [classOf_trans] at h
  rw [K.realized_pinched_transport ω,←Category.assoc _ _
    (classOf (K.realizedPath2 ω)),rightUnitAt_natural (K.realizedTriangleHomotopy F) (K.realizedEdge (K.reflPath b)) (K.realizedRefl b)] at h
  simp only [classOf_hcomp,classOf_refl,K.realized_pinched_transport η] at h
  have split := horizontal_comp (𝟙 (PObj (K.realizedEdge r))) (𝟙 (PObj (K.realizedEdge r)))
    (classOf (rightUnitAt (K.realizedEdge p) (K.realizedEdge (K.reflPath b)) (K.realizedRefl b)))
    (classOf (K.realizedPath2 η))
  rw [Category.id_comp] at split
  rw [split,←Category.assoc] at h
  have u := rightUnitAt_assoc (K.realizedEdge r) (K.realizedEdge p)
    (K.realizedEdge (K.reflPath b)) (K.realizedRefl b)
  simp only [classOf_hcomp,classOf_refl] at u
  rw [u] at h
  apply (cancel_epi (classOf U)).mp
  simpa only [Category.assoc,Category.id_comp] using h


theorem KanComplex.realized_right_whisker_of_boundary {a b c : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) (r : K.PathSpace b c)
    {m n : K.PathSpace a c} (F₀ : K.Triangle p m r) (G₀ : K.Triangle q n r)
    (I : K.Path2 q p)
    (hi : classOf (K.realizedPath2 I)=Groupoid.inv (classOf (K.realizedPath2 η)))
    (U : K.Triangle q m r) (ω : K.Path2 m n)
    (W₁ : K.Tetrahedron (K.sourceDegenerateTriangle r) F₀ U I.toTriangle)
    (W₂ : K.Tetrahedron (K.reflPath2 r).toTriangle ω.toTriangle G₀ U) :
    classOf (K.realizedTriangleHomotopy F₀) ≫ classOf (K.realizedPath2 ω) =
    horizontal (classOf (K.realizedPath2 η)) (𝟙 (PObj (K.realizedEdge r))) ≫
      classOf (K.realizedTriangleHomotopy G₀) := by
  let Q := K.realizedEdge q
  let E := K.realizedEdge (K.reflPath b)
  let R := K.realizedEdge r
  let hE : E=Path.refl _ := K.realizedRefl b
  let H := classOf (K.realizedPath2 η)
  let B := horizontal (classOf (rightUnitAt Q E hE)) (𝟙 (PObj R))
  let W := classOf (K.realizedTriangleHomotopy U)
  let F := classOf (K.realizedTriangleHomotopy F₀)
  let G := classOf (K.realizedTriangleHomotopy G₀)
  have h := (classOf_eq_iff _ _).mpr
    (K.geometric_tetrahedron_equation W₁)
  simp only [classOf_trans,classOf_hcomp,classOf_refl,K.realized_pinched_transport I,
    K.realized_source_degenerate_transport,hi] at h
  rw [ambientTriangleAt Q E R hE,←Category.id_comp (𝟙 (PObj R)),horizontal_comp] at h
  have j : horizontal (Groupoid.inv H) (𝟙 (PObj R)) ≫ F=W := by
    apply (cancel_epi B).mp
    simpa only [Category.assoc,Category.id_comp] using h
  have j' : F = horizontal H (𝟙 (PObj R)) ≫ W := by
    rw [←j,←Category.assoc,←horizontal_comp,Groupoid.comp_inv,Category.id_comp,horizontal_id,Category.id_comp]
  change F ≫ classOf (K.realizedPath2 ω) = _
  rw [K.realized_triangle_transport_of_tetrahedron U G₀ ω W₂]
  change F ≫ (Groupoid.inv W ≫ G)=horizontal H (𝟙 (PObj R)) ≫ G
  rw [j',Category.assoc,←Category.assoc W,Groupoid.comp_inv,Category.id_comp]

theorem KanComplex.realized_associator_of_boundary {a b c d : K.Obj}
    {p : K.PathSpace a b} {q : K.PathSpace b c} {r : K.PathSpace c d}
    {pq : K.PathSpace a c} {qr : K.PathSpace b d} {m n : K.PathSpace a d}
    (B : K.Triangle p pq q) (C : K.Triangle q qr r)
    (M : K.Triangle pq m r) (N : K.Triangle p n qr)
    (U : K.Triangle p m qr) (ω : K.Path2 m n)
    (W₁ : K.Tetrahedron C M U B)
    (W₂ : K.Tetrahedron (K.reflPath2 qr).toTriangle ω.toTriangle N U) :
    (classOf ((K.realizedTriangleHomotopy B).hcomp (Path.Homotopy.refl (K.realizedEdge r))) ≫
      classOf (K.realizedTriangleHomotopy M)) ≫ classOf (K.realizedPath2 ω) =
    (classOf (Path.Homotopy.transAssoc (K.realizedEdge p) (K.realizedEdge q) (K.realizedEdge r)) ≫
      classOf ((Path.Homotopy.refl (K.realizedEdge p)).hcomp (K.realizedTriangleHomotopy C))) ≫
      classOf (K.realizedTriangleHomotopy N) := by
  have h := (classOf_eq_iff _ _).mpr (K.geometric_tetrahedron_equation W₁)
  simp only [classOf_trans] at h
  rw [K.realized_triangle_transport_of_tetrahedron U N ω W₂,h,Category.assoc,
    ←Category.assoc (classOf (K.realizedTriangleHomotopy U)),Groupoid.comp_inv,Category.id_comp]

end HigherLambdaModel.Lambda.ExtensionalKan
