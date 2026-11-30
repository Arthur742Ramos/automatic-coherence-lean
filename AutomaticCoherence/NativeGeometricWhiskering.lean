module

public import Mathlib
public import AutomaticCoherence.NativeGeometricLeftUnitor
public import AutomaticCoherence.GeometricHorizontalClasses

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrack GeometricTrackClasses

theorem GeometricTrack.ambientTriangleAt {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (e : Path b b) (q : Path b c) (he : e=Path.refl b) :
    classOf (Path.Homotopy.transAssoc p e q) ≫
      horizontal (𝟙 (PObj p)) (classOf (leftUnitAt e q he)) =
    horizontal (classOf (rightUnitAt p e he)) (𝟙 (PObj q)) := by
  subst e
  exact (by
    have h := (classOf_eq_iff _ _).mpr (ambientTriangle p q)
    (simp only [classOf_trans,classOf_hcomp,classOf_refl,leftUnitAt,rightUnitAt] at h ⊢; exact h))

variable (K : KanComplex)

theorem KanComplex.realized_symm_transport {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) :
    classOf (K.realizedPath2 (K.symmPath2 η)) = Groupoid.inv (classOf (K.realizedPath2 η)) := by
  exact K.geometricLocalImage_inverse (VerticalClasses.ofPath2 K η)

/-- Whiskering by an actual native edge transports to geometric
horizontal whiskering, conjugated by the two chosen compositors. -/
theorem KanComplex.realized_left_whisker_transport {x a b : K.Obj}
    (r : K.PathSpace x a) {p q : K.PathSpace a b} (η : K.Path2 p q) :
    classOf (K.realizedCompHomotopy r p) ≫ classOf (K.realizedPath2 (K.whiskerLeftPath2 r η)) =
    horizontal (𝟙 (PObj (K.realizedEdge r))) (classOf (K.realizedPath2 η)) ≫
      classOf (K.realizedCompHomotopy r q) := by
  let R := K.realizedEdge r
  let P := K.realizedEdge p
  let E := K.realizedEdge (K.reflPath b)
  let hE : E=Path.refl _ := K.realizedRefl b
  let U := rightUnitAt (R.trans P) E hE
  have h := (classOf_eq_iff _ _).mpr (K.geometric_tetrahedron_equation (K.whiskerLeftTetrahedron r η))
  simp only [classOf_trans] at h
  rw [K.realized_pinched_transport (K.whiskerLeftPath2 r η),←Category.assoc _ _
    (classOf (K.realizedPath2 (K.whiskerLeftPath2 r η))),rightUnitAt_natural (K.realizedTriangleHomotopy (K.compTriangle r p)) (K.realizedEdge (K.reflPath b)) (K.realizedRefl b)] at h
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
  simp only [Category.assoc,Category.id_comp] at h ⊢; exact h

/-- Right whiskering transports to the actual horizontal product in
the same literal target and with the chosen compositors. -/
theorem KanComplex.realized_right_whisker_transport {a b c : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) (r : K.PathSpace b c) :
    classOf (K.realizedCompHomotopy p r) ≫ classOf (K.realizedPath2 (K.whiskerRightPath2 η r)) =
    horizontal (classOf (K.realizedPath2 η)) (𝟙 (PObj (K.realizedEdge r))) ≫
      classOf (K.realizedCompHomotopy q r) := by
  let Q := K.realizedEdge q
  let E := K.realizedEdge (K.reflPath b)
  let R := K.realizedEdge r
  let hE : E=Path.refl _ := K.realizedRefl b
  let H := classOf (K.realizedPath2 η)
  let B := horizontal (classOf (rightUnitAt Q E hE)) (𝟙 (PObj R))
  let W := classOf (K.realizedTriangleHomotopy (K.whiskerRightTriangle η r))
  let F := classOf (K.realizedCompHomotopy p r)
  let G := classOf (K.realizedCompHomotopy q r)
  have h := (classOf_eq_iff _ _).mpr
    (K.geometric_tetrahedron_equation (K.whiskerRightTriangleFillerTetrahedron η r))
  simp only [classOf_trans,classOf_hcomp,classOf_refl,K.realized_pinched_transport (K.symmPath2 η),
    K.realized_source_degenerate_transport,K.realized_symm_transport] at h
  rw [ambientTriangleAt Q E R hE,←Category.id_comp (𝟙 (PObj R)),horizontal_comp] at h
  have j : horizontal (Groupoid.inv H) (𝟙 (PObj R)) ≫ F=W := by
    apply (cancel_epi B).mp
    simp only [Category.assoc,Category.id_comp] at h ⊢; exact h
  have j' : F = horizontal H (𝟙 (PObj R)) ≫ W := by
    rw [←j,←Category.assoc,←horizontal_comp,Groupoid.comp_inv,Category.id_comp,horizontal_id,Category.id_comp]
  change F ≫ classOf (K.realizedPath2 (K.trianglePath2 (K.whiskerRightTriangle η r) (K.compTriangle q r))) = _
  rw [K.realized_triangle_comparison_transport]
  change F ≫ (Groupoid.inv W ≫ G)=horizontal H (𝟙 (PObj R)) ≫ G
  rw [j',Category.assoc,←Category.assoc W,Groupoid.comp_inv,Category.id_comp]

end HigherLambdaModel.Lambda.ExtensionalKan
