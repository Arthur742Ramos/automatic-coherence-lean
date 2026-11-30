module

public import Mathlib
public import AutomaticCoherence.GeometricRightUnitorNaturality
public import AutomaticCoherence.NativeGeometricPinchedNormalization

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrackClasses
open unitInterval

namespace GeometricTrack
variable {X : Type*} [TopologicalSpace X] {a b c : X}

noncomputable def rightUnitAt (p : Path a b) (e : Path b b) (he : e=Path.refl b) :
    (p.trans e).Homotopy p :=
  (Path.Homotopy.transRefl p).cast (by rw [he]) rfl

@[simp] theorem rightUnitAt_refl (p : Path a b) :
    rightUnitAt p (Path.refl b) rfl=Path.Homotopy.transRefl p := by
  ext z
  rfl

theorem rightUnitAt_assoc (p : Path a b) (q : Path b c) (e : Path c c)
    (he : e=Path.refl c) :
    classOf (Path.Homotopy.transAssoc p q e) ≫
      classOf ((Path.Homotopy.refl p).hcomp (rightUnitAt q e he)) =
    classOf (rightUnitAt (p.trans q) e he) := by
  subst e
  simp only [rightUnitAt_refl,← classOf_trans]
  exact (classOf_eq_iff _ _).mpr (ambientRight p q)

theorem rightUnitAt_natural {p q : Path a b} (H : p.Homotopy q) (e : Path b b)
    (he : e=Path.refl b) :
    classOf (H.hcomp (Path.Homotopy.refl e)) ≫ classOf (rightUnitAt q e he) =
    classOf (rightUnitAt p e he) ≫ classOf H := by
  subst e
  simp only [rightUnitAt_refl,← classOf_trans]
  exact (classOf_eq_iff _ _).mpr (ambientRightNaturality H)

/-- Whiskering by a fixed geometric path acts on genuine relative
classes, by the continuous path-space concatenation map. -/
theorem classOf_hcomp_left (p : Path a b) {q r : Path b c} {H J : q.Homotopy r}
    (h : classOf H=classOf J) :
    classOf ((Path.Homotopy.refl p).hcomp H)=classOf ((Path.Homotopy.refl p).hcomp J) := by
  let f : C(Path b c, Path a c) :=
    ⟨fun x => p.trans x, Path.continuous_trans.comp (continuous_const.prodMk continuous_id)⟩
  have shaped (A : q.Homotopy r) :
      asPath ((Path.Homotopy.refl p).hcomp A)=(asPath A).map f.continuous := by
    apply Path.ext
    funext t
    apply Path.ext
    funext u
    change ((Path.Homotopy.refl p).hcomp A) (t,u)=(p.trans (A.eval t)) u
    rw [Path.Homotopy.hcomp_apply,Path.trans_apply]
    split_ifs <;> rfl
  apply (classOf_eq_iff _ _).mpr
  apply (relative_iff_path_homotopic _ _).mpr
  rw [shaped,shaped]
  exact ((relative_iff_path_homotopic _ _).mp ((classOf_eq_iff _ _).mp h)).map f

end GeometricTrack
open GeometricTrack
variable (K : KanComplex)

theorem KanComplex.realized_pinched_transport {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) :
    classOf (K.realizedTriangleHomotopy η.toTriangle) =
      classOf (rightUnitAt (K.realizedEdge p) (K.realizedEdge (K.reflPath b))
          (K.realizedRefl b)) ≫ classOf (K.realizedPath2 η) := by
  let R := rightUnitAt (K.realizedEdge p) (K.realizedEdge (K.reflPath b)) (K.realizedRefl b)
  have he : (R.symm.trans (K.realizedTriangleHomotopy η.toTriangle)) =
      (Path.Homotopy.transRefl (K.realizedEdge p)).symm.trans (K.normalizedTriangleTrack η) := by
    ext z
    simp only [Path.Homotopy.trans_apply]
    split_ifs <;> rfl
  have hok := (classOf_eq_iff (K.realizedPath2 η)
    (R.symm.trans (K.realizedTriangleHomotopy η.toTriangle))).mpr
      (he ▸ K.pinched_triangular_compatibility η)
  rw [classOf_trans,classOf_symm] at hok
  rw [hok,← Category.assoc,Groupoid.comp_inv,Category.id_comp]

/-- Actual selected comparison filler transports to the difference of
the two original characteristic triangle classes. -/
theorem KanComplex.realized_triangle_transport_of_tetrahedron
    {a b c : K.Obj} {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (T : K.Triangle p m q) (U : K.Triangle p n q) (η : K.Path2 m n)
    (W : K.Tetrahedron (K.reflPath2 q).toTriangle η.toTriangle U T) :
    classOf (K.realizedPath2 η) =
      Groupoid.inv (classOf (K.realizedTriangleHomotopy T)) ≫
        classOf (K.realizedTriangleHomotopy U) := by
  let P := K.realizedEdge p
  let Q := K.realizedEdge q
  let M := K.realizedEdge m
  let E := K.realizedEdge (K.reflPath c)
  let H := K.realizedTriangleHomotopy T
  let J := K.realizedTriangleHomotopy U
  let C := K.realizedPath2 η
  let hE : E=Path.refl _ := K.realizedRefl c
  have h := (classOf_eq_iff _ _).mpr
    (K.geometric_tetrahedron_equation W)
  simp only [classOf_trans] at h
  have rid := K.realized_pinched_transport (K.reflPath2 q)
  rw [K.realized_identity_transport,classOf_refl,Category.comp_id] at rid
  rw [K.realized_pinched_transport η,classOf_hcomp_left P rid,
    rightUnitAt_assoc P Q E hE] at h
  rw [← Category.assoc,rightUnitAt_natural H E hE] at h
  have eq : classOf H ≫ classOf C = classOf J := by
    apply (cancel_epi (classOf (rightUnitAt (P.trans Q) E hE))).mp
    simpa only [Category.assoc] using h
  change classOf C = Groupoid.inv (classOf H) ≫ classOf J
  rw [←eq,←Category.assoc,Groupoid.inv_comp,Category.id_comp]


theorem KanComplex.realized_triangle_comparison_transport
    {a b c : K.Obj} {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (T : K.Triangle p m q) (U : K.Triangle p n q) :
    classOf (K.realizedPath2 (K.trianglePath2 T U)) =
      Groupoid.inv (classOf (K.realizedTriangleHomotopy T)) ≫
        classOf (K.realizedTriangleHomotopy U) :=
  K.realized_triangle_transport_of_tetrahedron T U _ (K.triangleComparisonTetrahedron T U)

/-- The actual selected structural right unitor, compared against the
chosen compositor and the literal target right unitor. -/
theorem KanComplex.realized_right_unitor_transport {a b : K.Obj} (p : K.PathSpace a b) :
    classOf (K.realizedTriangleHomotopy (K.compTriangle p (K.reflPath b))) ≫
      classOf (K.realizedPath2 (K.rightUnitorPath2 p)) =
    classOf (rightUnitAt (K.realizedEdge p) (K.realizedEdge (K.reflPath b)) (K.realizedRefl b)) := by
  rw [K.realized_triangle_transport_of_tetrahedron _ _ _ (K.rightUnitorTetrahedron p),
    ←Category.assoc,Groupoid.comp_inv,Category.id_comp,
    K.realized_pinched_transport (K.reflPath2 p),K.realized_identity_transport,classOf_refl,Category.comp_id]

/-- The two actual chosen compositors on each side and the selected
native associator satisfy the geometric pseudofunctor square. -/
theorem KanComplex.realized_associator_transport {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    let P := K.realizedEdge p
    let Q := K.realizedEdge q
    let R := K.realizedEdge r
    let F := fun {x y z : K.Obj} (u : K.PathSpace x y) (v : K.PathSpace y z) =>
      K.realizedTriangleHomotopy (K.compTriangle u v)
    (classOf ((F p q).hcomp (Path.Homotopy.refl R)) ≫ classOf (F (K.compPath p q) r)) ≫
      classOf (K.realizedPath2 (K.associatorPath2 p q r)) =
    (classOf (Path.Homotopy.transAssoc P Q R) ≫ classOf ((Path.Homotopy.refl P).hcomp (F q r))) ≫
      classOf (F p (K.compPath q r)) := by
  intro P Q R F
  have h := (classOf_eq_iff _ _).mpr
    (K.geometric_tetrahedron_equation (K.assocTriangleFillerTetrahedron p q r))
  simp only [classOf_trans] at h
  change _ ≫ classOf (K.realizedPath2 (K.trianglePath2 (K.assocTriangle p q r)
      (K.compTriangle p (K.compPath q r)))) = _
  rw [K.realized_triangle_comparison_transport,h,Category.assoc,←Category.assoc
      (classOf (K.realizedTriangleHomotopy (K.assocTriangle p q r))),
    Groupoid.comp_inv,Category.id_comp]

end HigherLambdaModel.Lambda.ExtensionalKan
