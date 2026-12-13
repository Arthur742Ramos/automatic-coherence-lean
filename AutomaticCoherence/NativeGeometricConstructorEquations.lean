module

public import Mathlib
public import AutomaticCoherence.NativeGeometricWhiskering
public import AutomaticCoherence.NativeRealizedTrackReflection

@[expose] public section

/-!
# Exact cancellation and orientation equations for the fixed constructors

For every one of the repository's fixed native 2-cell constructors on a Kan complex `K`
(identity, vertical composition, inverse, triangle comparison, left and right whiskering,
associator, left and right unitor), the geometric track class of its realization is given
by an explicit formula: the class of the geometric operation, conjugated by the realized
*chosen* composition tracks of the source and target. Each formula is solved for the
realized class and oriented as "inverse of the source comparison, then the geometric
operation, then the target comparison".

The existing transport theorems (`KanComplex.realized_*_transport`) state these as
commuting squares. Here they are solved, and the orientation conventions are checked
directly: the comparison of a triangle with itself is the identity, comparisons compose,
and reversing a comparison inverts it.

`path3_iff_class` turns each formula into a statement about native `Path3`s.
-/

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrack GeometricTrackClasses

namespace ConstructorEquations
variable (K : KanComplex)

/-- Native `Path3` existence between two fixed-boundary 2-cells is exactly equality of the
geometric track classes of their realizations. -/
theorem path3_iff_class {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q) :
    Nonempty (K.Path3 η θ) ↔ classOf (K.realizedPath2 η) = classOf (K.realizedPath2 θ) := by
  rw [K.path3_iff_relative_realized_tracks, classOf_eq_iff]
  rfl

/-- Identity: the selected degenerate 2-cell realizes to the identity class. -/
theorem identity {a b : K.Obj} (p : K.PathSpace a b) :
    classOf (K.realizedPath2 (K.reflPath2 p)) = 𝟙 (PObj (K.realizedEdge p)) := by
  rw [K.realized_identity_transport, classOf_refl]

/-- Vertical composition: the selected vertical filler realizes to the composite class. -/
theorem vertical {a b : K.Obj} {p q r : K.PathSpace a b} (η : K.Path2 p q) (θ : K.Path2 q r) :
    classOf (K.realizedPath2 (K.transPath2 η θ)) =
      classOf (K.realizedPath2 η) ≫ classOf (K.realizedPath2 θ) := by
  rw [← (classOf_eq_iff _ _).mpr (K.realized_vertical_transport η θ), classOf_trans]

/-- Inverse: the selected inverse 2-cell realizes to the groupoid inverse class. -/
theorem inverse {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    classOf (K.realizedPath2 (K.symmPath2 η)) = Groupoid.inv (classOf (K.realizedPath2 η)) :=
  K.realized_symm_transport η

theorem inverse_cancel_left {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    classOf (K.realizedPath2 (K.transPath2 η (K.symmPath2 η))) = 𝟙 _ := by
  rw [vertical, inverse, Groupoid.comp_inv]

theorem inverse_cancel_right {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    classOf (K.realizedPath2 (K.transPath2 (K.symmPath2 η) η)) = 𝟙 _ := by
  rw [vertical, inverse, Groupoid.inv_comp]

/-- Cancellation as native 3-cells: `η · η⁻¹` and `η⁻¹ · η` are each joined to the
selected identity 2-cell by a single original `Path3`. -/
theorem inverse_cancel_left_path3 {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    Nonempty (K.Path3 (K.transPath2 η (K.symmPath2 η)) (K.reflPath2 p)) := by
  rw [path3_iff_class, inverse_cancel_left, identity]

theorem inverse_cancel_right_path3 {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    Nonempty (K.Path3 (K.transPath2 (K.symmPath2 η) η) (K.reflPath2 q)) := by
  rw [path3_iff_class, inverse_cancel_right, identity]

/-- Comparison: the selected comparison of two triangles with common outer edges is the
inverse of the first triangle's track followed by the second's. -/
theorem comparison {a b c : K.Obj} {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (T : K.Triangle p m q) (U : K.Triangle p n q) :
    classOf (K.realizedPath2 (K.trianglePath2 T U)) =
      Groupoid.inv (classOf (K.realizedTriangleHomotopy T)) ≫
        classOf (K.realizedTriangleHomotopy U) :=
  K.realized_triangle_comparison_transport T U

/-- Orientation check: comparing a triangle with itself gives the identity class. -/
theorem comparison_self {a b c : K.Obj} {p : K.PathSpace a b} {m : K.PathSpace a c}
    {q : K.PathSpace b c} (T : K.Triangle p m q) :
    classOf (K.realizedPath2 (K.trianglePath2 T T)) = 𝟙 _ := by
  rw [comparison, Groupoid.inv_comp]

/-- Orientation check: comparisons compose head to tail. -/
theorem comparison_trans {a b c : K.Obj} {p : K.PathSpace a b} {m n o : K.PathSpace a c}
    {q : K.PathSpace b c} (T : K.Triangle p m q) (U : K.Triangle p n q) (V : K.Triangle p o q) :
    classOf (K.realizedPath2 (K.trianglePath2 T U)) ≫
        classOf (K.realizedPath2 (K.trianglePath2 U V)) =
      classOf (K.realizedPath2 (K.trianglePath2 T V)) := by
  rw [comparison, comparison, comparison, Category.assoc, ← Category.assoc
    (classOf (K.realizedTriangleHomotopy U)), Groupoid.comp_inv, Category.id_comp]

/-- Orientation check: swapping the two triangles inverts the comparison. -/
theorem comparison_swap {a b c : K.Obj} {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (T : K.Triangle p m q) (U : K.Triangle p n q) :
    classOf (K.realizedPath2 (K.trianglePath2 U T)) =
      Groupoid.inv (classOf (K.realizedPath2 (K.trianglePath2 T U))) := by
  rw [comparison, comparison]
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv]

theorem comparison_trans_path3 {a b c : K.Obj} {p : K.PathSpace a b} {m n o : K.PathSpace a c}
    {q : K.PathSpace b c} (T : K.Triangle p m q) (U : K.Triangle p n q) (V : K.Triangle p o q) :
    Nonempty (K.Path3 (K.transPath2 (K.trianglePath2 T U) (K.trianglePath2 U V))
      (K.trianglePath2 T V)) := by
  rw [path3_iff_class, vertical, comparison_trans]

/-- Left whiskering, solved: conjugate the geometric left whiskering by the chosen
composition tracks of the source `r ∘ p` and of the target `r ∘ q`. -/
theorem whiskerLeft {x a b : K.Obj} (r : K.PathSpace x a) {p q : K.PathSpace a b}
    (η : K.Path2 p q) :
    classOf (K.realizedPath2 (K.whiskerLeftPath2 r η)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy r p)) ≫
        horizontal (𝟙 (PObj (K.realizedEdge r))) (classOf (K.realizedPath2 η)) ≫
          classOf (K.realizedCompHomotopy r q) := by
  rw [← K.realized_left_whisker_transport, ← Category.assoc, Groupoid.inv_comp,
    Category.id_comp]

/-- Right whiskering, solved in the same orientation. -/
theorem whiskerRight {a b c : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q)
    (r : K.PathSpace b c) :
    classOf (K.realizedPath2 (K.whiskerRightPath2 η r)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy p r)) ≫
        horizontal (classOf (K.realizedPath2 η)) (𝟙 (PObj (K.realizedEdge r))) ≫
          classOf (K.realizedCompHomotopy q r) := by
  rw [← K.realized_right_whisker_transport, ← Category.assoc, Groupoid.inv_comp,
    Category.id_comp]

/-- The source comparison of the associator: from `(P·Q)·R` to the chosen `(pq)r`. -/
noncomputable def assocSource {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    PObj (((K.realizedEdge p).trans (K.realizedEdge q)).trans (K.realizedEdge r)) ⟶
      PObj (K.realizedEdge (K.compPath (K.compPath p q) r)) :=
  horizontal (classOf (K.realizedCompHomotopy p q)) (𝟙 (PObj (K.realizedEdge r))) ≫
    classOf (K.realizedCompHomotopy (K.compPath p q) r)

/-- The target comparison of the associator: from `P·(Q·R)` to the chosen `p(qr)`. -/
noncomputable def assocTarget {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    PObj ((K.realizedEdge p).trans ((K.realizedEdge q).trans (K.realizedEdge r))) ⟶
      PObj (K.realizedEdge (K.compPath p (K.compPath q r))) :=
  horizontal (𝟙 (PObj (K.realizedEdge p))) (classOf (K.realizedCompHomotopy q r)) ≫
    classOf (K.realizedCompHomotopy p (K.compPath q r))

/-- Associator, solved: inverse source comparison, then the geometric associator, then
the target comparison. -/
theorem associator {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    classOf (K.realizedPath2 (K.associatorPath2 p q r)) =
      Groupoid.inv (assocSource K p q r) ≫
        classOf (Path.Homotopy.transAssoc (K.realizedEdge p) (K.realizedEdge q)
          (K.realizedEdge r)) ≫ assocTarget K p q r := by
  have h := K.realized_associator_transport p q r
  dsimp only at h
  simp only [classOf_hcomp, classOf_refl] at h
  apply (cancel_epi (assocSource K p q r)).mp
  rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  unfold assocSource assocTarget
  simp only [Category.assoc] at h ⊢
  exact h

/-- Left unitor, solved: inverse chosen composition track of `1_a ∘ p`, then the
geometric left unit law at the realized degenerate edge. -/
theorem leftUnitor {a b : K.Obj} (p : K.PathSpace a b) :
    classOf (K.realizedPath2 (K.leftUnitorPath2 p)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy (K.reflPath a) p)) ≫
        classOf (leftUnitAt (K.realizedEdge (K.reflPath a)) (K.realizedEdge p) (K.realizedRefl a)) := by
  rw [← K.realized_left_unitor_transport, ← Category.assoc]
  change _ = (Groupoid.inv (classOf (K.realizedCompHomotopy (K.reflPath a) p)) ≫
    classOf (K.realizedCompHomotopy (K.reflPath a) p)) ≫ _
  rw [Groupoid.inv_comp, Category.id_comp]

/-- Right unitor, solved in the same orientation. -/
theorem rightUnitor {a b : K.Obj} (p : K.PathSpace a b) :
    classOf (K.realizedPath2 (K.rightUnitorPath2 p)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy p (K.reflPath b))) ≫
        classOf (rightUnitAt (K.realizedEdge p) (K.realizedEdge (K.reflPath b)) (K.realizedRefl b)) := by
  rw [← K.realized_right_unitor_transport, ← Category.assoc]
  change _ = (Groupoid.inv (classOf (K.realizedCompHomotopy p (K.reflPath b))) ≫
    classOf (K.realizedCompHomotopy p (K.reflPath b))) ≫ _
  rw [Groupoid.inv_comp, Category.id_comp]

/-- Whiskering by the selected identity 2-cell is cancelled exactly: both whiskerings of
`reflPath2` realize to the identity class. -/
theorem whiskerLeft_identity {x a b : K.Obj} (r : K.PathSpace x a) (p : K.PathSpace a b) :
    classOf (K.realizedPath2 (K.whiskerLeftPath2 r (K.reflPath2 p))) = 𝟙 _ := by
  rw [whiskerLeft, identity, horizontal_id, Category.id_comp, Groupoid.inv_comp]

theorem whiskerRight_identity {a b c : K.Obj} (p : K.PathSpace a b) (r : K.PathSpace b c) :
    classOf (K.realizedPath2 (K.whiskerRightPath2 (K.reflPath2 p) r)) = 𝟙 _ := by
  rw [whiskerRight, identity, horizontal_id, Category.id_comp, Groupoid.inv_comp]

/-- Whiskering is functorial on track classes, with the conjugating compositors cancelling
in the middle. -/
theorem whiskerLeft_vertical {x a b : K.Obj} (r : K.PathSpace x a) {p q s : K.PathSpace a b}
    (η : K.Path2 p q) (θ : K.Path2 q s) :
    classOf (K.realizedPath2 (K.whiskerLeftPath2 r (K.transPath2 η θ))) =
      classOf (K.realizedPath2 (K.whiskerLeftPath2 r η)) ≫
        classOf (K.realizedPath2 (K.whiskerLeftPath2 r θ)) := by
  rw [whiskerLeft, whiskerLeft, whiskerLeft, vertical]
  simp only [Category.assoc]
  rw [← Category.assoc (classOf (K.realizedCompHomotopy r q)), Groupoid.comp_inv,
    Category.id_comp, ← Category.assoc (horizontal _ _), ← horizontal_comp, Category.comp_id]

theorem whiskerRight_vertical {a b c : K.Obj} {p q s : K.PathSpace a b}
    (η : K.Path2 p q) (θ : K.Path2 q s) (r : K.PathSpace b c) :
    classOf (K.realizedPath2 (K.whiskerRightPath2 (K.transPath2 η θ) r)) =
      classOf (K.realizedPath2 (K.whiskerRightPath2 η r)) ≫
        classOf (K.realizedPath2 (K.whiskerRightPath2 θ r)) := by
  rw [whiskerRight, whiskerRight, whiskerRight, vertical]
  simp only [Category.assoc]
  rw [← Category.assoc (classOf (K.realizedCompHomotopy q r)), Groupoid.comp_inv,
    Category.id_comp, ← Category.assoc (horizontal _ _), ← horizontal_comp, Category.comp_id]

/-- Native interchange: the two orders of whiskering two 2-cells side by side are joined
by a single original `Path3`. -/
theorem interchange_path3 {a b c : K.Obj} {p p' : K.PathSpace a b} {q q' : K.PathSpace b c}
    (η : K.Path2 p p') (θ : K.Path2 q q') :
    Nonempty (K.Path3
      (K.transPath2 (K.whiskerRightPath2 η q) (K.whiskerLeftPath2 p' θ))
      (K.transPath2 (K.whiskerLeftPath2 p θ) (K.whiskerRightPath2 η q'))) := by
  rw [path3_iff_class, vertical, vertical, whiskerRight, whiskerRight, whiskerLeft, whiskerLeft]
  simp only [Category.assoc]
  rw [← Category.assoc (classOf (K.realizedCompHomotopy p' q)), Groupoid.comp_inv,
    Category.id_comp, ← Category.assoc (classOf (K.realizedCompHomotopy p q')), Groupoid.comp_inv,
    Category.id_comp, ← Category.assoc (horizontal _ _), ← horizontal_comp,
    ← Category.assoc (horizontal _ _) (horizontal _ _), ← horizontal_comp,
    Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

end ConstructorEquations
end HigherLambdaModel.Lambda.ExtensionalKan
