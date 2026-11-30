module

public import Mathlib
public import AutomaticCoherence.NativeGeometricWhiskering

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrackClasses
variable (K : KanComplex)

theorem KanComplex.realized_horizontal_transport {a b c : K.Obj}
    {p p' : K.PathSpace a b} {q q' : K.PathSpace b c}
    (η : K.Path2 p p') (θ : K.Path2 q q') :
    classOf (K.realizedCompHomotopy p q) ≫
      classOf (K.realizedPath2 (K.transPath2 (K.whiskerRightPath2 η q) (K.whiskerLeftPath2 p' θ))) =
      horizontal (classOf (K.realizedPath2 η)) (classOf (K.realizedPath2 θ)) ≫
        classOf (K.realizedCompHomotopy p' q') := by
  rw [← (classOf_eq_iff _ _).mpr (K.realized_vertical_transport _ _),classOf_trans,←Category.assoc,
    K.realized_right_whisker_transport,Category.assoc,K.realized_left_whisker_transport,←Category.assoc,
    ←horizontal_comp,Category.comp_id,Category.id_comp]

theorem KanComplex.realized_horizontal_transport_other_order {a b c : K.Obj}
    {p p' : K.PathSpace a b} {q q' : K.PathSpace b c}
    (η : K.Path2 p p') (θ : K.Path2 q q') :
    classOf (K.realizedCompHomotopy p q) ≫
      classOf (K.realizedPath2 (K.transPath2 (K.whiskerLeftPath2 p θ) (K.whiskerRightPath2 η q'))) =
      horizontal (classOf (K.realizedPath2 η)) (classOf (K.realizedPath2 θ)) ≫
        classOf (K.realizedCompHomotopy p' q') := by
  rw [← (classOf_eq_iff _ _).mpr (K.realized_vertical_transport _ _),classOf_trans,←Category.assoc,
    K.realized_left_whisker_transport,Category.assoc,K.realized_right_whisker_transport,←Category.assoc,
    ←horizontal_comp,Category.comp_id,Category.id_comp]

/-- Geometric horizontal functoriality and actual reflection give a
native original Path3 between the two selected whiskering orders. -/
theorem KanComplex.native_interchange_from_geometric_transport {a b c : K.Obj}
    {p p' : K.PathSpace a b} {q q' : K.PathSpace b c}
    (η : K.Path2 p p') (θ : K.Path2 q q') :
    Nonempty (K.Path3
      (K.transPath2 (K.whiskerRightPath2 η q) (K.whiskerLeftPath2 p' θ))
      (K.transPath2 (K.whiskerLeftPath2 p θ) (K.whiskerRightPath2 η q'))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  apply (cancel_epi (classOf (K.realizedCompHomotopy p q))).mp
  rw [K.realized_horizontal_transport,K.realized_horizontal_transport_other_order]

end HigherLambdaModel.Lambda.ExtensionalKan
