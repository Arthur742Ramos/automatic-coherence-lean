module

public import Mathlib
public import AutomaticCoherence.RegularFlagCompactStockBlend
public import AutomaticCoherence.GeometricLastVertexNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet.RegularFlagCommonCarrier
open SimplexCategory unitInterval
universe u v
variable {X Y : SSet.{u}}

/-- The affine mass formula characterizes the blend even in charts
where some coordinates vanish or repeated images identify vertices. -/
theorem chart_evaluation {P : Type v} [TopologicalSpace P] {U V : C(P,Real Y)} {A : Set P}
    (H : U.HomotopyRel V A)
    (mass : ∀ t x v, Y.regularFlagMass v (H (t,x)) =
      toNNReal (symm t)*Y.regularFlagMass v (U x)+toNNReal t*Y.regularFlagMass v (V x))
    (x : P) (t : I) {n : Nat} (C : ComposableArrows (RegularFlagFace Y) n)
    (p q : (mk n).toTopObj)
    (hp : (RegularSecondFlagNerve Y).characteristicMapAt (mk n) C p=U x)
    (hq : (RegularSecondFlagNerve Y).characteristicMapAt (mk n) C q=V x) :
    H (t,x) = (RegularSecondFlagNerve Y).characteristicMapAt (mk n) C (mix (mk n) t p q) := by
  apply Y.regularFlagMass_injective
  funext v
  change Y.regularFlagMass v (H (t,x)) = Y.regularFlagMass v
    ((RegularSecondFlagNerve Y).characteristicMapAt (mk n) C (mix (mk n) t p q))
  erw [mass, Y.regularFlagMass_affine, hp, hq]

/-- Pointwise naturality of mass-specified interpolation, without
any injectivity hypothesis on a simplicial relabelling. -/
theorem blend_natural {P Q : Type v} [TopologicalSpace P] [TopologicalSpace Q]
    {U V : C(P,Real X)} {U' V' : C(Q,Real Y)} {A : Set P} {B : Set Q}
    (H : U.HomotopyRel V A) (K : U'.HomotopyRel V' B)
    (mh : ∀ t x v, X.regularFlagMass v (H (t,x)) =
      toNNReal (symm t)*X.regularFlagMass v (U x)+toNNReal t*X.regularFlagMass v (V x))
    (mk' : ∀ t x v, Y.regularFlagMass v (K (t,x)) =
      toNNReal (symm t)*Y.regularFlagMass v (U' x)+toNNReal t*Y.regularFlagMass v (V' x))
    (f : X ⟶ Y) (x : P) (y : Q)
    (hp : SSet.nnToTop.map (regularSecondNerveMap f) (U x)=U' y)
    (hq : SSet.nnToTop.map (regularSecondNerveMap f) (V x)=V' y)
    (w : Witness X (U x) (V x)) (t : I) :
    SSet.nnToTop.map (regularSecondNerveMap f) (H (t,x))=K (t,y) := by
  erw [chart_evaluation H mh x t w.carrier.2.val w.first w.second w.first_exact w.second_exact,
    characteristicMapAt_map]
  let C := (regularSecondNerveMap f).app (op (mk w.carrier.1)) w.carrier.2.val
  have E (z : (mk w.carrier.1).toTopObj) :
      (RegularSecondFlagNerve Y).characteristicMapAt (mk w.carrier.1) C z =
        SSet.nnToTop.map (regularSecondNerveMap f) (char w.carrier z) := by
    change _ = SSet.nnToTop.map (regularSecondNerveMap f)
      ((RegularSecondFlagNerve X).characteristicMapAt (mk w.carrier.1) w.carrier.2.val z)
    erw [characteristicMapAt_map]
  apply (chart_evaluation K mk' y t C w.first w.second ?_ ?_).symm
  · exact (E w.first).trans (by rw [w.first_exact,hp])
  · exact (E w.second).trans (by rw [w.second_exact,hq])

end SSet.RegularFlagCommonCarrier
