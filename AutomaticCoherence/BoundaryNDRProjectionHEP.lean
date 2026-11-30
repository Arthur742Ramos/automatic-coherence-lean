module

public import Mathlib
public import AutomaticCoherence.FatCompatibleNDRPairs

@[expose] public section

open scoped unitInterval
namespace SSet.BoundaryNDR
open private cylinderNewTime cylinderMoveTime bottomOrSideValue from BoundaryNDRCylinderRetract
open private sideBottomMap sideBottomMap_bottom sideBottomMap_side from BoundaryNDRHomotopyExtension

variable {U V W Z : Type*} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace W] [TopologicalSpace Z]
  {A : Set U} {B : Set V} (L : BoundaryNDR U A) (R : BoundaryNDR V B) (p : C(U,V))

/-- Compatibility is on actual height and every time of actual motion,
not just the two endpoints of a homotopy. -/
structure Over where
  height : ∀ x, L.height x=R.height (p x)
  move : ∀ t x, p (L.move (t,x))=R.move (t,p x)

namespace Over
variable {L R p} (D : Over L R p)

include D in
theorem onBoundary (x : U) : x∈A ↔ p x∈B := by
  rw [←L.zero_iff,←R.zero_iff,D.height]

def mapBoundary (x : A) : B := ⟨p x.val,(D.onBoundary x.val).mp x.property⟩

include D in
theorem cylinderRetract_eq (t : unitInterval) (x : U) :
    (R.cylinderRetract (t,p x)).val =
      ((L.cylinderRetract (t,x)).val.1,p (L.cylinderRetract (t,x)).val.2) := by
  change (cylinderNewTime t (R.height (p x)),bottomOrSideValue R (t,p x)) =
    (cylinderNewTime t (L.height x),p (bottomOrSideValue L (t,x)))
  unfold bottomOrSideValue
  rw [D.height x,D.move]

/-- The explicit NDR extension commutes with any projection-compatible
source deformation and commuting target maps, also on mixed corner charts. -/
theorem extendHomotopy_natural (q : C(W,Z)) (f : C(U,W)) (g : C(V,Z))
    (a : C(unitInterval×A,W)) (b : C(unitInterval×B,Z))
    (a0 : ∀ x : A, a (0,x)=f x.val) (b0 : ∀ x : B, b (0,x)=g x.val)
    (bottom : ∀ x, q (f x)=g (p x))
    (side : ∀ t x, q (a (t,x))=b (t,D.mapBoundary x))
    (t : unitInterval) (x : U) :
    q (L.extendHomotopy f a a0 (t,x))=R.extendHomotopy g b b0 (t,p x) := by
  let r := L.cylinderRetract (t,x)
  let s := R.cylinderRetract (t,p x)
  have rel : s.val=(r.val.1,p r.val.2) := D.cylinderRetract_eq t x
  change q (sideBottomMap L f a a0 r)=sideBottomMap R g b b0 s
  rcases r.property with initial | marked
  · have hR : s.val.1=0 := (congrArg Prod.fst rel).trans initial
    have rr : r=⟨(0,r.val.2),Or.inl rfl⟩ := Subtype.ext (Prod.ext initial rfl)
    have both : s.val.2=p r.val.2 := congrArg Prod.snd rel
    have ss : s=⟨(0,p r.val.2),Or.inl rfl⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · exact hR
      · exact both
    rw [rr,ss,sideBottomMap_bottom,sideBottomMap_bottom]
    exact bottom r.val.2
  · let y : A := ⟨r.val.2,marked⟩
    have rr : r=⟨(r.val.1,y.val),Or.inr y.property⟩ := rfl
    have ss : s=⟨(r.val.1,(D.mapBoundary y).val),Or.inr (D.mapBoundary y).property⟩ :=
      Subtype.ext rel
    rw [rr,ss,sideBottomMap_side,sideBottomMap_side]
    exact side r.val.1 y

end Over
end SSet.BoundaryNDR
