module

public import Mathlib
public import AutomaticCoherence.BoundedNativeSubdivisionMarkedCylinderMap

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.BoundedSourcePair
universe u
variable {P : Type} [LinearOrder P] (C : BoundedSourcePair P)

def cancellationMarked : (orderedNerve.{u} (C.BottomVertex×Fin 2)).Subcomplex where
  obj a := {p | C.marked (p.down (Fin.last a.unop.len)).1.val.val}
  map e p hp := C.marked_down hp ((p.down.monotone (Fin.le_last (e.unop.toOrderHom _))).1)

def markedPrismProjection : C.cancellationMarked.toSSet ⟶ C.BottomMarked.toSSet where
  app a := ↾fun p => ⟨C.bottomProjection.app a p.val,p.property⟩
  naturality _ _ _ := rfl

theorem markedPrism_retract {a : SimplexCategoryᵒᵖ} (p : C.cancellationMarked.toSSet.obj a) :
    C.marked (support (C.cancellationPrism.app a p.val).val) :=
  C.marked_down p.property (C.prism_footprint p.val)

theorem markedPrism_retract_identification {a : SimplexCategoryᵒᵖ}
    (p : C.cancellationMarked.toSSet.obj a) :
    C.projectedMarkedTop (C.cancellationPrism.app a p.val) (C.markedPrism_retract p) =
      (C.markedPrismProjection ≫ C.markedLast).app a p := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app C.cancellationPrism_constant_projection a) p.val

/-- Class tracking across a full cancellation: one genuine native
product prism from the supplied subdivided map to the pullback of the
new unrefined map, pointwise independent of time on the entire
prescribed marked boundary. This is a simplicial, not yet topological,
relative homotopy. -/
theorem eraseMarkedSubdivision_with_prism {K : SSet.{u}} [SSet.KanComplex K]
    (g : orderedNerve.{u} C.BottomVertex ⟶ K) (f : C.topMarked.toSSet ⟶ K)
    (agree : C.BottomMarked.ι ≫ g = C.markedLast ≫ f) :
    ∃ out : C.topComplex.toSSet ⟶ K,
    ∃ H : orderedNerve.{u} (C.BottomVertex×Fin 2) ⟶ K,
      C.topMarked.ι ≫ out=f ∧
      OrdinalCarrierData.endpoint 0 ≫ H=g ∧
      OrdinalCarrierData.endpoint 1 ≫ H=C.bottomLast ≫ out ∧
      C.cancellationMarked.ι ≫ H=(C.markedPrismProjection ≫ C.markedLast) ≫ f := by
  obtain ⟨old,hbottom,hmarked⟩ := C.oldFromCanonical_on_all_marked g f agree
  obtain ⟨whole,hw⟩ := C.extendGlobalCylinder old
  have markedAt {a : SimplexCategoryᵒᵖ} (p : C.cylinder.toSSet.obj a)
      (m : C.marked (support p.val)) :
      whole.app a p=f.app a (C.projectedMarkedTop p m) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hw a) ⟨p,Or.inr m⟩
    exact h.trans (hmarked a p m)
  refine ⟨C.topToCylinder ≫ whole,C.cancellationPrism ≫ whole,?_,?_,?_,?_⟩
  · apply NatTrans.ext
    funext a
    ext p
    let q := C.topToCylinder.app a p.val
    have qm : C.marked (support q.val) := by
      change C.marked (support ((orderedNerveMap topEmbedding).app a p.val.val))
      rw [top_support]
      exact p.property
    exact (markedAt q qm).trans (congrArg (f.app a) (C.projectedMarkedTop_top p qm))
  · rw [←Category.assoc,C.cancellationPrism_start]
    have e : C.bottomToCylinder=C.bottomIntoOld ≫ C.old.ι := rfl
    rw [e,Category.assoc,hw,hbottom]
  · rw [←Category.assoc,C.cancellationPrism_end,Category.assoc]
  · apply NatTrans.ext
    funext a
    ext p
    exact (markedAt (C.cancellationPrism.app a p.val) (C.markedPrism_retract p)).trans
      (congrArg (f.app a) (C.markedPrism_retract_identification p))

end SSet.NativeSubdivisionCylinder.BoundedSourcePair
