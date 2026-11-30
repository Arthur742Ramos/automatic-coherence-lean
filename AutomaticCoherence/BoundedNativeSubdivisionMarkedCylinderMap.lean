module

public import Mathlib
public import AutomaticCoherence.BoundedNativeSubdivisionCancellationPrism

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.BoundedSourcePair
universe u
variable {P : Type} [LinearOrder P] (C : BoundedSourcePair P)
variable {K : SSet.{u}}
variable (g : orderedNerve.{u} C.BottomVertex ⟶ K) (f : C.topMarked.toSSet ⟶ K)

private theorem bottomOfUnmarked {a : SimplexCategoryᵒᵖ} (p : C.old.toSSet.obj a)
    (notMarked : ¬C.marked (support p.val.val)) :
    ∀ i, IsBottom (p.val.val.down i) :=
  p.property.resolve_right notMarked

private noncomputable def prismOldValue (a : SimplexCategoryᵒᵖ) (p : C.old.toSSet.obj a) : K.obj a := by
  classical
  exact if m : C.marked (support p.val.val)
    then f.app a (C.projectedMarkedTop p.val m)
    else g.app a (C.bottomCoords p.val (C.bottomOfUnmarked p m))

theorem oldFromCanonical_on_all_marked
    (agree : C.BottomMarked.ι ≫ g = C.markedLast ≫ f) :
    ∃ h : C.old.toSSet ⟶ K, C.bottomIntoOld ≫ h=g ∧
      ∀ (a : SimplexCategoryᵒᵖ) (p : C.cylinder.toSSet.obj a)
        (m : C.marked (support p.val)), h.app a ⟨p,Or.inr m⟩ =
          f.app a (C.projectedMarkedTop p m) := by
  classical
  have overlap {a : SimplexCategoryᵒᵖ} (p : C.cylinder.toSSet.obj a)
      (b : ∀ i, IsBottom (p.val.down i)) (m : C.marked (support p.val)) :
      g.app a (C.bottomCoords p b)=f.app a (C.projectedMarkedTop p m) := by
    let s : C.BottomMarked.toSSet.obj a :=
      ⟨C.bottomCoords p b,bottomCoords_marked.{u,u} C p b m⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app agree a) s
    have all : C.markedLast.app a s = C.projectedMarkedTop p m := by
      apply Subtype.ext
      exact congrArg (C.retractTop.app a) (C.bottomCoords_back p b)
    exact e.trans (congrArg (f.app a) all)
  let h : C.old.toSSet ⟶ K :=
    { app := C.prismOldValue g f
      naturality := by
        intro a b e
        funext p
        let q := C.old.toSSet.map e p
        change C.prismOldValue g f b q=K.map e (C.prismOldValue g f a p)
        by_cases pm : C.marked (support p.val.val)
        · have qm : C.marked (support q.val.val) :=
            C.marked_down pm (support_precompose e p.val.val)
          simp only [prismOldValue,dif_pos pm,dif_pos qm]
          exact ConcreteCategory.congr_hom (f.naturality e) (C.projectedMarkedTop p.val pm)
        · have pb := C.bottomOfUnmarked p pm
          have qb : ∀ i, IsBottom (q.val.val.down i) := fun i => pb (e.unop.toOrderHom i)
          have nat := ConcreteCategory.congr_hom (g.naturality e) (C.bottomCoords p.val pb)
          change g.app b (C.bottomCoords q.val qb)=K.map e (g.app a (C.bottomCoords p.val pb)) at nat
          simp only [prismOldValue,dif_neg pm]
          rw [←nat]
          by_cases qm : C.marked (support q.val.val)
          · rw [dif_pos qm]
            exact (overlap q.val qb qm).symm
          · rw [dif_neg qm] }
  refine ⟨h,?_,?_⟩
  · apply NatTrans.ext
    funext a
    ext p
    let q := C.bottomIntoOld.app a p
    change C.prismOldValue g f a q = g.app a p
    have b : ∀ i, IsBottom (q.val.val.down i) := fun _ => trivial
    unfold prismOldValue
    by_cases m : C.marked (support q.val.val)
    · rw [dif_pos m]
      exact (overlap q.val b m).symm
    · rw [dif_neg m]
      rfl
  · intro a p m
    change C.prismOldValue g f a ⟨p,Or.inr m⟩=_
    unfold prismOldValue
    rw [dif_pos m]

end SSet.NativeSubdivisionCylinder.BoundedSourcePair
