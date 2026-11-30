module

public import Mathlib
public import AutomaticCoherence.BoundedNativeSubdivisionRelativeBottom

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.BoundedSourcePair
universe u
variable {P : Type} [LinearOrder P] (C : BoundedSourcePair P)
variable {K : SSet.{u}}
variable (g : orderedNerve.{u} C.BottomVertex ⟶ K) (f : C.topMarked.toSSet ⟶ K)

private theorem mustMarked {a : SimplexCategoryᵒᵖ} (p : C.old.toSSet.obj a)
    (notBottom : ¬∀ i, IsBottom (p.val.val.down i)) :
    C.marked (support p.val.val) :=
  p.property.resolve_left notBottom

private noncomputable def oldValue (a : SimplexCategoryᵒᵖ) (p : C.old.toSSet.obj a) : K.obj a := by
  classical
  exact if bottom : ∀ i, IsBottom (p.val.val.down i)
    then g.app a (C.bottomCoords p.val bottom)
    else f.app a (C.projectedMarkedTop p.val (C.mustMarked p bottom))

theorem oldFromCanonical
    (agree : C.BottomMarked.ι ≫ g = C.markedLast ≫ f) :
    ∃ h : C.old.toSSet ⟶ K, C.bottomIntoOld ≫ h=g ∧ C.markedTopIntoOld ≫ h=f := by
  classical
  have overlap {a : SimplexCategoryᵒᵖ} (p : C.cylinder.toSSet.obj a)
      (b : ∀ i, IsBottom (p.val.down i)) (m : C.marked (support p.val)) :
      g.app a (C.bottomCoords p b)=f.app a (C.projectedMarkedTop p m) := by
    let s : C.BottomMarked.toSSet.obj a := ⟨C.bottomCoords p b,bottomCoords_marked.{u,u} C p b m⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app agree a) s
    have all : C.markedLast.app a s = C.projectedMarkedTop p m := by
      apply Subtype.ext
      exact congrArg (C.retractTop.app a) (C.bottomCoords_back p b)
    exact e.trans (congrArg (f.app a) all)
  let h : C.old.toSSet ⟶ K :=
    { app := C.oldValue g f
      naturality := by
        intro a b e
        funext p
        let q := C.old.toSSet.map e p
        change C.oldValue g f b q=K.map e (C.oldValue g f a p)
        by_cases pb : ∀ i, IsBottom (p.val.val.down i)
        · have qb : ∀ i, IsBottom (q.val.val.down i) := fun i => pb (e.unop.toOrderHom i)
          simp only [oldValue,dif_pos qb,dif_pos pb]
          exact ConcreteCategory.congr_hom (g.naturality e) (C.bottomCoords p.val pb)
        · have pm := C.mustMarked p pb
          have qm : C.marked (support q.val.val) :=
            C.marked_down pm (support_precompose e p.val.val)
          have nat := ConcreteCategory.congr_hom (f.naturality e) (C.projectedMarkedTop p.val pm)
          change f.app b (C.projectedMarkedTop q.val qm)=K.map e (f.app a (C.projectedMarkedTop p.val pm)) at nat
          simp only [oldValue,dif_neg pb]
          rw [←nat]
          by_cases qb : ∀ i, IsBottom (q.val.val.down i)
          · rw [dif_pos qb]
            exact overlap q.val qb qm
          · rw [dif_neg qb] }
  refine ⟨h,?_,?_⟩
  · apply NatTrans.ext
    funext a
    ext p
    let q := C.bottomIntoOld.app a p
    change C.oldValue g f a q = g.app a p
    have e : ∀ i, IsBottom (q.val.val.down i) := fun _ => trivial
    unfold oldValue
    rw [dif_pos e]
    rfl
  · apply NatTrans.ext
    funext a
    ext p
    let q := C.markedTopIntoOld.app a p
    change C.oldValue g f a q = f.app a p
    have e : ¬∀ i, IsBottom (q.val.val.down i) := fun h => h 0
    unfold oldValue
    rw [dif_neg e]
    exact congrArg (f.app a) (C.projectedMarkedTop_top p _)

/-- Exact one-stage native desubdivision of an oriented simplicial pair
at the supplied finite support bound. The marked top receives the original map
without subdivision; agreement initially uses only actual last vertex. -/
theorem eraseMarkedSubdivision [SSet.KanComplex K]
    (agree : C.BottomMarked.ι ≫ g = C.markedLast ≫ f) :
    ∃ H : C.topComplex.toSSet ⟶ K, C.topMarked.ι ≫ H=f := by
  obtain ⟨old,_,marked⟩ := C.oldFromCanonical g f agree
  obtain ⟨whole,extend⟩ := C.extendGlobalCylinder old
  refine ⟨C.topToCylinder ≫ whole,?_⟩
  have eq : C.topMarked.ι ≫ C.topToCylinder=C.markedTopIntoOld ≫ C.old.ι := rfl
  rw [←Category.assoc,eq,Category.assoc,extend,marked]

end SSet.NativeSubdivisionCylinder.BoundedSourcePair
