module

public import Mathlib
public import AutomaticCoherence.BoundedNativeSubdivisionRelativeErasure

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.BoundedSourcePair
universe u
variable {P : Type} [LinearOrder P] (C : BoundedSourcePair P)

noncomputable def physicalMax (F : C.BottomVertex) : P :=
  F.val.val.max' F.val.property

theorem physicalMax_mem (F : C.BottomVertex) : C.physicalMax F∈F.val.val :=
  Finset.max'_mem _ _

theorem physicalMax_mono : Monotone C.physicalMax := by
  intro F G h
  exact Finset.le_max' _ _ (h (C.physicalMax_mem F))

noncomputable def prismVertex (Ft : C.BottomVertex×Fin 2) : Vertex P :=
  if Ft.2=0 then .bottom Ft.1.val else .top (C.physicalMax Ft.1)

theorem prismVertex_footprint (Ft : C.BottomVertex×Fin 2) :
    footprint (C.prismVertex Ft)⊆Ft.1.val.val := by
  unfold prismVertex
  split
  · exact Finset.Subset.rfl
  · exact Finset.singleton_subset_iff.mpr (C.physicalMax_mem Ft.1)

theorem prismVertex_max (Ft : C.BottomVertex×Fin 2) :
    lastVertex (C.prismVertex Ft)=C.physicalMax Ft.1 := by
  unfold prismVertex
  split
  · rfl
  · change ({C.physicalMax Ft.1} : Finset P).max' (Finset.singleton_nonempty _) = _
    exact Finset.max'_singleton _

theorem prismVertex_mono : Monotone C.prismVertex := by
  intro F G h
  unfold prismVertex
  by_cases f : F.2=0 <;> by_cases g : G.2=0
  · rw [if_pos f,if_pos g]
    exact h.1
  · rw [if_pos f,if_neg g]
    intro i hi
    exact Finset.le_max' _ _ (h.1 hi)
  · exact False.elim (f (le_antisymm (g ▸ h.2) (Fin.zero_le _)))
  · rw [if_neg f,if_neg g]
    exact C.physicalMax_mono h.1

noncomputable def prismCoord : C.BottomVertex×Fin 2 →o Vertex P :=
  ⟨C.prismVertex,C.prismVertex_mono⟩

theorem prism_footprint {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (C.BottomVertex×Fin 2)).obj a) :
    support ((orderedNerveMap C.prismCoord).app a p)⊆(p.down (Fin.last a.unop.len)).1.val.val := by
  intro x hx
  obtain ⟨i,hi⟩ := (mem_support _ x).mp hx
  have q : x∈footprint (C.prismVertex (p.down i)) := hi
  exact (p.down.monotone (Fin.le_last i)).1 (C.prismVertex_footprint _ q)

/-- Literal Kan cancellation cylinder contains the product prism on its
subdivided bottom; its time-one top vertex is exactly max of the same
physical original face. -/
noncomputable def cancellationPrism : orderedNerve.{u} (C.BottomVertex×Fin 2) ⟶ C.cylinder.toSSet where
  app a := ↾fun p => ⟨(orderedNerveMap C.prismCoord).app a p,
    C.allowed_down ((p.down (Fin.last a.unop.len)).1.property) (C.prism_footprint p)⟩
  naturality _ _ _ := rfl

def bottomProjection : orderedNerve.{u} (C.BottomVertex×Fin 2) ⟶ orderedNerve.{u} C.BottomVertex :=
  orderedNerveMap ⟨Prod.fst,fun _ _ h => h.1⟩

noncomputable def bottomLast : orderedNerve.{u} C.BottomVertex ⟶ C.topComplex.toSSet :=
  C.bottomToCylinder ≫ C.retractTop

theorem cancellationPrism_start :
    OrdinalCarrierData.endpoint 0 ≫ C.cancellationPrism = C.bottomToCylinder := rfl

theorem cancellationPrism_end :
    OrdinalCarrierData.endpoint 1 ≫ C.cancellationPrism=C.bottomLast ≫ C.topToCylinder := by
  apply NatTrans.ext
  funext a
  ext p
  apply Subtype.ext
  apply ULift.ext
  apply OrderHom.ext
  funext i
  change C.prismVertex (p.down i,1)=.top (C.physicalMax (p.down i))
  simp [prismVertex]

/-- Retraction to the original grid is independent of prism time on
all simplicial degrees, including all degeneracies. -/
theorem cancellationPrism_constant_projection :
    C.cancellationPrism ≫ C.retractTop=C.bottomProjection ≫ C.bottomLast := by
  apply NatTrans.ext
  funext a
  ext p
  apply Subtype.ext
  apply ULift.ext
  apply OrderHom.ext
  funext i
  exact C.prismVertex_max (p.down i)

end SSet.NativeSubdivisionCylinder.BoundedSourcePair
