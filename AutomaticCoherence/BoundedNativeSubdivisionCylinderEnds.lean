module

public import Mathlib
public import AutomaticCoherence.BoundedNativeSubdivisionGlobalCancellation

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.BoundedSourcePair
universe u
variable {P : Type} [LinearOrder P] (C : BoundedSourcePair P)

noncomputable def pointSupport {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} P).obj a) : Finset P := by
  classical
  exact Finset.univ.image p.down

theorem pointSupport_mem {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} P).obj a) (x : P) :
    x∈pointSupport p ↔ ∃ i, p.down i=x := by
  classical
  simp [pointSupport]

theorem pointSupport_comp {a b : SimplexCategoryᵒᵖ} (e : a⟶b)
    (p : (orderedNerve.{u} P).obj a) :
    pointSupport ((orderedNerve P).map e p)⊆pointSupport p := by
  intro x h
  obtain ⟨i,hi⟩ := (pointSupport_mem _ _).mp h
  exact (pointSupport_mem _ _).mpr ⟨e.unop.toOrderHom i,hi⟩

def topComplex : (orderedNerve.{u} P).Subcomplex where
  obj _ := {p | C.allowed (pointSupport p)}
  map e p h := C.allowed_down h (pointSupport_comp e p)

def topMarked : C.topComplex.toSSet.Subcomplex where
  obj _ := {p | C.marked (pointSupport p.val)}
  map e p h := C.marked_down h (pointSupport_comp e p.val)

theorem top_support {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} P).obj a) :
    support ((orderedNerveMap topEmbedding).app a p)=pointSupport p := by
  classical
  ext x
  rw [mem_support,pointSupport_mem]
  change (∃ i, x∈({p.down i} : Finset P)) ↔ _
  simp only [Finset.mem_singleton]
  exact ⟨fun ⟨i,h⟩ => ⟨i,h.symm⟩,fun ⟨i,h⟩ => ⟨i,h.symm⟩⟩

def topToCylinder : C.topComplex.toSSet ⟶ C.cylinder.toSSet where
  app a := ↾fun p => ⟨(orderedNerveMap topEmbedding).app a p.val,by
    change C.allowed (support ((orderedNerveMap topEmbedding).app a p.val))
    rw [top_support]
    exact p.property⟩
  naturality _ _ _ := rfl

theorem lastVertex_support {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex P)).obj a) :
    pointSupport ((orderedNerveMap lastVertex).app a p)⊆support p := by
  intro x h
  obtain ⟨i,hi⟩ := (pointSupport_mem _ _).mp h
  have e : (footprint (p.down i)).max' (footprint_nonempty (p.down i))=x := hi
  exact (mem_support p x).mpr ⟨i,e ▸ Finset.max'_mem _ (footprint_nonempty (p.down i))⟩

def retractTop : C.cylinder.toSSet ⟶ C.topComplex.toSSet where
  app a := ↾fun p => ⟨(orderedNerveMap lastVertex).app a p.val,
    C.allowed_down p.property (lastVertex_support p.val)⟩
  naturality _ _ _ := rfl

theorem topRetracts : C.topToCylinder ≫ C.retractTop=𝟙 _ := by
  apply NatTrans.ext
  funext a
  ext p
  apply Subtype.ext
  apply ULift.ext
  apply OrderHom.ext
  funext i
  change ({p.val.down i} : Finset P).max' (Finset.singleton_nonempty _)=p.val.down i
  exact Finset.max'_singleton _

abbrev BottomVertex := {T : FaceVertex P // C.allowed T.val}
def bottomVertex : C.BottomVertex →o Vertex P := ⟨fun F => .bottom F.val,fun _ _ h => h⟩

theorem bottom_support {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} C.BottomVertex).obj a) :
    support ((orderedNerveMap C.bottomVertex).app a p)=(p.down (Fin.last a.unop.len)).val.val := by
  ext v
  rw [mem_support]
  constructor
  · rintro ⟨i,hi⟩
    exact (p.down.monotone (Fin.le_last i)) hi
  · exact fun h => ⟨_,h⟩

def bottomToCylinder : orderedNerve.{u} C.BottomVertex ⟶ C.cylinder.toSSet where
  app a := ↾fun p => ⟨(orderedNerveMap C.bottomVertex).app a p,by
    change C.allowed (support ((orderedNerveMap C.bottomVertex).app a p))
    rw [C.bottom_support p]
    exact (p.down (Fin.last a.unop.len)).property⟩
  naturality _ _ _ := rfl

def BottomMarked : (orderedNerve.{u} C.BottomVertex).Subcomplex where
  obj a := {p | C.marked ((p.down (Fin.last a.unop.len)).val.val)}
  map e p hp := C.marked_down hp (p.down.monotone (Fin.le_last (e.unop.toOrderHom _)))

end SSet.NativeSubdivisionCylinder.BoundedSourcePair
