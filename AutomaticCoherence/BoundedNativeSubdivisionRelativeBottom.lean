module

public import Mathlib
public import AutomaticCoherence.BoundedNativeSubdivisionCylinderEnds

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.BoundedSourcePair
universe u
variable {P : Type} [LinearOrder P] (C : BoundedSourcePair P)

def faceOfBottom (v : Vertex P) (h : IsBottom v) : FaceVertex P :=
  match v with
  | .bottom F => F
  | .top _ => False.elim h

omit [LinearOrder P] in
theorem faceOfBottom_back (v : Vertex P) (h : IsBottom v) :
    Vertex.bottom (faceOfBottom v h)=v := by
  cases v
  · rfl
  · exact False.elim h

def bottomCoords {a : SimplexCategoryᵒᵖ} (p : C.cylinder.toSSet.obj a)
    (all : ∀ i, IsBottom (p.val.down i)) : (orderedNerve.{u} C.BottomVertex).obj a :=
  ULift.up ⟨fun i => ⟨faceOfBottom (p.val.down i) (all i),by
    apply C.allowed_down p.property
    intro x hx
    refine (mem_support p.val x).mpr ⟨i,?_⟩
    rw [←faceOfBottom_back (p.val.down i) (all i)]
    exact hx⟩,fun i j e => by
      have h := p.val.down.monotone e
      rw [←faceOfBottom_back (p.val.down i) (all i),
        ←faceOfBottom_back (p.val.down j) (all j)] at h
      exact h⟩

theorem bottomCoords_back {a : SimplexCategoryᵒᵖ} (p : C.cylinder.toSSet.obj a)
    (all : ∀ i, IsBottom (p.val.down i)) :
    C.bottomToCylinder.app a (C.bottomCoords p all)=p := by
  apply Subtype.ext
  apply ULift.ext
  apply OrderHom.ext
  funext i
  exact faceOfBottom_back _ _

theorem bottomCoords_marked {a : SimplexCategoryᵒᵖ} (p : C.cylinder.toSSet.obj a)
    (all : ∀ i, IsBottom (p.val.down i)) (m : C.marked (support p.val)) :
    C.bottomCoords p all∈C.BottomMarked.obj a := by
  have e := congrArg Subtype.val (C.bottomCoords_back p all)
  have eq := C.bottom_support (C.bottomCoords p all)
  change support ((C.bottomToCylinder.app a (C.bottomCoords p all)).val)=_ at eq
  change C.marked ((C.bottomCoords p all).down (Fin.last a.unop.len)).val.val
  rw [←eq,e]
  exact m

def projectedMarkedTop {a : SimplexCategoryᵒᵖ} (p : C.cylinder.toSSet.obj a)
    (m : C.marked (support p.val)) : C.topMarked.toSSet.obj a :=
  ⟨C.retractTop.app a p,C.marked_down m (lastVertex_support p.val)⟩

/-- Original canonical last vertex on the subdivided marked boundary. -/
def markedLast : C.BottomMarked.toSSet ⟶ C.topMarked.toSSet where
  app a := ↾fun p => C.projectedMarkedTop (C.bottomToCylinder.app a p.val) (by
    change C.marked (support ((orderedNerveMap C.bottomVertex).app a p.val))
    rw [C.bottom_support]
    exact p.property)
  naturality _ _ _ := rfl

def bottomIntoOld : orderedNerve.{u} C.BottomVertex ⟶ C.old.toSSet where
  app a := ↾fun p => ⟨C.bottomToCylinder.app a p,Or.inl (fun _ => trivial)⟩
  naturality _ _ _ := rfl

def markedTopIntoOld : C.topMarked.toSSet ⟶ C.old.toSSet where
  app a := ↾fun p => ⟨C.topToCylinder.app a p.val,Or.inr (by
    change C.marked (support ((orderedNerveMap topEmbedding).app a p.val.val))
    rw [top_support]
    exact p.property)⟩
  naturality _ _ _ := rfl

theorem projectedMarkedTop_top {a : SimplexCategoryᵒᵖ} (p : C.topMarked.toSSet.obj a)
    (m : C.marked (support (C.topToCylinder.app a p.val).val)) :
    C.projectedMarkedTop (C.topToCylinder.app a p.val) m=p := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app C.topRetracts a) p.val

end SSet.NativeSubdivisionCylinder.BoundedSourcePair
