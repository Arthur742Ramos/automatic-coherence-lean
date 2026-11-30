module

public import Mathlib
public import AutomaticCoherence.NativePrismGridGlue

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeOrdinaryPrism
universe u
variable {P : Type} [PartialOrder P] {B : Set P}
variable {K : SSet.{u}} [SSet.KanComplex K]

theorem gridSteps (N : Nat) (f : (gridLayer.{u} B 0).toSSet ⟶ K) :
    ∃ g : (gridLayer.{u} B N).toSSet ⟶ K,
      inclusionOfLE (gridLayer_mono B (Nat.zero_le N)) ≫ g=f := by
  induction N with
  | zero => exact ⟨f,rfl⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨j,hj⟩ := gridStep g
    refine ⟨j,?_⟩
    have e : inclusionOfLE (gridLayer_mono B (Nat.zero_le (n+1))) =
      inclusionOfLE (gridLayer_mono B (Nat.zero_le n)) ≫
        inclusionOfLE (gridLayer_mono B (Nat.le_succ n)) := rfl
    rw [e,Category.assoc,hj,hg]

def bottomMap (B : Set P) : orderedNerve.{u} P ⟶ (gridLayer.{u} B 0).toSSet where
  app a := ↾fun p => ⟨(OrdinalCarrierData.endpoint 0).app a p,Or.inl (fun _ => rfl)⟩
  naturality _ _ _ := rfl

def includeMarked (B : Set P) : orderedNerve.{u} ↥B ⟶ orderedNerve.{u} P :=
  orderedNerveMap ⟨Subtype.val,fun _ _ h => h⟩

def markedInclusion (B : Set P) : orderedNerve.{u} (↥B×Fin 2) ⟶
    orderedNerve.{u} (P×Fin 2) :=
  orderedNerveMap (⟨fun x => (x.1.val,x.2),fun a b h => by
    change a.1.val ≤ b.1.val ∧ a.2 ≤ b.2
    exact ⟨h.1,h.2⟩⟩ : (↥B×Fin 2) →o (P×Fin 2))

def markedPrismMap (B : Set P) : orderedNerve.{u} (↥B×Fin 2) ⟶
    (gridLayer.{u} B 0).toSSet where
  app a := ↾fun p => ⟨(markedInclusion B).app a p,Or.inr (Or.inl (fun i => (p.down i).1.property))⟩
  naturality _ _ _ := rfl

private def projectedBase {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) : (orderedNerve.{u} P).obj a :=
  ULift.up ⟨fun i => (p.down i).1,fun _ _ e => (p.down.monotone e).1⟩

private def projectedMarked {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) (h : ∀ i, (p.down i).1∈B) :
    (orderedNerve.{u} (↥B×Fin 2)).obj a :=
  ULift.up ⟨fun i => (⟨(p.down i).1,h i⟩,(p.down i).2),
    fun _ _ e => ⟨(p.down.monotone e).1,(p.down.monotone e).2⟩⟩

private theorem exactlyMarked {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) (h : ∀ i, (p.down i).1∈B)
    (bottom : ∀ i, (p.down i).2=0) :
    (OrdinalCarrierData.endpoint 0).app a
      (ULift.up ⟨fun i => (⟨(p.down i).1,h i⟩ : ↥B),fun _ _ e => (p.down.monotone e).1⟩) =
    projectedMarked p h := by
  apply ULift.ext
  apply OrderHom.ext
  funext i
  exact Prod.ext rfl (bottom i).symm

private theorem marked_if_not_bottom {a : SimplexCategoryᵒᵖ}
    (p : (gridLayer.{u} B 0).toSSet.obj a) (h : ¬∀ i, (p.val.down i).2=0) :
    ∀ i, (p.val.down i).1∈B := by
  rcases p.property with bottom | marked | empty
  · exact False.elim (h bottom)
  · exact marked
  · exact False.elim ((Nat.not_le_of_gt (Finset.card_pos.mpr (sourceSupport_nonempty p.val))) empty)

private noncomputable def boundarySlot
    (g : orderedNerve.{u} P ⟶ K) (h : orderedNerve.{u} (↥B×Fin 2) ⟶ K)
    (a : SimplexCategoryᵒᵖ) (p : (gridLayer.{u} B 0).toSSet.obj a) : K.obj a := by
  classical
  exact if b : ∀ i, (p.val.down i).2=0 then g.app a (projectedBase p.val)
    else h.app a (projectedMarked p.val (marked_if_not_bottom p b))

omit [SSet.KanComplex K] in
theorem gridBoundaryMaps
    (g : orderedNerve.{u} P ⟶ K) (h : orderedNerve.{u} (↥B×Fin 2) ⟶ K)
    (overlap : OrdinalCarrierData.endpoint 0 ≫ h = includeMarked B ≫ g) :
    ∃ old : (gridLayer.{u} B 0).toSSet ⟶ K,
      bottomMap B ≫ old=g ∧ markedPrismMap B ≫ old=h := by
  classical
  have markedAgrees {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (P×Fin 2)).obj a)
      (mark : ∀ i, (p.down i).1∈B) (bottom : ∀ i, (p.down i).2=0) :
      h.app a (projectedMarked p mark)=g.app a (projectedBase p) := by
    rw [←exactlyMarked p mark bottom]
    let w : (orderedNerve.{u} ↥B).obj a :=
      ULift.up ⟨fun i => (⟨(p.down i).1,mark i⟩ : ↥B),fun _ _ e => (p.down.monotone e).1⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app overlap a) w
  let old : (gridLayer.{u} B 0).toSSet ⟶ K :=
    { app := boundarySlot g h
      naturality := by
        intro a b e
        funext p
        let q := (gridLayer B 0).toSSet.map e p
        change boundarySlot g h b q = K.map e (boundarySlot g h a p)
        by_cases hp : ∀ i, (p.val.down i).2=0
        · have hq : ∀ i, (q.val.down i).2=0 := fun i => hp (e.unop.toOrderHom i)
          simp only [boundarySlot,dif_pos hp,dif_pos hq]
          exact ConcreteCategory.congr_hom (g.naturality e) (projectedBase p.val)
        · have pm := marked_if_not_bottom p hp
          have qm : ∀ i, (q.val.down i).1∈B := fun i => pm (e.unop.toOrderHom i)
          have natural := ConcreteCategory.congr_hom (h.naturality e) (projectedMarked p.val pm)
          change h.app b (projectedMarked q.val qm) = K.map e (h.app a (projectedMarked p.val pm)) at natural
          simp only [boundarySlot,dif_neg hp]
          rw [←natural]
          by_cases hq : ∀ i, (q.val.down i).2=0
          · rw [dif_pos hq]
            exact (markedAgrees q.val qm hq).symm
          · rw [dif_neg hq] }
  refine ⟨old,?_,?_⟩
  · apply NatTrans.ext
    funext a
    ext p
    change boundarySlot g h a ((bottomMap B).app a p)=g.app a p
    unfold boundarySlot
    rw [dif_pos (show ∀ i, (((bottomMap B).app a p).val.down i).2=0 from fun _ => rfl)]
    rfl
  · apply NatTrans.ext
    funext a
    ext p
    let q := (markedPrismMap B).app a p
    change boundarySlot g h a q=h.app a p
    have qm : ∀ i, (q.val.down i).1∈B := fun i => (p.down i).1.property
    have repr : projectedMarked q.val qm=p := rfl
    unfold boundarySlot
    by_cases bot : ∀ i, (q.val.down i).2=0
    · rw [dif_pos bot,←markedAgrees q.val qm bot,repr]
    · rw [dif_neg bot]
      exact congrArg (h.app a) repr

/-- Actual extension of a supplied literal bottom/marked-boundary
prism to every simplex in a bounded native ordered grid. -/
theorem extendGridPrism (N : Nat)
    (bound : ∀ a (p : (orderedNerve.{u} (P×Fin 2)).obj a), (sourceSupport p).card ≤ N)
    (g : orderedNerve.{u} P ⟶ K) (h : orderedNerve.{u} (↥B×Fin 2) ⟶ K)
    (overlap : OrdinalCarrierData.endpoint 0 ≫ h = includeMarked B ≫ g) :
    ∃ G : orderedNerve.{u} (P×Fin 2) ⟶ K,
      OrdinalCarrierData.endpoint 0 ≫ G=g ∧
      markedInclusion B ≫ G=h := by
  obtain ⟨old,hbottom,hmarked⟩ := gridBoundaryMaps g h overlap
  obtain ⟨glued,hglued⟩ := gridSteps N old
  let whole : orderedNerve.{u} (P×Fin 2) ⟶ (gridLayer.{u} B N).toSSet :=
    { app := fun a => ↾fun p => ⟨p,Or.inr (Or.inr (bound a p))⟩
      naturality := fun _ _ _ => rfl }
  refine ⟨whole ≫ glued,?_,?_⟩
  · rw [←hbottom,←hglued]
    rfl
  · rw [←hmarked,←hglued]
    rfl

end SSet.NativeOrdinaryPrism
