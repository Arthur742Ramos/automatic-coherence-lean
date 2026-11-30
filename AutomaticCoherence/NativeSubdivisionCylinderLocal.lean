module

public import Mathlib
public import AutomaticCoherence.NativeSubdivisionCylinderOrdinal

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder
universe u

def IsBottom {P : Type} : Vertex P → Prop
  | .bottom _ => True
  | .top _ => False

theorem originalSlot_footprint {n : Nat} (v : Vertex (Fin (n+1))) (j : Fin (n+1)) :
    OrderedCylinderCertificate.originalSlot n (ordinalEncode v).val j.val=true ↔ j∈footprint v := by
  cases v with
  | bottom F =>
    change (if (encodeMask F.val < OrderedCylinderCertificate.base n : Bool) then
      (encodeMask F.val).testBit j.val else _)=true ↔ j∈F.val
    have h := encodeMask_bound F.val
    simp only [h,decide_true,if_true]
    exact encodeMask_testBit F.val j
  | top i =>
    have h : ¬OrderedCylinderCertificate.base n+i.val < OrderedCylinderCertificate.base n := by omega
    change (if (OrderedCylinderCertificate.base n+i.val < OrderedCylinderCertificate.base n : Bool)
      then _ else (OrderedCylinderCertificate.base n+i.val-OrderedCylinderCertificate.base n == j.val))=true ↔
      j∈({i} : Finset (Fin (n+1)))
    simp only [h,decide_false,Bool.false_eq_true,if_false,Nat.add_sub_cancel_left,beq_iff_eq,Finset.mem_singleton]
    exact ⟨fun e => Fin.ext e.symm,fun e => congrArg Fin.val e.symm⟩

theorem codeLower_bottom {n : Nat} (v : Vertex (Fin (n+1))) :
    OrderedCylinderCertificate.lower n (ordinalEncode v).val=true ↔ IsBottom v := by
  cases v
  · simp [OrderedCylinderCertificate.lower,ordinalEncode,IsBottom,encodeMask_bound]
  · simp [OrderedCylinderCertificate.lower,ordinalEncode,IsBottom]

def ordinalWrite (n : Nat) : Vertex (Fin (n+1)) →o Code n :=
  ⟨ordinalEncode,fun _ _ h => (ordinal_le _ _).mpr h⟩

def ordinalRead (n : Nat) : Code n →o Vertex (Fin (n+1)) :=
  ⟨ordinalDecode,fun _ _ h => (cylinderOrdinalIso n).symm.monotone h⟩

def nativeOld (n : Nat) : (orderedNerve.{u} (Vertex (Fin (n+1)))).Subcomplex where
  obj a := {p | (∀ i, IsBottom (p.down i)) ∨ ∃ j : Fin (n+1), j∉support p}
  map f p hp := by
    rcases hp with all | ⟨j,miss⟩
    · exact Or.inl (fun i => all (f.unop.toOrderHom i))
    · exact Or.inr ⟨j,fun h => miss (support_precompose f p h)⟩

theorem encodedOld_iff {n : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex (Fin (n+1)))).obj a) :
    (orderedNerveMap (ordinalWrite n)).app a p∈
       (OrderedCylinderCertificate.attachedComplex n []).obj a ↔ p ∈ (nativeOld n).obj a := by
  classical
  change OrderedCylinderCertificate.present n []
    (List.ofFn (fun i => (ordinalEncode (p.down i)).val))=true ↔
    (∀ i, IsBottom (p.down i)) ∨ ∃ j : Fin (n+1), j∉support p
  simp only [OrderedCylinderCertificate.present,List.any_nil,Bool.or_false,
    OrderedCylinderCertificate.oldChain,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,Bool.not_eq_true']
  apply or_congr
  · constructor
    · intro h i
      exact (codeLower_bottom _).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · intro h x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (codeLower_bottom _).mpr (h i)
  · constructor
    · rintro ⟨j,hj,absent⟩
      refine ⟨⟨j,hj⟩,?_⟩
      intro mem
      obtain ⟨i,hi⟩ := (mem_support p ⟨j,hj⟩).mp mem
      have eq := (originalSlot_footprint (p.down i) ⟨j,hj⟩).mpr hi
      have contra : (List.ofFn (fun i : Fin (a.unop.len+1) => (ordinalEncode (p.down i)).val)).any
          (fun v => OrderedCylinderCertificate.originalSlot n v j)=true := List.any_eq_true.mpr
        ⟨(ordinalEncode (p.down i)).val,List.mem_ofFn.mpr ⟨i,rfl⟩,eq⟩
      rw [absent] at contra
      cases contra
    · rintro ⟨j,miss⟩
      refine ⟨j.val,j.isLt,Bool.eq_false_of_not_eq_true (fun eq => ?_)⟩
      obtain ⟨v,hv,hs⟩ := List.any_eq_true.mp eq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact miss ((mem_support p j).mpr ⟨i,(originalSlot_footprint _ j).mp hs⟩)

private theorem ordinal_composition (n : Nat) :
    orderedNerveMap.{u} (ordinalWrite n) ≫
      orderedNerveMap (ordinalRead n) = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  ext p
  apply ULift.ext
  apply OrderHom.ext
  funext i
  exact (cylinderOrdinalIso n).symm_apply_apply _

/-- Local cancellation on bona fide literal source subsets, not an
uninterpreted code presentation, preserves bottom and every strict
proper original face cylinder on the nose. -/
theorem extendLiteralCylinder {n : Nat} (h : n≤3) {K : SSet.{u}} [SSet.KanComplex K]
    (f : (nativeOld.{u} n).toSSet ⟶ K) :
    ∃ g : orderedNerve.{u} (Vertex (Fin (n+1))) ⟶ K, (nativeOld n).ι ≫ g=f := by
  let write := orderedNerveMap.{u} (ordinalWrite n)
  let read := orderedNerveMap.{u} (ordinalRead n)
  have comp : write ≫ read=𝟙 _ := ordinal_composition n
  let liftOld : (OrderedCylinderCertificate.attachedComplex.{u} n []).toSSet ⟶ (nativeOld n).toSSet :=
    { app := fun a => ↾fun p => ⟨read.app a p.val,by
        apply (encodedOld_iff _).mp
        have eq : write.app a (read.app a p.val)=p.val := by
          apply ULift.ext
          apply OrderHom.ext
          funext i
          exact (cylinderOrdinalIso n).apply_symm_apply _
        rw [eq]
        exact p.property⟩
      naturality := fun _ _ _ => rfl }
  obtain ⟨G,hG⟩ := OrderedCylinderCertificate.cylinder_extend h (liftOld ≫ f)
  let intoTop : orderedNerve.{u} (Code n) ⟶
      (⊤ : (orderedNerve.{u} (Code n)).Subcomplex).toSSet :=
    { app := fun a => ↾fun p => ⟨p,by trivial⟩
      naturality := fun _ _ _ => rfl }
  refine ⟨write ≫ intoTop ≫ G,?_⟩
  apply NatTrans.ext
  funext a
  ext p
  let c : (OrderedCylinderCertificate.attachedComplex.{u} n []).toSSet.obj a :=
    ⟨write.app a p.val,(encodedOld_iff p.val).mpr p.property⟩
  have hp : (liftOld.app a c).val=p.val :=
    ConcreteCategory.congr_hom (NatTrans.congr_app comp a) p.val
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG a) c).trans
    (congrArg (f.app a) (Subtype.ext hp))

end SSet.NativeSubdivisionCylinder
