module

public import Mathlib
public import AutomaticCoherence.UniformNativeCancellationFiltration
public import AutomaticCoherence.BoundedNativeSubdivisionSourcePair

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.BoundedSourcePair
universe u
variable {P : Type} [LinearOrder P] (C : BoundedSourcePair P)
variable {K : SSet.{u}} [SSet.KanComplex K]

theorem localOld_to_layer {n : Nat} {T : Finset P} (h : T.card=n+1) (valid : C.allowed T)
    {a : SimplexCategoryᵒᵖ} (p : (nativeOld.{u} n).toSSet.obj a) :
    ((C.chart h valid).app a p.val).val∈(C.datum.layer C.old n).obj a := by
  rcases p.property with bottom | ⟨j,miss⟩
  · exact Or.inl (Or.inl (fun i => (relabel_bottom _ _).mpr (bottom i)))
  · right
    have hh : support p.val ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun e => ?_⟩
      exact miss (e ▸ Finset.mem_univ j)
    have num := Finset.card_lt_card hh
    change (support ((orderedNerveMap (relabelVertex (indexedFace T h))).app a p.val)).card ≤ n
    rw [relabel_support,Finset.card_map]
    exact Nat.lt_succ_iff.mp (by simpa using num)

def oldRestriction {n : Nat} {T : Finset P} (h : T.card=n+1) (valid : C.allowed T) :
    (nativeOld.{u} n).toSSet ⟶ (C.datum.layer C.old n).toSSet where
  app a := ↾fun p => ⟨((C.chart h valid).app a p.val).val,C.localOld_to_layer h valid p⟩
  naturality _ _ _ := rfl

theorem old_in_chart {n : Nat} {T : Finset P} (h : T.card=n+1)
    (notMarked : ¬C.marked T) {a : SimplexCategoryᵒᵖ} (p : (C.datum.cell T).toSSet.obj a)
    (oldp : p.val∈(C.datum.layer C.old n).obj a) :
    (C.chartInverse h).app a p∈(nativeOld n).obj a := by
  let q := (C.chartInverse h).app a p
  have hq : (orderedNerveMap (relabelVertex (indexedFace T h))).app a q=p.val.val :=
    literalPullback_right (indexedFace T h) p.val.val
      (fun x hx => (indexedFace_range T h x).mpr (p.property hx))
  have size : (support p.val.val).card=(support q).card := by
    rw [←hq,relabel_support,Finset.card_map]
  rcases oldp with (bottom | mark) | small
  · exact Or.inl (fun i => (relabel_bottom _ _).mp (by
      have eq : relabelVertex (indexedFace T h) (q.down i)=p.val.val.down i :=
        congrFun (congrArg (fun (x : (orderedNerve (Vertex P)).obj a) =>
          (x.down : Fin (a.unop.len+1) → Vertex P)) hq) i
      rw [eq]
      exact bottom i))
  · right
    by_contra no
    push_neg at no
    have all : support q=Finset.univ := Finset.eq_univ_of_forall no
    have cs : (support p.val.val).card=n+1 := by rw [size,all]; simp
    have exactSupport : support p.val.val=T :=
      Finset.eq_of_subset_of_card_le p.property ((h.trans cs.symm).le)
    exact notMarked (exactSupport ▸ mark)
  · right
    by_contra no
    push_neg at no
    have all : support q=Finset.univ := Finset.eq_univ_of_forall no
    have cs : (support p.val.val).card=n+1 := by rw [size,all]; simp
    change (support p.val.val).card ≤ n at small
    omega

theorem localExtension {n : Nat} (f : (C.datum.layer C.old n).toSSet ⟶ K)
    (T : Finset P) (new : C.datum.NewCell C.old n T) :
    ∃ g : (C.datum.cell T).toSSet ⟶ K, C.datum.Requirement C.old n f T g := by
  obtain ⟨h,valid,notMarked⟩ := C.new_support new
  obtain ⟨g,hg⟩ := Uniform.extendLiteralCylinder_unbounded (C.oldRestriction h valid ≫ f)
  refine ⟨C.chartInverse h ≫ g,?_⟩
  intro a p oldp
  let q := (C.chartInverse h).app a p
  have qold : q∈(nativeOld n).obj a := C.old_in_chart h notMarked p oldp
  have equal := ConcreteCategory.congr_hom (NatTrans.congr_app hg a) ⟨q,qold⟩
  have back : ((C.oldRestriction h valid).app a ⟨q,qold⟩).val=p.val :=
    congrArg Subtype.val (C.chart_inverse h valid p)
  exact equal.trans (congrArg (f.app a) (Subtype.ext back))

theorem extendLayers (n : Nat) (f : C.old.toSSet ⟶ K) :
    ∃ g : (C.datum.layer C.old n).toSSet ⟶ K,
      inclusionOfLE (C.datum.layer_old C.old n) ≫ g=f := by
  induction n with
  | zero =>
    let g : (C.datum.layer C.old 0).toSSet ⟶ K :=
      inclusionOfLE (show C.datum.layer C.old 0 ≤ C.old from le_of_eq C.layer0) ≫ f
    exact ⟨g,rfl⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨j,hj⟩ := C.datum.extendStep (C.localExtension g)
    refine ⟨j,?_⟩
    have eq : inclusionOfLE (C.datum.layer_old C.old (n+1)) =
        inclusionOfLE (C.datum.layer_old C.old n) ≫
          inclusionOfLE (C.datum.layer_inclusion C.old (Nat.le_succ n)) := rfl
    rw [eq,Category.assoc,hj,hg]

/-- Global native cancellation theorem for every ordered source pair
with its supplied finite support bound, retaining every marked physical cell and
the entire subdivided bottom exactly. -/
theorem extendGlobalCylinder (f : C.old.toSSet ⟶ K) :
    ∃ g : C.cylinder.toSSet ⟶ K, C.old.ι ≫ g=f := by
  obtain ⟨g,hg⟩ := C.extendLayers C.bound f
  let hi : C.cylinder.toSSet ⟶ (C.datum.layer C.old C.bound).toSSet :=
    { app := fun a => ↾fun p => ⟨p,Or.inr (C.dimension _ p.property)⟩
      naturality := fun _ _ _ => rfl }
  exact ⟨hi ≫ g,hg⟩

end SSet.NativeSubdivisionCylinder.BoundedSourcePair
