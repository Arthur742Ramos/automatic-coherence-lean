module

public import Mathlib
public import AutomaticCoherence.SecondFlagNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- The actual preimage of one labelled star under any original
simplicial map is the union of stars of all of its literal regular
flag lifts. No uniqueness of the global label preimage is assumed. -/
theorem regularSecondStar_preimage {X Y : SSet.{u}} (F : X ⟶ Y) (b : RegularFlagFace Y)
    (p : SSet.nnToTop.obj (RegularSecondFlagNerve X)) :
    SSet.nnToTop.map (regularSecondNerveMap F) p ∈ nerveCoordinateOpenStar (RegularFlagFace Y) b ↔
      ∃ a : RegularFlagFace X, regularFlagFaceMap F a=b ∧
        p ∈ nerveCoordinateOpenStar (RegularFlagFace X) a := by
  let N := RegularSecondFlagNerve X
  obtain ⟨d,G,q,rfl,pos⟩ := N.exists_positive_nondegenerate_characteristic_preimage p
  erw [characteristicMapAt_map]
  change (RegularSecondFlagNerve Y).characteristicMapAt (mk d) (G.val ⋙ (regularFlagFaceMap F).toFunctor) q ∈
    nerveCoordinateOpenStar (RegularFlagFace Y) b ↔ _
  rw [nerveCoordinateOpenStar_positiveChart_iff _ _ q pos b]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨G.val.obj i,h,(nerveCoordinateOpenStar_positiveChart_iff _ G.val q pos _).mpr ⟨i,rfl⟩⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨i,hi⟩ := (nerveCoordinateOpenStar_positiveChart_iff _ G.val q pos a).mp h
    refine ⟨i,?_⟩
    change regularFlagFaceMap F (G.val.obj i)=b
    rw [hi,ha]

theorem regularSecondStar_lifts_disjoint {X Y : SSet.{u}} (F : X ⟶ Y)
    {a a' : RegularFlagFace X} (ne : a≠a') (h : regularFlagFaceMap F a=regularFlagFaceMap F a') :
    Disjoint (nerveCoordinateOpenStar (RegularFlagFace X) a) (nerveCoordinateOpenStar (RegularFlagFace X) a') := by
  apply Set.disjoint_left.mpr
  intro p pa pa'
  let N := RegularSecondFlagNerve X
  obtain ⟨d,G,q,rfl,pos⟩ := N.exists_positive_nondegenerate_characteristic_preimage p
  obtain ⟨i,hi⟩ := (nerveCoordinateOpenStar_positiveChart_iff _ G.val q pos a).mp pa
  obtain ⟨j,hj⟩ := (nerveCoordinateOpenStar_positiveChart_iff _ G.val q pos a').mp pa'
  have dim : a.val.dimension=a'.val.dimension := congrArg (fun b : RegularFlagFace Y => b.val.dimension) h
  have strict := (RegularFlagFace.strict_dimension X).comp (nondegenerate_regularFlag_order_strict X G)
  have e : i=j := strict.injective (by
    change (G.val.obj i).val.dimension=(G.val.obj j).val.dimension
    rw [hi,hj,dim])
  exact ne (hi.symm.trans (e ▸ hj))

/-- A connected piece whose image is carried by a fixed star has one
constant literal star lift in the original marked chart. Regarded as
a geometric chart map to X, repeated original face occurrences cannot
switch the chosen lift inside the piece. -/
theorem regularSecondStar_connected_unique_lift {X Y : SSet.{u}} (F : X ⟶ Y)
    (b : RegularFlagFace Y) {T : Type*} [TopologicalSpace T]
    (g : C(T,SSet.nnToTop.obj (RegularSecondFlagNerve X))) (S : Set T)
    (non : S.Nonempty) (conn : IsPreconnected S)
    (h : ∀ t∈S, SSet.nnToTop.map (regularSecondNerveMap F) (g t) ∈
      nerveCoordinateOpenStar (RegularFlagFace Y) b) :
    ∃! a : RegularFlagFace X, regularFlagFaceMap F a=b ∧
      ∀ t∈S, g t∈nerveCoordinateOpenStar (RegularFlagFace X) a := by
  classical
  obtain ⟨t,ts⟩ := non
  obtain ⟨a,ha,star⟩ := (regularSecondStar_preimage F b (g t)).mp (h t ts)
  let U := nerveCoordinateOpenStar (RegularFlagFace X) a
  let V := ⋃ c : {w : RegularFlagFace X // regularFlagFaceMap F w=b ∧ w≠a},
    nerveCoordinateOpenStar (RegularFlagFace X) c.val
  have openU : IsOpen U := nerveCoordinateOpenStar_isOpen _ _
  have openV : IsOpen V := isOpen_iUnion (fun w => nerveCoordinateOpenStar_isOpen _ _)
  have disj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hy
    exact (Set.disjoint_left.mp (regularSecondStar_lifts_disjoint F w.property.2
      (w.property.1.trans ha.symm))) hw hx
  have cover : g '' S ⊆ U∪V := by
    rintro p ⟨x,xs,rfl⟩
    obtain ⟨w,hw,wx⟩ := (regularSecondStar_preimage F b (g x)).mp (h x xs)
    by_cases eq : w=a
    · apply Or.inl
      change g x∈nerveCoordinateOpenStar (RegularFlagFace X) a
      rwa [←eq]
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨w,hw,eq⟩,wx⟩)
  have meet : ((g '' S)∩U).Nonempty := ⟨g t,⟨t,ts,rfl⟩,star⟩
  have sub := (conn.image g g.continuous.continuousOn).subset_left_of_subset_union openU openV disj cover meet
  refine ⟨a,⟨ha,fun x hx => sub ⟨x,hx,rfl⟩⟩,?_⟩
  intro w hw
  by_contra ne
  exact (Set.disjoint_left.mp (regularSecondStar_lifts_disjoint F ne (hw.1.trans ha.symm))) (hw.2 t ts) star

end SSet
