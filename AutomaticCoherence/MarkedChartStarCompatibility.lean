module

public import Mathlib
public import AutomaticCoherence.BarycentricCellConnected

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

theorem regularFlagFaceMap_comp {X Y Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z)
    (x : RegularFlagFace X) :
    regularFlagFaceMap G (regularFlagFaceMap F x)=regularFlagFaceMap (F≫G) x := by
  apply Subtype.ext
  rfl

/-- Literal star choices obtained in incident original charts glue
by the exact monic ordinal map between the charts, even with
repeated labels. One common point is enough once the lifts persist
through their respective connected pieces. -/
theorem markedChart_starLift_agrees_along_mono {X : SSet.{u}} {i j : Nat}
    (f : mk i ⟶ mk j) [Mono f] (F : StdBlockSimplex.{u} j ⟶ X)
    (p : (mk i).toTopObj) {a : RegularFlagFace (StdBlockSimplex.{u} i)}
    {b : RegularFlagFace (StdBlockSimplex.{u} j)}
    (label : regularFlagFaceMap (SSet.stdSimplex.{u}.map f ≫ F) a = regularFlagFaceMap F b)
    (sa : standardChartFlagLift.{u} i p ∈ nerveCoordinateOpenStar _ a)
    (sb : standardChartFlagLift.{u} j (toTopMap f p) ∈ nerveCoordinateOpenStar _ b) :
    regularFlagFaceMap (SSet.stdSimplex.{u}.map f) a=b := by
  let H := SSet.stdSimplex.{u}.map f
  have equal : regularFlagFaceMap F (regularFlagFaceMap H a)=regularFlagFaceMap F b :=
    (regularFlagFaceMap_comp H F a).trans label
  have src : standardChartFlagLift.{u} j (toTopMap f p) ∈
      nerveCoordinateOpenStar _ (regularFlagFaceMap H a) := by
    rw [←standardChartFlagLift_natural_mono f p,regularSecondStar_preimage]
    exact ⟨a,rfl,sa⟩
  by_contra ne
  exact (Set.disjoint_left.mp (regularSecondStar_lifts_disjoint F ne equal)) src sb

/-- Two overlapping marked cofaces select the same actual lower face
lift transported to each side, when the shared ordinal inclusion is
specified. This tests literal incidence positions, not equality of
a projected name. -/
theorem markedChart_starLift_overlap {X : SSet.{u}} {i j k : Nat}
    (f : mk i ⟶ mk j) (g : mk i ⟶ mk k) [Mono f] [Mono g]
    (F : StdBlockSimplex.{u} j ⟶ X) (G : StdBlockSimplex.{u} k ⟶ X)
    (eq : SSet.stdSimplex.{u}.map f ≫ F=SSet.stdSimplex.{u}.map g ≫ G)
    (p : (mk i).toTopObj) {tag : RegularFlagFace X}
    {b : RegularFlagFace (StdBlockSimplex.{u} j)}
    {c : RegularFlagFace (StdBlockSimplex.{u} k)}
    (btag : regularFlagFaceMap F b=tag) (ctag : regularFlagFaceMap G c=tag)
    (star : SSet.nnToTop.map (regularSecondNerveMap (SSet.stdSimplex.{u}.map f ≫ F))
      (standardChartFlagLift.{u} i p) ∈ nerveCoordinateOpenStar _ tag)
    (sb : standardChartFlagLift.{u} j (toTopMap f p) ∈ nerveCoordinateOpenStar _ b)
    (sc : standardChartFlagLift.{u} k (toTopMap g p) ∈ nerveCoordinateOpenStar _ c) :
    ∃ a : RegularFlagFace (StdBlockSimplex.{u} i),
      standardChartFlagLift.{u} i p ∈ nerveCoordinateOpenStar _ a ∧
      regularFlagFaceMap (SSet.stdSimplex.{u}.map f) a=b ∧
      regularFlagFaceMap (SSet.stdSimplex.{u}.map g) a=c := by
  obtain ⟨a,ha,sa⟩ := (regularSecondStar_preimage
    (SSet.stdSimplex.{u}.map f ≫ F) tag (standardChartFlagLift i p)).mp star
  refine ⟨a,sa,markedChart_starLift_agrees_along_mono f F p (ha.trans btag.symm) sa sb,?_⟩
  apply markedChart_starLift_agrees_along_mono g G p _ sa sc
  rw [←eq,ha,ctag]

end SSet
