module

public import Mathlib
public import AutomaticCoherence.ExactFacetSubdivisionTags

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

open private regularFlagFaceInclusion_natural from SecondFlagNaturality

/-- Exact last-vertex naturality: the first flag's ordinal map uses
the same vertex positions under arbitrary original relabelling. -/
theorem monicCarrierLastVertex_natural {X Y : SSet.{u}} (F : X ⟶ Y) :
    monicFlagNerveMap F ≫ Y.monicCarrierLastVertex = X.monicCarrierLastVertex ≫ F := by
  apply NatTrans.ext
  funext a G
  let E := G ⋙ X.monicCarrierInclusion
  let x := (E.obj (Fin.last a.unop.len)).unop.2
  let f := flagVertexMap E
  change Y.map f.op (F.app _ x)=F.app _ (X.map f.op x)
  exact (congrFun (F.naturality f.op) x).symm

private theorem regularSecondFullInclusion_square {X Y : SSet.{u}} (F : X ⟶ Y) :
    (regularSecondNerveMap F) ≫ (Y.regularSecondFlagNerveIso).hom ≫ Y.regularSecondFlagSubcomplex.ι =
      (X.regularSecondFlagNerveIso).hom ≫ X.regularSecondFlagSubcomplex.ι ≫
        monicFlagNerveMap (monicFlagNerveMap F) := by
  apply NatTrans.ext
  funext a G
  change G ⋙ (regularFlagFaceMap F).toFunctor ⋙ Y.regularFlagFaceInclusion =
    (G ⋙ X.regularFlagFaceInclusion) ⋙ MonicCarrier.mapNat (monicFlagNerveMap F)
  exact congrArg (fun A => G ⋙ A) (regularFlagFaceInclusion_natural F)

/-- The exact composite of the two last-vertex maps is natural under
every original chart, including noninjective or degenerate labels. -/
theorem secondFlagOriginalLastVertex_natural {X Y : SSet.{u}} (F : X ⟶ Y) :
    regularSecondNerveMap F ≫ Y.secondFlagOriginalLastVertex =
      X.secondFlagOriginalLastVertex ≫ F := by
  unfold secondFlagOriginalLastVertex
  rw [←Category.assoc (regularSecondNerveMap F)]
  simp only [Category.assoc]
  conv_lhs =>
    rw [←Category.assoc (regularSecondNerveMap F) (Y.regularSecondFlagNerveIso).hom]
    rw [←Category.assoc (regularSecondNerveMap F ≫ (Y.regularSecondFlagNerveIso).hom)
      Y.regularSecondFlagSubcomplex.ι]
    rw [Category.assoc (regularSecondNerveMap F) (Y.regularSecondFlagNerveIso).hom
      Y.regularSecondFlagSubcomplex.ι]
    rw [regularSecondFullInclusion_square F]
  simp only [Category.assoc]
  rw [←Category.assoc (monicFlagNerveMap (monicFlagNerveMap F))]
  rw [monicCarrierLastVertex_natural (monicFlagNerveMap F)]
  simp only [Category.assoc]
  rw [monicCarrierLastVertex_natural F]

end SSet
