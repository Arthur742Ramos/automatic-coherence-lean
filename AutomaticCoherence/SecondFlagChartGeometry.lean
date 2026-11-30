module

public import Mathlib
public import AutomaticCoherence.SecondFlagOrderComplexHomeomorphism

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

open private regularSubcomplexToFat from SecondFlagOrderComplexHomeomorphism

private noncomputable def secondFlagInclude (X : SSet.{u}) : RegularSecondFlagNerve X ⟶ FullSecondFlagNerve X :=
  (X.regularSecondFlagNerveIso).hom ≫ X.regularSecondFlagSubcomplex.ι

private theorem secondFlag_image_formula (X : SSet.{u})
    (z : SSet.nnToTop.obj (RegularSecondFlagNerve X)) :
    X.secondFlagOrderComplexHomeomorph z =
     X.monicFlagFatHomeomorph ((FirstFlagNerve X).fatToOrdinary
      ((FirstFlagNerve X).monicFlagFatHomeomorph (SSet.nnToTop.map (secondFlagInclude X) z))) := by
  change X.monicFlagFatHomeomorph ((FirstFlagNerve X).fatToOrdinary
    ((regularSubcomplexToFat X (SSet.nnToTop.map (X.regularSecondFlagNerveIso).hom z)).val))=_
  change X.monicFlagFatHomeomorph ((FirstFlagNerve X).fatToOrdinary
    ((FirstFlagNerve X).monicFlagFatHomeomorph
      (SSet.nnToTop.map X.regularSecondFlagSubcomplex.ι
        (SSet.nnToTop.map (X.regularSecondFlagNerveIso).hom z))))=_
  rw [secondFlagInclude,SSet.nnToTop.map_comp]
  rfl

private theorem fatToOrdinary_characteristicAt (X : SSet.{u}) (a : SimplexCategory)
    (x : X.obj (op a)) (t : a.toTopObj) :
    X.fatToOrdinary (X.fatCharacteristicAt a x t) = X.characteristicMapAt a x t := by
  induction a using SimplexCategory.rec
  rfl

/-- A second order-simplex chart is the matching first simplex chart
with its exact barycentric incidence coordinates. This uses the same
coefficient vector throughout, including zero weights. -/
theorem secondFlagOrderComplexHomeomorph_characteristic (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (RegularFlagFace X) n) (t : (mk n).toTopObj) :
    let G := F ⋙ X.regularFlagFaceInclusion
    let z := G.obj (Fin.last n)
    X.secondFlagOrderComplexHomeomorph ((RegularSecondFlagNerve X).characteristicMapAt (mk n) F t) =
      X.monicFlagFatHomeomorph ((FirstFlagNerve X).characteristicMapAt
        z.occurrence.unop.1.unop z.occurrence.unop.2 (monicFlagNestedCoordinates G t)) := by
  dsimp only
  rw [secondFlag_image_formula]
  rw [characteristicMapAt_map]
  change X.monicFlagFatHomeomorph ((FirstFlagNerve X).fatToOrdinary
    ((FirstFlagNerve X).monicFlagFatHomeomorph ((FullSecondFlagNerve X).characteristicMapAt
      (mk n) (F ⋙ X.regularFlagFaceInclusion) t))) = _
  apply congrArg X.monicFlagFatHomeomorph
  rw [(FirstFlagNerve X).monicFlagFatHomeomorph_apply,monicFlagToFat_characteristic,
    fatToOrdinary_characteristicAt]
  rfl

end SSet
