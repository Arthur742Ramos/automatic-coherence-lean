module

public import Mathlib
public import AutomaticCoherence.MonicFlagNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

private theorem regularFlagFaceInclusion_natural {X Y : SSet.{u}} (F : X ⟶ Y) :
    (regularFlagFaceMap F).toFunctor ⋙ Y.regularFlagFaceInclusion =
      X.regularFlagFaceInclusion ⋙ MonicCarrier.mapNat (monicFlagNerveMap F) := by
  let A := (regularFlagFaceMap F).toFunctor ⋙ Y.regularFlagFaceInclusion
  let B := X.regularFlagFaceInclusion ⋙ MonicCarrier.mapNat (monicFlagNerveMap F)
  have eq (a : RegularFlagFace X) : A.obj a=B.obj a := rfl
  let e : A ≅ B := NatIso.ofComponents (fun a => eqToIso (eq a))
    (fun {a b} _ => unique_monicArrow_to_regularFlag Y _ _ (regularFlagFaceMap F b).property)
  exact Functor.ext_of_iso e eq

/-- The second genuine order-complex homeomorphism commutes with any
original simplicial re-labelling. Parallel original face incidences
are preserved as arrows; only original labels may become equal. -/
theorem secondFlagOrderComplexHomeomorph_natural {X Y : SSet.{u}} (F : X ⟶ Y)
    (p : SSet.nnToTop.obj (RegularSecondFlagNerve X)) :
    Y.secondFlagOrderComplexHomeomorph (SSet.nnToTop.map (regularSecondNerveMap F) p) =
      fatRealizationMap F (X.secondFlagOrderComplexHomeomorph p) := by
  obtain ⟨d,G,q,rfl⟩ := (RegularSecondFlagNerve X).exists_characteristic_preimage p
  rw [characteristicMapAt_map,Y.secondFlagOrderComplexHomeomorph_characteristic,
    X.secondFlagOrderComplexHomeomorph_characteristic,←monicFlagFatHomeomorph_natural F]
  dsimp only
  apply congrArg Y.monicFlagFatHomeomorph
  let e := G ⋙ X.regularFlagFaceInclusion
  let H := G ⋙ (regularFlagFaceMap F).toFunctor ⋙ Y.regularFlagFaceInclusion
  change (FirstFlagNerve Y).characteristicMapAt
    (H.obj (Fin.last d)).occurrence.unop.1.unop (H.obj (Fin.last d)).occurrence.unop.2
    (monicFlagNestedCoordinates H q) =
    SSet.nnToTop.map (monicFlagNerveMap F) ((FirstFlagNerve X).characteristicMapAt
      (e.obj (Fin.last d)).occurrence.unop.1.unop (e.obj (Fin.last d)).occurrence.unop.2
      (monicFlagNestedCoordinates e q))
  have eH : H = e ⋙ MonicCarrier.mapNat (monicFlagNerveMap F) :=
    congrArg (fun Z => G ⋙ Z) (regularFlagFaceInclusion_natural F)
  rw [eH,characteristicMapAt_map]
  rfl

end SSet
