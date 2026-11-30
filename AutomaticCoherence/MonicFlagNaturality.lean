module

public import Mathlib
public import AutomaticCoherence.NativeDescendantLabelling

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- Relabel original simplicial carriers along a simplicial map,
preserving the full ordinal and each literal monic incidence. -/
def MonicCarrier.mapNat {X Y : SSet.{u}} (F : X ⟶ Y) : MonicCarrier X ⥤ MonicCarrier Y where
  obj a := ⟨F.mapElements.op.obj a.occurrence⟩
  map f := ⟨F.mapElements.op.map f.val,f.property⟩
  map_id _ := Subtype.ext (F.mapElements.op.map_id _)
  map_comp f g := Subtype.ext (F.mapElements.op.map_comp f.val g.val)

noncomputable def monicFlagNerveMap {X Y : SSet.{u}} (F : X ⟶ Y) :
    FirstFlagNerve X ⟶ FirstFlagNerve Y :=
  CategoryTheory.nerveMap (MonicCarrier.mapNat F)

private theorem fatRealizationMap_characteristicAt {X Y : SSet.{u}} (F : X ⟶ Y) (a : SimplexCategory)
    (x : X.obj (op a)) (t : a.toTopObj) :
    fatRealizationMap F (X.fatCharacteristicAt a x t) =
      Y.fatCharacteristicAt a (F.app _ x) t := by
  induction a using SimplexCategory.rec
  rfl

/-- The real first flag subdivision is natural under arbitrary
simplicial maps, including maps identifying literal simplex labels. -/
theorem monicFlagFatHomeomorph_natural {X Y : SSet.{u}} (F : X ⟶ Y)
    (p : SSet.nnToTop.obj (FirstFlagNerve X)) :
    Y.monicFlagFatHomeomorph (SSet.nnToTop.map (monicFlagNerveMap F) p) =
      fatRealizationMap F (X.monicFlagFatHomeomorph p) := by
  obtain ⟨d,G,q,rfl⟩ := (FirstFlagNerve X).exists_characteristic_preimage p
  erw [characteristicMapAt_map]
  erw [Y.monicFlagFatHomeomorph_apply,X.monicFlagFatHomeomorph_apply,
    monicFlagToFat_characteristic,monicFlagToFat_characteristic]
  erw [fatRealizationMap_characteristicAt]
  rfl

/-- Relabel a regular flag without changing its ordinal dimension or
the strict increase of the original carrier dimensions. -/
noncomputable def regularFlagFaceMap {X Y : SSet.{u}} (F : X ⟶ Y) : RegularFlagFace X →o RegularFlagFace Y where
  toFun a := ⟨(MonicCarrier.mapNat (monicFlagNerveMap F)).obj a.val,a.property⟩
  monotone' _ _ le := ⟨(MonicCarrier.mapNat (monicFlagNerveMap F)).map le.some⟩

theorem regularFlagFaceMap_dimension {X Y : SSet.{u}} (F : X ⟶ Y) (a : RegularFlagFace X) :
    (regularFlagFaceMap F a).val.dimension=a.val.dimension := rfl

noncomputable def regularSecondNerveMap {X Y : SSet.{u}} (F : X ⟶ Y) :
    RegularSecondFlagNerve X ⟶ RegularSecondFlagNerve Y :=
  CategoryTheory.nerveMap (regularFlagFaceMap F).toFunctor

end SSet
