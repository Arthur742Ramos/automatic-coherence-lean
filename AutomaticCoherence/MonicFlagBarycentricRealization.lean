module

public import Mathlib
public import AutomaticCoherence.MonicCarrierFatRealization
public import AutomaticCoherence.TopologicalSimplexAffineBlend
public import AutomaticCoherence.SimplicialRealizationContinuousDescent
public import AutomaticCoherence.RealizationCompactSubcomplex

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
open unitInterval
namespace SSet
open SimplexCategory

private def monoTermDim {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n) :=
  (F.obj (Fin.last n)).occurrence.unop.1.unop

private def monoTermLabel {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n) :
    X.obj (op (monoTermDim F)) :=
  (F.obj (Fin.last n)).occurrence.unop.2

private def monoFlagArrow {X : SSet.{u}} {n : Nat} (F : ComposableArrows (MonicCarrier X) n)
    {i j : Fin (n+1)} (h : i≤j) :
    (F.obj i).occurrence.unop.1.unop ⟶ (F.obj j).occurrence.unop.1.unop :=
  carrierOrdinalMap (F.map (homOfLE h)).val

private theorem monoFlagArrow_comp {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n)
    {i j l : Fin (n+1)} (ij : i≤j) (jk : j≤l) :
    monoFlagArrow F (ij.trans jk)=monoFlagArrow F ij≫monoFlagArrow F jk := by
  unfold monoFlagArrow
  have h : homOfLE (ij.trans jk)=homOfLE ij≫homOfLE jk := Subsingleton.elim _ _
  rw [h,Functor.map_comp]
  exact carrierOrdinalMap_comp _ _

private def monoRestrict {X : SSet.{u}} {a b : SimplexCategory} (φ : a ⟶ b)
    (F : ComposableArrows (MonicCarrier X) b.len) : ComposableArrows (MonicCarrier X) a.len :=
  (SimplexCategory.toCat.map φ) ⋙ F

private theorem monoRestrict_arrow {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (MonicCarrier X) b.len)
    {i j : Fin (a.len+1)} (h : i≤j) :
    monoFlagArrow (monoRestrict φ F) h = monoFlagArrow F (φ.toOrderHom.monotone h) := rfl

private def terminalChange {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (MonicCarrier X) b.len) :
    monoTermDim (monoRestrict φ F) ⟶ monoTermDim F :=
  monoFlagArrow F (Fin.le_last (φ.toOrderHom (Fin.last a.len)))

private theorem terminalChange_mono {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (MonicCarrier X) b.len) : Mono (terminalChange φ F) :=
  (F.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last a.len))))).property

private theorem terminalChange_label {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (MonicCarrier X) b.len) :
    X.map (terminalChange φ F).op (monoTermLabel F) = monoTermLabel (monoRestrict φ F) :=
  carrierOrdinalMap_label (F.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last a.len))))).val

/-- Barycentric coordinates of an actual ordered occurrence flag in its
terminal original carrier. Keeps distinct incidence positions even if
multiple faces have identical original labels. -/
noncomputable def monicFlagNestedCoordinates {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) (t : (mk n).toTopObj) :
    (monoTermDim F).toTopObj :=
  affineBlend t (fun i => toTopMap (monoFlagArrow F (Fin.le_last i))
    (standardBarycenter (F.obj i).occurrence.unop.1.unop))

private theorem nestedCoordinates_agree {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (MonicCarrier X) b.len) (t : a.toTopObj) :
    toTopMap (terminalChange φ F) (monicFlagNestedCoordinates (monoRestrict φ F) t) =
      monicFlagNestedCoordinates F (toTopMap φ t) := by
  unfold monicFlagNestedCoordinates
  rw [toTopMap_affineBlend,affineBlend_pushWeights]
  congr 1
  funext i
  rw [←toTopMap_comp_point,monoRestrict_arrow]
  change toTopMap (monoFlagArrow F (φ.toOrderHom.monotone (Fin.le_last i)) ≫
    monoFlagArrow F (Fin.le_last (φ.toOrderHom (Fin.last a.len)))) _ = _
  rw [←monoFlagArrow_comp]
  rfl

/-- Characteristic charts of fat realization with arbitrary ordinal
objects, independently of the indexing notation of the cutoff. -/
noncomputable def fatCharacteristicAt (X : SSet.{u}) (a : SimplexCategory)
    (x : X.obj (op a)) : C(a.toTopObj,X.fatRealization) := by
  induction a using SimplexCategory.rec
  exact X.fatCharacteristic x

theorem fatCharacteristicAt_mono_naturality (X : SSet.{u}) {a b : SimplexCategory}
    (f : a ⟶ b) [Mono f] (x : X.obj (op b)) (p : a.toTopObj) :
    X.fatCharacteristicAt a (X.map f.op x) p =
      X.fatCharacteristicAt b x (toTopMap f p) := by
  induction a using SimplexCategory.rec
  induction b using SimplexCategory.rec
  exact X.fatCharacteristic_mono_naturality f x p

private noncomputable def monicFlagFatCharts (X : SSet.{u}) :
    RealizationChartMap (CategoryTheory.nerve (MonicCarrier X)) X.fatRealization where
  chart a F := ⟨fun t => X.fatCharacteristicAt _ (monoTermLabel F)
    (monicFlagNestedCoordinates F t), (X.fatCharacteristicAt _ (monoTermLabel F)).continuous.comp
      (continuous_affineBlend _)⟩
  agree {a b} φ F t := by
    letI : Mono (terminalChange φ F) := terminalChange_mono φ F
    change X.fatCharacteristicAt _ (monoTermLabel (monoRestrict φ F))
        (monicFlagNestedCoordinates (monoRestrict φ F) t) =
      X.fatCharacteristicAt _ (monoTermLabel F) (monicFlagNestedCoordinates F (toTopMap φ t))
    rw [←terminalChange_label φ F,X.fatCharacteristicAt_mono_naturality,
      nestedCoordinates_agree]

/-- The geometric map from injective occurrence flags into the actual
fat realization. Well-defined along all nerve simplicial operators and
all face-only attachments in the target. This does not yet claim
bijectivity or a continuous inverse. -/
noncomputable def monicFlagToFat (X : SSet.{u}) :
    C(SSet.nnToTop.obj (CategoryTheory.nerve (MonicCarrier X)),X.fatRealization) :=
  (monicFlagFatCharts X).descend

theorem monicFlagToFat_characteristic (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) (t : (mk n).toTopObj) :
    X.monicFlagToFat ((CategoryTheory.nerve (MonicCarrier X)).characteristicMapAt (mk n) F t) =
      X.fatCharacteristicAt _ (monoTermLabel F) (monicFlagNestedCoordinates F t) :=
  (monicFlagFatCharts X).descend_characteristic _ _ _

end SSet
