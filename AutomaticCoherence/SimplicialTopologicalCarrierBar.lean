module

public import AutomaticCoherence.SimplicialCarrierFlagLabelling
public import AutomaticCoherence.PointedCarrierContraction
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- A point of the topological bar degree consists of a complete flag
of actual occurrences and a geometric point in its initial simplex.
The topology is the genuine disjoint-union topology in every degree. -/
def CarrierBarPoint (X : SSet.{u}) (n : Nat) :=
  Σ F : ComposableArrows (X.Elementsᵒᵖ) n, (F.obj 0).unop.1.unop.toTopObj

instance (X : SSet.{u}) (n : Nat) : TopologicalSpace (CarrierBarPoint X n) :=
  inferInstanceAs (TopologicalSpace
    (Σ F : ComposableArrows (X.Elementsᵒᵖ) n, (F.obj 0).unop.1.unop.toTopObj))

private def flagArrow {X : SSet.{u}} {n : Nat} (F : ComposableArrows (X.Elementsᵒᵖ) n)
    {i j : Fin (n+1)} (h : i≤j) : (F.obj i).unop.1.unop ⟶ (F.obj j).unop.1.unop :=
  carrierOrdinalMap (F.map (homOfLE h))

private theorem flagArrow_id {X : SSet.{u}} {n : Nat} (F : ComposableArrows (X.Elementsᵒᵖ) n)
    (i : Fin (n+1)) :
    flagArrow F (show i ≤ i from le_rfl) = 𝟙 ((F.obj i).unop.1.unop) := by
  unfold flagArrow
  have he : homOfLE (show i ≤ i from le_rfl) = 𝟙 i := Subsingleton.elim _ _
  rw [he,CategoryTheory.Functor.map_id]
  rfl

private theorem flagArrow_comp {X : SSet.{u}} {n : Nat} (F : ComposableArrows (X.Elementsᵒᵖ) n)
    {i j k : Fin (n+1)} (r : i≤j) (s : j≤k) :
    flagArrow F (r.trans s) = flagArrow F r ≫ flagArrow F s := by
  unfold flagArrow
  rw [show homOfLE (r.trans s) = homOfLE r ≫ homOfLE s by subsingleton,
    Functor.map_comp,carrierOrdinalMap_comp]

private def restrictFlag {X : SSet.{u}} {a b : SimplexCategory} (φ : a ⟶ b)
    (F : ComposableArrows (X.Elementsᵒᵖ) b.len) : ComposableArrows (X.Elementsᵒᵖ) a.len :=
  (SimplexCategory.toCat.map φ) ⋙ F

private theorem restrictFlag_arrow {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (X.Elementsᵒᵖ) b.len)
    {i j : Fin (a.len+1)} (h : i≤j) :
    flagArrow (restrictFlag φ F) h = flagArrow F (φ.toOrderHom.monotone h) := rfl

/-- On restricting a flag, only the old first-to-new-first carrier
map changes the actual initial coordinate. -/
def carrierBarMap {X : SSet.{u}} {a b : SimplexCategory} (φ : a ⟶ b) :
    C(CarrierBarPoint X b.len,CarrierBarPoint X a.len) where
  toFun P :=
    ⟨restrictFlag φ P.1,toTopMap (flagArrow P.1
      (Fin.zero_le (φ.toOrderHom (0 : Fin (a.len+1))))) P.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro F
    let G := restrictFlag φ F
    let d := flagArrow F (Fin.zero_le (φ.toOrderHom (0 : Fin (a.len+1))))
    exact (continuous_sigmaMk (σ := fun Z : ComposableArrows (X.Elementsᵒᵖ) a.len =>
      (Z.obj 0).unop.1.unop.toTopObj) (i:=G)).comp (continuous_toTopMap d)

private theorem carrierBarMap_id {X : SSet.{u}} (a : SimplexCategory)
    (P : CarrierBarPoint X a.len) :
    carrierBarMap (𝟙 a) P = P := by
  rcases P with ⟨F,p⟩
  change (⟨F,toTopMap (flagArrow F (le_rfl : (0 : Fin (a.len+1))≤0)) p⟩ :
    CarrierBarPoint X a.len) = ⟨F,p⟩
  rw [flagArrow_id,toTopMap_id_point]

private theorem carrierBarMap_comp {X : SSet.{u}} {a b c : SimplexCategory}
    (φ : a ⟶ b) (ψ : b ⟶ c) (P : CarrierBarPoint X c.len) :
    carrierBarMap (φ≫ψ) P = carrierBarMap φ (carrierBarMap ψ P) := by
  rcases P with ⟨F,p⟩
  let G := restrictFlag (φ≫ψ) F
  have hp := flagArrow_comp F (Fin.zero_le (ψ.toOrderHom 0))
    (ψ.toOrderHom.monotone (Fin.zero_le (φ.toOrderHom 0)))
  change (⟨G,toTopMap (flagArrow F (Fin.zero_le (ψ.toOrderHom (φ.toOrderHom 0)))) p⟩ :
    CarrierBarPoint X a.len) =
      ⟨G,toTopMap (flagArrow (restrictFlag ψ F) (Fin.zero_le (φ.toOrderHom 0)))
        (toTopMap (flagArrow F (Fin.zero_le (ψ.toOrderHom 0))) p)⟩
  rw [hp,toTopMap_comp_point,restrictFlag_arrow]

/-- Genuine simplicial topological bar, with no discontinuous global
choice of a positive support along varying geometric points. -/
def carrierBar (X : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj a := TopCat.of (CarrierBarPoint X a.unop.len)
  map f := TopCat.ofHom (carrierBarMap f.unop)
  map_id a := TopCat.ext (carrierBarMap_id a.unop)
  map_comp f g := TopCat.ext (carrierBarMap_comp g.unop f.unop)

/-- The ordinary characteristic evaluation is continuous on every bar
degree, agrees along the exact specified face operators, and thus
gives a real augmentation over |X|. -/
noncomputable def carrierBarEvaluation (X : SSet.{u}) (a : SimplexCategoryᵒᵖ) :
    C(CarrierBarPoint X a.unop.len,SSet.nnToTop.obj X) where
  toFun P := X.characteristicMapAt (P.1.obj 0).unop.1.unop (P.1.obj 0).unop.2 P.2
  continuous_toFun := by
    apply continuous_sigma
    intro F
    exact (X.characteristicMapAt _ (F.obj 0).unop.2).continuous

noncomputable def carrierBarAugmentation (X : SSet.{u}) :
    X.carrierBar ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (SSet.nnToTop.obj X) where
  app a := TopCat.ofHom (X.carrierBarEvaluation a)
  naturality {a b} f := by
    apply TopCat.ext
    rintro ⟨F,p⟩
    let j := f.unop.toOrderHom (0 : Fin (b.unop.len+1))
    let h := flagArrow F (Fin.zero_le j)
    have eh : X.map h.op (F.obj j).unop.2=(F.obj 0).unop.2 :=
      carrierOrdinalMap_label (F.map (homOfLE (Fin.zero_le j)))
    change X.characteristicMapAt (F.obj j).unop.1.unop (F.obj j).unop.2 (toTopMap h p) =
      X.characteristicMapAt (F.obj 0).unop.1.unop (F.obj 0).unop.2 p
    rw [←X.characteristicMapAt_naturality h,eh]

end SSet
