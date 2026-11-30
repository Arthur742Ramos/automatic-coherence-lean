module

public import Mathlib
public import AutomaticCoherence.OrderedPrismRelative

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory OrderedPrismMass unitInterval
universe u

private def intoFull (W : SSet.{u}) : W ⟶ (⊤ : W.Subcomplex).toSSet where
  app _ := ↾fun x => ⟨x,trivial⟩
  naturality _ _ _ := rfl

private theorem full_left (W : SSet.{u}) : intoFull W ≫ (⊤ : W.Subcomplex).ι=𝟙 _ := rfl

/-- Specialize the exact ordinary prism to a whole ordered nerve. -/
noncomputable def orderedNerveGeometricPrism (P : Type) [PartialOrder P] :
    C(I × SSet.nnToTop.obj (orderedNerve.{u} P),SSet.nnToTop.obj (orderedNerve.{u} (P×Fin 2))) :=
  (realizePrism (⊤ : (orderedNerve.{u} P).Subcomplex)).comp
    ⟨fun p => (p.1,SSet.nnToTop.map (intoFull (orderedNerve.{u} P)) p.2),
      continuous_fst.prodMk ((SSet.nnToTop.map (intoFull (orderedNerve.{u} P))).hom.continuous.comp continuous_snd)⟩

theorem orderedNerveGeometricPrism_chart {P : Type} [PartialOrder P] {n : Nat}
    (p : (orderedNerve.{u} P).obj (op (mk n))) (x : (mk n).toTopObj) (t : I) :
    orderedNerveGeometricPrism P (t,(orderedNerve.{u} P).characteristicMapAt _ p x) =
      SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd p.down)) (standardPrism.{u} n (t,x)) := by
  change realizePrism (⊤ : (orderedNerve.{u} P).Subcomplex)
    (t,SSet.nnToTop.map (intoFull _) ((orderedNerve.{u} P).characteristicMapAt _ p x))=_
  erw [characteristicMapAt_map,realizePrism_chart]
  rfl

theorem orderedNerveGeometricPrism_end {P : Type} [PartialOrder P] (s : Fin 2)
    (x : SSet.nnToTop.obj (orderedNerve.{u} P)) :
    orderedNerveGeometricPrism P ((if s=0 then 0 else 1),x) =
      SSet.nnToTop.map (OrdinalCarrierData.endpoint s) x := by
  change realizePrism (⊤ : (orderedNerve.{u} P).Subcomplex)
    ((if s=0 then 0 else 1),SSet.nnToTop.map (intoFull _) x)=_
  rw [realizePrism_end]
  have eq : intoFull (orderedNerve.{u} P) ≫ (⊤ : (orderedNerve.{u} P).Subcomplex).ι ≫
    OrdinalCarrierData.endpoint s = OrdinalCarrierData.endpoint s := by
    rw [←Category.assoc,full_left,Category.id_comp]
  have H := congrArg (fun f => SSet.nnToTop.map f x) eq
  simp only [Functor.map_comp] at H ⊢
  exact H

theorem orderedNerveGeometricPrism_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P→o Q) (t : I) (x : SSet.nnToTop.obj (orderedNerve.{u} P)) :
    SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd f)) (orderedNerveGeometricPrism P (t,x)) =
      orderedNerveGeometricPrism Q (t,SSet.nnToTop.map (orderedNerveMap.{u} f) x) := by
  obtain ⟨d,p,z,rfl⟩ := (orderedNerve.{u} P).exists_characteristic_preimage x
  erw [orderedNerveGeometricPrism_chart,characteristicMapAt_map,orderedNerveGeometricPrism_chart]
  have eq : orderedNerveMap.{u} (pairOrd p.down) ≫ orderedNerveMap.{u} (pairOrd f) =
      orderedNerveMap.{u} (pairOrd (f.comp p.down)) := rfl
  have H := congrArg (fun k => SSet.nnToTop.map k (standardPrism.{u} d (t,z))) eq
  simp only [Functor.map_comp] at H
  exact H

end SSet
