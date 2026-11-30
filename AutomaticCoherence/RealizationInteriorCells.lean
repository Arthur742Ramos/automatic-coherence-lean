module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.RealizationCanonicalNormalization

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet
open SimplexCategory

noncomputable def normalizedRealizationCocone (X : SSet.{u}) :
    Cocone (Presheaf.functorToRepresentables.{u} X ⋙ SSet.nnToTop ⋙ forget TopCat.{u}) where
  pt := InteriorCellPoint X
  ι := {
    app := fun j => ↾fun y => X.normalizeRealizationPair j.unop.2
      ((SSet.nnToTopSimplex.hom.app j.unop.1.unop) y).down
    naturality := by
      intro j k f
      ext y
      let g : j.unop.1.unop ⟶ k.unop.1.unop := f.unop.hom.unop
      have hC : X.map g.op k.unop.2 = j.unop.2 := f.unop.map_val
      have hc := SSet.nnToTopSimplex.hom.naturality g
      change (SSet.nnToTop.map (SSet.stdSimplex.map g)) ≫
        SSet.nnToTopSimplex.hom.app k.unop.1.unop =
        SSet.nnToTopSimplex.hom.app j.unop.1.unop ≫ SimplexCategory.nnToTop.map g at hc
      have hpoint := congrArg (fun f : (SSet.stdSimplex ⋙ SSet.nnToTop).obj j.unop.1.unop ⟶
        SimplexCategory.nnToTop.obj k.unop.1.unop => f y) hc
      change X.normalizeRealizationPair k.unop.2
        ((SSet.nnToTopSimplex.hom.app k.unop.1.unop)
          ((SSet.nnToTop.map (SSet.stdSimplex.map g)) y)).down =
        X.normalizeRealizationPair j.unop.2 ((SSet.nnToTopSimplex.hom.app j.unop.1.unop) y).down
      change (SSet.nnToTopSimplex.hom.app k.unop.1.unop) ((SSet.nnToTop.map (SSet.stdSimplex.map g)) y) =
        (SimplexCategory.nnToTop.map g) ((SSet.nnToTopSimplex.hom.app j.unop.1.unop) y) at hpoint
      rw [hpoint,←hC]
      exact (X.normalizeRealizationPair_naturality g k.unop.2 _).symm
  }

noncomputable def realizationCoconeIsColimit (X : SSet.{u}) :
    IsColimit (((forget TopCat.{u}).mapCocone)
      (SSet.nnToTop.mapCocone (Presheaf.coconeOfRepresentable.{u} X))) := by
  letI : SSet.nnToTop.{u}.IsLeftAdjoint := nnSSetTopAdj.isLeftAdjoint
  exact isColimitOfPreserves _ (isColimitOfPreserves _ (Presheaf.colimitOfRepresentable.{u} X))

/-- The underlying realized point determines its actual normalized
barycentric support, obtained by descent from the realization colimit. -/
noncomputable def interiorRepresentative (X : SSet.{u}) :
    (SSet.nnToTop.obj X) → InteriorCellPoint X :=
  fun p => (realizationCoconeIsColimit X).desc (normalizedRealizationCocone X) p

theorem interiorRepresentative_characteristic (X : SSet.{u}) {a : SimplexCategory}
    (x : X.obj (op a)) (p : a.toTopObj) :
    X.interiorRepresentative (X.characteristicMapAt a x p) = X.normalizeRealizationPair x p := by
  let j := op (X.elementsMk (op a) x)
  let y := (SSet.nnToTopSimplex.inv.app a) (ULift.up p)
  have hh := (realizationCoconeIsColimit X).fac (normalizedRealizationCocone X) j
  have e := ConcreteCategory.congr_hom hh y
  change X.interiorRepresentative (X.characteristicMapAt a x p) =
    X.normalizeRealizationPair x ((SSet.nnToTopSimplex.hom.app a) y).down at e
  have hy : (SSet.nnToTopSimplex.hom.app a) y = ULift.up p := by
    change (SSet.nnToTopSimplex.inv.app a ≫ SSet.nnToTopSimplex.hom.app a) (ULift.up p) = ULift.up p
    rw [SSet.nnToTopSimplex.inv_hom_id_app]
    rfl
  rw [hy] at e
  exact e

/-- Evaluating an actual interior representative and reducing it returns
that exact cell label and coordinate vector. -/
theorem interiorRepresentative_of_positive_nondegenerate (X : SSet.{u}) {n : Nat}
    (x : X.nonDegenerate n) (p : (mk n).toTopObj) (pos : ∀ i : Fin (n+1), 0<p.val i) :
    X.interiorRepresentative (X.characteristicMapAt _ x.val p) = ⟨n,x,⟨p,pos⟩⟩ := by
  rw [interiorRepresentative_characteristic]
  rw [X.normalizeRealizationPair_of_positive_face x.val p (𝟙 (mk n)) p pos (toTopMap_id_point _ _)]
  have e : X.map (𝟙 (mk n)).op x.val = x.val := by rw [op_id,FunctorToTypes.map_id_apply]
  rw [e,X.reducePositive_of_decomposition x.val p pos (𝟙 (mk n)) x e.symm]
  apply congrArg (Sigma.mk (β:=fun k => X.nonDegenerate k × {z : (mk k).toTopObj // ∀ j : Fin (k+1), 0<z.val j}) n)
  apply Prod.ext
  · rfl
  · exact Subtype.ext (toTopMap_id_point _ _)

/-- Realization points have unique nondegenerate interior representatives:
the characteristic evaluation from the disjoint sum of all genuine cells
is an actual bijection. This is a set-level equivalence, not a claim
that the disjoint sum has the topology of the realization. -/
noncomputable def interiorCellEquiv (X : SSet.{u}) :
    InteriorCellPoint X ≃ (SSet.nnToTop.obj X) where
  toFun r := X.characteristicMapAt (mk r.1) r.2.1.val r.2.2.val
  invFun := X.interiorRepresentative
  left_inv := by rintro ⟨n,x,p⟩; exact X.interiorRepresentative_of_positive_nondegenerate x p.val p.property
  right_inv := by
    intro z
    obtain ⟨n,x,p,e,hp⟩ := X.exists_positive_nondegenerate_characteristic_preimage z
    rw [←e,X.interiorRepresentative_of_positive_nondegenerate x p hp]

end SSet
