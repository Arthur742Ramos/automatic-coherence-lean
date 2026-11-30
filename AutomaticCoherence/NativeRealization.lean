module

public import AutomaticCoherence.OrdinarySimplicialAction
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

/-! Characteristic maps of actual native simplices into their ordinary
Mathlib geometric realization. The proofs identify the faces and
degeneracies after geometric realization, not just at the algebraic level. -/

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan

private noncomputable def ordinaryCharacteristic (X : SSet) (a : SimplexCategory)
    (x : X.obj (op a)) : SimplexCategory.nnToTop.obj a ⟶ SSet.nnToTop.obj X :=
  SSet.nnToTopSimplex.inv.app a ≫ SSet.nnToTop.map (SSet.yonedaEquiv.symm x)

private theorem ordinaryCharacteristic_naturality (X : SSet) {a b : SimplexCategory}
    (f : a ⟶ b) (x : X.obj (op b)) :
    ordinaryCharacteristic X a (X.map f.op x) =
      SimplexCategory.nnToTop.map f ≫ ordinaryCharacteristic X b x := by
  have hy : SSet.yonedaEquiv.symm (X.map f.op x) =
      SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm x :=
    uliftYonedaEquiv_symm_map f.op x
  unfold ordinaryCharacteristic
  rw [hy, Functor.map_comp, ← Category.assoc]
  have hn := SSet.nnToTopSimplex.inv.naturality f
  change SimplexCategory.nnToTop.map f ≫ SSet.nnToTopSimplex.inv.app b =
    SSet.nnToTopSimplex.inv.app a ≫ SSet.nnToTop.map (SSet.stdSimplex.map f) at hn
  rw [← hn, Category.assoc]

/-- The geometric realization of the exact native simplicial set. -/
noncomputable def SimplicialSet.realization (S : SimplicialSet) : TopCat :=
  SSet.nnToTop.obj S.ordinary

/-- The characteristic map of an actual native simplex, viewed geometrically
as a map out of the ordinary topological standard simplex. -/
noncomputable def SimplicialSet.characteristic (S : SimplicialSet) (n : Nat) (x : S.Simplex n) :
    SimplexCategory.nnToTop.obj (SimplexCategory.mk n) ⟶ S.realization :=
  ordinaryCharacteristic S.ordinary (SimplexCategory.mk n) ((S.ordinaryDegree n).symm x)

theorem SimplicialSet.characteristic_face (S : SimplicialSet) (n : Nat)
    (i : Fin (n+2)) (x : S.Simplex (n+1)) :
    S.characteristic n (S.face n i.val x) =
      SimplexCategory.nnToTop.map (SimplexCategory.δ i) ≫ S.characteristic (n+1) x := by
  have h : (S.ordinaryDegree n).symm (S.face n i.val x) =
      S.ordinary.map (SimplexCategory.δ i).op ((S.ordinaryDegree (n+1)).symm x) := by
    apply (S.ordinaryDegree n).injective
    rw [Equiv.apply_symm_apply, S.ordinary_face, Equiv.apply_symm_apply]
  unfold SimplicialSet.characteristic
  rw [h, ordinaryCharacteristic_naturality]

theorem SimplicialSet.characteristic_degen (S : SimplicialSet) (n : Nat)
    (i : Fin (n+1)) (x : S.Simplex n) :
    S.characteristic (n+1) (S.degen n i.val x) =
      SimplexCategory.nnToTop.map (SimplexCategory.σ i) ≫ S.characteristic n x := by
  have h : (S.ordinaryDegree (n+1)).symm (S.degen n i.val x) =
      S.ordinary.map (SimplexCategory.σ i).op ((S.ordinaryDegree n).symm x) := by
    apply (S.ordinaryDegree (n+1)).injective
    rw [Equiv.apply_symm_apply, S.ordinary_degen, Equiv.apply_symm_apply]
  unfold SimplicialSet.characteristic
  rw [h, ordinaryCharacteristic_naturality]

end HigherLambdaModel.Lambda.ExtensionalKan
