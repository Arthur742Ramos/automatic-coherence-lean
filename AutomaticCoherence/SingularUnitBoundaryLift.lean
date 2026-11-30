module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.CompactRelativeFatFilling
public import AutomaticCoherence.RealizationUnitFaithfulSimplex

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

private theorem realizationUnit_app_injective (X : SSet.{u}) (a : SimplexCategoryᵒᵖ) :
    Function.Injective ((nnSSetTopAdj.unit.app X).app a) := by
  obtain ⟨n,rfl⟩ : ∃ n, a=op (mk n) := ⟨a.unop.len,(congrArg op (mk_len a.unop)).symm⟩
  intro x y e
  apply X.characteristicMapAt_injective n
  rw [←X.realizationUnit_characteristic,←X.realizationUnit_characteristic,e]

private theorem shellOrdinal_has_missing {m : Nat} {a : SimplexCategoryᵒᵖ}
    (s : (SSet.boundary.{u} (m+1)).toSSet.obj a) :
    ∃ i, ∀ j, (stdSimplex.objEquiv s.val).toOrderHom j≠i := by
  have h := s.property
  change ¬ Function.Surjective (stdSimplex.objEquiv s.val).toOrderHom at h
  unfold Function.Surjective at h
  push_neg at h
  exact h

private theorem shellOrdinal_factor {m : Nat} {a : SimplexCategory}
    (f : a ⟶ mk (m+1)) (i : Fin (m+2))
    (hi : ∀ j, f.toOrderHom j≠i) : ∃ g : a ⟶ mk m, g≫δ i=f := by
  induction a using SimplexCategory.rec
  exact ⟨factor_δ f i,factor_δ_spec f i hi⟩

private theorem singularShellLift_exists (X : SSet.{u}) {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i))
    (a : SimplexCategoryᵒᵖ) (s : (SSet.boundary.{u} (m+1)).toSSet.obj a) :
    ∃ x : X.obj a, (nnSSetTopAdj.unit.app X).app a x =
      (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (stdSimplex.objEquiv s.val).op T := by
  let Y := TopCat.nnToSSet.obj (SSet.nnToTop.obj X)
  let U := nnSSetTopAdj.unit.app X
  obtain ⟨i,hi⟩ := shellOrdinal_has_missing s
  obtain ⟨g,hg⟩ := shellOrdinal_factor (stdSimplex.objEquiv s.val) i hi
  refine ⟨X.map g.op (label i),?_⟩
  have nty : U.app a (X.map g.op (label i)) = Y.map g.op (U.app _ (label i)) :=
    ConcreteCategory.congr_hom (U.naturality g.op) (label i)
  change U.app a (X.map g.op (label i)) = Y.map (stdSimplex.objEquiv s.val).op T
  rw [nty,←faces i,←FunctorToTypes.map_comp_apply,←op_comp,hg]

/-- Restrict the actual singular simplex to its simplicial boundary and
lift through the faithful unit. Naturality, including genuine
degeneracies, follows from injectivity rather than a choice of faces. -/
noncomputable def singularUnitBoundaryLift (X : SSet.{u}) {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    (SSet.boundary.{u} (m+1)).toSSet ⟶ X where
  app a := ↾fun x => (singularShellLift_exists X T label faces a x).choose
  naturality a b f := by
    ext s
    let Y := TopCat.nnToSSet.obj (SSet.nnToTop.obj X)
    let U := nnSSetTopAdj.unit.app X
    let v := (SSet.boundary.{u} (m+1)).toSSet.map f s
    apply X.realizationUnit_app_injective b
    change U.app b (singularShellLift_exists X T label faces b v).choose =
      U.app b (X.map f (singularShellLift_exists X T label faces a s).choose)
    rw [(singularShellLift_exists X T label faces b v).choose_spec]
    have nty : U.app b (X.map f (singularShellLift_exists X T label faces a s).choose) =
      Y.map f (U.app a (singularShellLift_exists X T label faces a s).choose) :=
      ConcreteCategory.congr_hom (U.naturality f) _
    rw [nty,(singularShellLift_exists X T label faces a s).choose_spec,
      ←FunctorToTypes.map_comp_apply]
    rfl

theorem singularUnitBoundaryLift_apply (X : SSet.{u}) {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i))
    {a : SimplexCategoryᵒᵖ} (s : (SSet.boundary.{u} (m+1)).toSSet.obj a) :
    (nnSSetTopAdj.unit.app X).app a ((X.singularUnitBoundaryLift T label faces).app a s) =
      (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (stdSimplex.objEquiv s.val).op T :=
  (singularShellLift_exists X T label faces a s).choose_spec

def standardBoundaryFacet {m : Nat} (i : Fin (m+2)) :
    (SSet.boundary.{u} (m+1)).toSSet.obj (op (mk m)) :=
  ⟨stdBlockLabel (δ i),fun h => by
    obtain ⟨j,hj⟩ := h i
    exact Fin.succAbove_ne i j hj⟩

theorem singularUnitBoundaryLift_facet (X : SSet.{u}) {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) (i : Fin (m+2)) :
    (X.singularUnitBoundaryLift T label faces).app _ (standardBoundaryFacet i) = label i := by
  apply X.realizationUnit_app_injective (op (mk m))
  rw [X.singularUnitBoundaryLift_apply]
  exact faces i

end SSet
