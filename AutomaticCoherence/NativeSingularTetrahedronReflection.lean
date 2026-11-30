module

public import Mathlib
public import AutomaticCoherence.NativeDescendantOriginalTetrahedron
public import AutomaticCoherence.NativeSingularFatTetrahedron
public import AutomaticCoherence.NativeOrdinaryKan

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open SimplexCategory

namespace SSet
universe u

/-- Reflect a genuine singular tetrahedron whose four faces are exact
unit images to one actual unrefined tetrahedron of the original Kan
complex. Degenerate prescribed faces are included literally. -/
theorem singularUnit_reflect_tetrahedron (X : SSet.{u}) [SSet.KanComplex X]
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk 3)))
    (label : Fin 4 → X.obj (op (mk 2)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ fill : X.obj (op (mk 3)), ∀ i, X.map (δ i).op fill=label i := by
  let shell := X.singularUnitBoundaryLift T label faces
  let chart (i : Fin 4) := standardCofaceToBoundary.{u} i ≫ shell
  obtain ⟨G,k,D,geom,_⟩ := X.singularUnit_has_exact_native_grid T label faces
  obtain ⟨F,eq⟩ := NativeDescendantPairs.erasePhysicalTet D geom shell (fun _ => rfl)
  let top := stdBlockLabel.{u} (𝟙 (mk 3))
  refine ⟨F.app _ top,?_⟩
  intro i
  have nat := ConcreteCategory.congr_hom (F.naturality (δ i).op) top
  have fac : (Δ[3] : SSet.{u}).map (δ i).op top=(standardBoundaryFacet i).val := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id (δ i)
  have edge := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op (mk 2))) (standardBoundaryFacet i)
  change F.app _ (standardBoundaryFacet i).val=shell.app _ (standardBoundaryFacet i) at edge
  change F.app _ ((Δ[3] : SSet.{u}).map (δ i).op top)=X.map (δ i).op (F.app _ top) at nat
  rw [←nat,fac,edge]
  exact X.singularUnitBoundaryLift_facet T label faces i

end SSet

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Full endpoint-fixed reflection into the actual original Kan complex.
No local carrier, cell-injectivity, or imposed extra filler data. -/
theorem KanComplex.path3_of_singularUnitRelated (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q)
    (h : K.SingularUnitRelated η θ) : Nonempty (K.Path3 η θ) := by
  let S := K.toSimplicialSet
  let X := S.ordinary
  letI : SSet.KanComplex X := K.ordinary_kan
  let native : Fin 4 → S.Simplex 2 :=
    ![(K.reflPath2 (K.reflPath b)).simplex,θ.simplex,η.simplex,(K.reflPath2 p).simplex]
  let label (i : Fin 4) := (S.ordinaryDegree 2).symm (native i)
  obtain ⟨T,h2,h1,h3,h0⟩ := h
  have faces (i : Fin 4) : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨F,exactFaces⟩ := X.singularUnit_reflect_tetrahedron T label faces
  have nativeFaces (i : Fin 4) : K.face 2 i.val (S.ordinaryDegree 3 F)=native i := by
    change S.face 2 i.val (S.ordinaryDegree 3 F)=native i
    rw [←S.ordinary_face,exactFaces]
    exact (S.ordinaryDegree 2).apply_symm_apply _
  exact ⟨⟨S.ordinaryDegree 3 F,nativeFaces 0,nativeFaces 1,nativeFaces 2,nativeFaces 3⟩⟩

end HigherLambdaModel.Lambda.ExtensionalKan
