module

public import Mathlib
public import AutomaticCoherence.SingularUnitExactFatFilling
public import AutomaticCoherence.NativeSingularClassEquivalence

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory

/-- The exact four original faces, including both original degenerate
ones, bound an actual continuous fat-realization tetrahedron whenever
the true ordinary singular unit comparison exists. -/
theorem KanComplex.singularUnitRelated_has_fat_tetrahedron (K : KanComplex)
    {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q)
    (h : K.SingularUnitRelated η θ) :
    let S := K.toSimplicialSet
    let X := S.ordinary
    ∃ G : C((SimplexCategory.mk 3).toTopObj,X.fatRealization),
      (∀ t, G (toTopMap (δ (2 : Fin 4)) t)=X.fatCharacteristic ((S.ordinaryDegree 2).symm η.simplex) t) ∧
      (∀ t, G (toTopMap (δ (1 : Fin 4)) t)=X.fatCharacteristic ((S.ordinaryDegree 2).symm θ.simplex) t) ∧
      (∀ t, G (toTopMap (δ (3 : Fin 4)) t)=X.fatCharacteristic ((S.ordinaryDegree 2).symm (K.reflPath2 p).simplex) t) ∧
      (∀ t, G (toTopMap (δ (0 : Fin 4)) t)=
        X.fatCharacteristic ((S.ordinaryDegree 2).symm (K.reflPath2 (K.reflPath b)).simplex) t) := by
  let S := K.toSimplicialSet
  let X := S.ordinary
  obtain ⟨T,h2,h1,h3,h0⟩ := h
  let label : Fin 4 → X.obj (op (SimplexCategory.mk 2)) :=
    ![(S.ordinaryDegree 2).symm (K.reflPath2 (K.reflPath b)).simplex,
      (S.ordinaryDegree 2).symm θ.simplex,(S.ordinaryDegree 2).symm η.simplex,
      (S.ordinaryDegree 2).symm (K.reflPath2 p).simplex]
  have faces (i : Fin 4) : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨G,hG⟩ := X.singularUnit_has_exact_fat_filling T label faces
  exact ⟨G,hG 2,hG 1,hG 3,hG 0⟩

end HigherLambdaModel.Lambda.ExtensionalKan
