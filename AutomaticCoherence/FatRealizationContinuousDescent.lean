module

public import Mathlib
public import AutomaticCoherence.NativeSkeletonSimplicialPushout

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- Exact gluing on all original fat characteristic charts, retaining
the full ordinal positions of degeneracies. Only monic agreements are
needed, as prescribed by the face-only quotient itself. -/
structure FatRealizationChartMap (X : SSet.{u}) (T : Type*) [TopologicalSpace T] where
  chart : ∀ n : Nat, X.obj (op (SimplexCategory.mk n)) → C((SimplexCategory.mk n).toTopObj,T)
  agree : ∀ {m n : Nat} (f : mk m ⟶ mk n) [Mono f]
    (x : X.obj (op (SimplexCategory.mk n))) (q : (SimplexCategory.mk m).toTopObj),
    chart m (X.map f.op x) q=chart n x (toTopMap f q)

namespace FatRealizationChartMap
variable {X : SSet.{u}} {T : Type*} [TopologicalSpace T] (B : FatRealizationChartMap X T)

noncomputable def descend : C(X.fatRealization,T) := by
  let f : FatPrepoint X→T := fun p => B.chart p.1.1 p.1.2 p.2
  have rel (a b : FatPrepoint X) (h : FatRel X a b) : f a=f b := by
    cases h with
    | @glue m n g mono x q =>
      letI : Mono g := mono
      exact B.agree g x q
  have hc : Continuous f := by
    apply continuous_sigma
    rintro ⟨n,x⟩
    exact (B.chart n x).continuous
  exact ⟨Quot.lift f rel,continuous_quot_lift rel hc⟩

theorem descend_chart {n : Nat} (x : X.obj (op (SimplexCategory.mk n))) (q : (SimplexCategory.mk n).toTopObj) :
    B.descend (X.fatCharacteristic x q)=B.chart n x q := rfl

theorem continuousMap_ext {F G : C(X.fatRealization,T)}
    (h : ∀ (n : Nat) (x : X.obj (op (SimplexCategory.mk n))) (q : (SimplexCategory.mk n).toTopObj),
      F (X.fatCharacteristic x q)=G (X.fatCharacteristic x q)) : F=G := by
  apply ContinuousMap.ext
  intro y
  refine Quot.inductionOn y ?_
  rintro ⟨⟨n,x⟩,q⟩
  exact h n x q

end FatRealizationChartMap
end SSet
