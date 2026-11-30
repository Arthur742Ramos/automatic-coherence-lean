module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.FullVertexNeighborhoodCoordinates
public import AutomaticCoherence.SimplicialRealizationContinuousDescent

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet
open SimplexCategory

/-- The genuine original vertex at position i of a general labelled
simplicial cell, even when different positions share the same vertex. -/
def originalVertexAt {X : SSet.{u}} {a : SimplexCategory} (x : X.obj (op a))
    (i : Fin (a.len+1)) : X.obj (op (mk 0)) :=
  X.map (SimplexCategory.const (mk 0) a i).op x

theorem originalVertexAt_naturality {X : SSet.{u}} {a b : SimplexCategory}
    (f : a ⟶ b) (x : X.obj (op b)) (i : Fin (a.len+1)) :
    originalVertexAt (X.map f.op x) i = originalVertexAt x (f.toOrderHom i) := by
  unfold originalVertexAt
  rw [←FunctorToTypes.map_comp_apply,←op_comp,SimplexCategory.const_comp]

private noncomputable def realizationBadMassCharts (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) : RealizationChartMap X NNReal where
  chart a x := ⟨fun p => vertexBadMass p (bad ∘ originalVertexAt x),continuous_vertexBadMass _⟩
  agree {a b} f x p := by
    change vertexBadMass p (bad ∘ originalVertexAt (X.map f.op x)) =
      vertexBadMass (toTopMap f p) (bad ∘ originalVertexAt x)
    rw [vertexBadMass_pushforward]
    congr 1
    funext i
    simp only [Function.comp_apply,originalVertexAt_naturality]

/-- The total barycentric weight on bad vertices descends as a genuinely
continuous function on the actual ordinary realization. -/
noncomputable def realizationBadMass (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) : C(SSet.nnToTop.obj X,NNReal) :=
  (realizationBadMassCharts X bad).descend

theorem realizationBadMass_chart (X : SSet.{u}) (bad : X.obj (op (mk 0)) → Bool)
    {a : SimplexCategory} (x : X.obj (op a)) (p : a.toTopObj) :
    X.realizationBadMass bad (X.characteristicMapAt a x p) =
    vertexBadMass p (bad ∘ originalVertexAt x) :=
  (realizationBadMassCharts X bad).descend_characteristic _ _ _

private noncomputable def realizationVertexMoveChart (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) (a : SimplexCategory) (x : X.obj (op a)) :
    C(unitInterval × a.toTopObj,SSet.nnToTop.obj X) :=
  (X.characteristicMapAt a x).comp
    ⟨fun z => vertexNeighborhoodMove z.1 z.2 (bad ∘ originalVertexAt x),
      continuous_vertexNeighborhoodMove _⟩

private noncomputable def realizationVertexMoveCharts (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) :
    RealizationChartMap X C(unitInterval,SSet.nnToTop.obj X) where
  chart a x := ((realizationVertexMoveChart X bad a x).comp ⟨Prod.swap,continuous_swap⟩).curry
  agree {a b} f x p := by
    ext t
    change X.characteristicMapAt a (X.map f.op x)
      (vertexNeighborhoodMove t p (bad ∘ originalVertexAt (X.map f.op x))) =
      X.characteristicMapAt b x
        (vertexNeighborhoodMove t (toTopMap f p) (bad ∘ originalVertexAt x))
    rw [X.characteristicMapAt_naturality,←vertexNeighborhoodMove_pushforward]
    have e : bad ∘ originalVertexAt (X.map f.op x) =
        (bad ∘ originalVertexAt x) ∘ f.toOrderHom := by
      funext i
      simp only [Function.comp_apply,originalVertexAt_naturality]
    rw [e]

/-- The neighborhood movement descends on the product with time, with
exact chart agreement even at degeneracies and changing support. -/
noncomputable def realizationVertexNeighborhoodMove (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) :
    C(unitInterval × (SSet.nnToTop.obj X),SSet.nnToTop.obj X) :=
  (realizationVertexMoveCharts X bad).descend.uncurry.comp ⟨Prod.swap,continuous_swap⟩

theorem realizationVertexNeighborhoodMove_chart (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) {a : SimplexCategory}
    (x : X.obj (op a)) (p : a.toTopObj) (t : unitInterval) :
    X.realizationVertexNeighborhoodMove bad (t,X.characteristicMapAt a x p) =
      X.characteristicMapAt a x (vertexNeighborhoodMove t p (bad ∘ originalVertexAt x)) := by
  have e := (realizationVertexMoveCharts X bad).descend_characteristic a x p
  exact congrArg (fun h : C(unitInterval,SSet.nnToTop.obj X) => h t) e

theorem realizationVertexNeighborhoodMove_zero (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) (z : SSet.nnToTop.obj X) :
    X.realizationVertexNeighborhoodMove bad (0,z)=z := by
  obtain ⟨n,x,p,rfl,hp⟩ := X.exists_positive_nondegenerate_characteristic_preimage z
  rw [realizationVertexNeighborhoodMove_chart,vertexNeighborhoodMove_zero]

theorem realizationVertexNeighborhoodMove_fixed (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) (t : unitInterval) (z : SSet.nnToTop.obj X)
    (h : X.realizationBadMass bad z=0) :
    X.realizationVertexNeighborhoodMove bad (t,z)=z := by
  obtain ⟨n,x,p,rfl,hp⟩ := X.exists_positive_nondegenerate_characteristic_preimage z
  rw [realizationBadMass_chart] at h
  rw [realizationVertexNeighborhoodMove_chart,vertexNeighborhoodMove_fixed _ _ _ h]

theorem realizationVertexNeighborhoodMove_end (X : SSet.{u})
    (bad : X.obj (op (mk 0)) → Bool) (z : SSet.nnToTop.obj X)
    (h : X.realizationBadMass bad z < (1/2 : NNReal)) :
    X.realizationBadMass bad (X.realizationVertexNeighborhoodMove bad (1,z))=0 := by
  obtain ⟨n,x,p,rfl,hp⟩ := X.exists_positive_nondegenerate_characteristic_preimage z
  rw [realizationBadMass_chart] at h
  rw [realizationVertexNeighborhoodMove_chart,realizationBadMass_chart]
  exact vertexNeighborhoodMove_end _ _ h

end SSet
