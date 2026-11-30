module

public import Mathlib
public import AutomaticCoherence.RealizationUnitRelativeLow
public import AutomaticCoherence.NativeSingularTriangleClassFullness

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet
open SimplexCategory OrdinaryKanMappingPath
universe u

/-- Positive-dimensional geometric approximation input. The output is
one unrefined original simplex and a fixed-entire-boundary homotopy,
not an arbitrary fine grid or a pointwise choice of labels. -/
def HasGeometricRelativeUnitApproximation (X : SSet.{u}) (m : Nat) : Prop :=
  ∀ (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (faces : Fin (m+2) → X.obj (op (mk m))),
    (∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
       (nnSSetTopAdj.unit.app X).app _ (faces i)) →
    ∃ N : X.obj (op (mk (m+1))), (∀ i, X.map (δ i).op N=faces i) ∧
      Nonempty (((SSet.nnToTop.obj X).nnToSSetObjEquiv _ T).HomotopyRel
        (X.characteristicMapAt (mk (m+1)) N) (simplexCoordinateBoundary (m+1)))

/-- Purely native target for the positive-dimensional approximation.
Boundary maps stay the original constant prism in the singular object. -/
def HasOrdinaryRelativeUnitApproximation (X : SSet.{u}) (m : Nat) : Prop :=
  ∀ (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (faces : Fin (m+2) → X.obj (op (mk m))),
    (∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
       (nnSSetTopAdj.unit.app X).app _ (faces i)) →
    ∃ N : X.obj (op (mk (m+1))), (∀ i, X.map (δ i).op N=faces i) ∧
      ∃ F : Δ[m+1]⟶pathObject (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)),
        F≫eval _ 0=singularCharacteristic T ∧
        F≫eval _ 1=singularCharacteristic ((nnSSetTopAdj.unit.app X).app _ N) ∧
        (SSet.boundary.{u} (m+1)).ι≫F=
          (SSet.boundary.{u} (m+1)).ι≫singularCharacteristic T≫constantPath _

/-- All-dimensional transfer only: the geometric approximation itself
must be supplied at this dimension; no assertion that all dimensions
admit it follows by introducing the interface. -/
theorem geometricRelativeUnitApproximation_to_ordinary (X : SSet.{u}) (m : Nat)
    (h : X.HasGeometricRelativeUnitApproximation m) :
    X.HasOrdinaryRelativeUnitApproximation m := by
  intro T label aligned
  obtain ⟨N,face,⟨R⟩⟩ := h T label aligned
  let U := (nnSSetTopAdj.unit.app X).app (op (mk (m+1))) N
  have e : X.characteristicMapAt (mk (m+1)) N=(SSet.nnToTop.obj X).nnToSSetObjEquiv _ U :=
    (X.realizationUnit_characteristic _ N).symm
  exact ⟨N,face,singularOrdinaryHomotopyRel T U (e ▸ R)⟩

theorem relativeUnitApproximation_edges (X : SSet.{u}) [SSet.KanComplex X] :
    X.HasOrdinaryRelativeUnitApproximation 0 :=
  X.geometricRelativeUnitApproximation_to_ordinary 0 X.singularUnit_interval_class_full

theorem relativeUnitApproximation_triangles (X : SSet.{u}) [SSet.KanComplex X] :
    X.HasOrdinaryRelativeUnitApproximation 1 :=
  X.geometricRelativeUnitApproximation_to_ordinary 1 X.singularUnit_triangle_class_full

end SSet
