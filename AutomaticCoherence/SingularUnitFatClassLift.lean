module

public import Mathlib
public import AutomaticCoherence.CompactRelativeFatTrackLift
public import AutomaticCoherence.SingularUnitExactFatFilling

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open private singularFace_eval from SingularUnitExactFatFilling

/-- An actual singular disk/simplex with exact prescribed unit faces
lifts to the full literal fat realization, keeping its original
ordinary relative homotopy class on the entire boundary. -/
theorem singularUnit_has_exact_fat_track_lift (X : SSet.{u}) {m : Nat}
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk (m+1))))
    (label : Fin (m+2) → X.obj (op (mk m)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ G : C((mk (m+1)).toTopObj,X.fatRealization),
      (∀ (i : Fin (m+2)) (p : (mk m).toTopObj),
        G (toTopMap (δ i) p)=X.fatCharacteristic (label i) p) ∧
      Nonempty (((SSet.nnToTop.obj X).nnToSSetObjEquiv _ T).HomotopyRel
        (X.fatToOrdinary.comp G) (simplexCoordinateBoundary (m+1))) := by
  let L := X.singularUnitBoundaryLift T label faces
  let a := (fatRealizationMap L).comp (standardFatBoundarySection (m+1))
  let f := (SSet.nnToTop.obj X).nnToSSetObjEquiv _ T
  have boundary_eval (i : Fin (m+2)) (p : (mk m).toTopObj) :
      a ⟨toTopMap (δ i) p,⟨i,topFace_omitted i p⟩⟩=X.fatCharacteristic (label i) p := by
    change fatRealizationMap L (standardFatBoundarySection (m+1) ⟨toTopMap (δ i) p,_⟩)=_
    rw [standardFatBoundarySection_facet,fatRealizationMap_chart]
    rw [X.singularUnitBoundaryLift_facet T label faces i]
  have agree (q : simplexCoordinateBoundary (m+1)) : X.fatToOrdinary (a q)=f q.val := by
    rcases q with ⟨q,⟨i,hi⟩⟩
    obtain ⟨p,hp⟩ := topFace_image i q hi
    subst q
    rw [boundary_eval]
    exact (singularFace_eval T (label i) i (faces i) p).symm
  obtain ⟨G,hG,rel⟩ := X.standard_relative_fat_track_lift (m+1) f a agree
  exact ⟨G,fun i p => (hG ⟨toTopMap (δ i) p,⟨i,topFace_omitted i p⟩⟩).trans (boundary_eval i p),rel⟩

end SSet
