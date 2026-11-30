module

public import AutomaticCoherence.GeometricInterpolation
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

/-! Relative equality of the two actual composed path-homotopy squares in
a tetrahedron. No associator coherence law is input: the only hypotheses on
the individual five squares are their typed source and target paths in the
same topological simplex. -/

open scoped unitInterval
open unitInterval

namespace AutomaticCoherence.Geometric

def squareBoundary : Set (I × I) :=
  {z | z.1=0 ∨ z.1=1 ∨ z.2=0 ∨ z.2=1}

theorem square_boundary_agree {X : Type*} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (F G : Path.Homotopy p q) :
    ∀ z ∈ squareBoundary, F.toContinuousMap z = G.toContinuousMap z := by
  rintro ⟨s,t⟩ (hs | hs | ht | ht)
  · change s = 0 at hs
    subst s
    exact (F.apply_zero t).trans (G.apply_zero t).symm
  · change s = 1 at hs
    subst s
    exact (F.apply_one t).trans (G.apply_one t).symm
  · change t = 0 at ht
    subst t
    exact (F.source s).trans (G.source s).symm
  · change t = 1 at ht
    subst t
    exact (F.target s).trans (G.target s).symm

/-- The two routes of the tetrahedron equation, represented as squares in a
single topological simplex, are homotopic relative to all four edges after
postcomposition with any characteristic map. The four triangle tracks and
the reassociation square can be any lifts having the stated boundaries. -/
noncomputable def tetrahedronTrackEquation (n : SimplexCategory)
    {X : Type*} [TopologicalSpace X] (characteristic : C(n.toTopObj, X))
    {a b c d : n.toTopObj}
    (e01 : Path a b) (e02 : Path a c) (e03 : Path a d)
    (e12 : Path b c) (e13 : Path b d) (e23 : Path c d)
    (h012 : Path.Homotopy (e01.trans e12) e02)
    (h023 : Path.Homotopy (e02.trans e23) e03)
    (h123 : Path.Homotopy (e12.trans e23) e13)
    (h013 : Path.Homotopy (e01.trans e13) e03)
    (assoc : Path.Homotopy ((e01.trans e12).trans e23) (e01.trans (e12.trans e23))) :
    let left := (h012.hcomp (Path.Homotopy.refl e23)).trans h023
    let right := (assoc.trans ((Path.Homotopy.refl e01).hcomp h123)).trans h013
    (characteristic.comp left.toContinuousMap).HomotopyRel
      (characteristic.comp right.toContinuousMap) squareBoundary := by
  intro left right
  exact characteristicHomotopyRel n characteristic left.toContinuousMap
    right.toContinuousMap squareBoundary (square_boundary_agree left right)

/-- A chosen triangle track for three side paths in one topological simplex:
linearly interpolate the broken two-edge path to its direct side, fixing
both endpoints. -/
noncomputable def triangleTrack (n : SimplexCategory) {a b c : n.toTopObj}
    (e01 : Path a b) (e02 : Path a c) (e12 : Path b c) :
    Path.Homotopy (e01.trans e12) e02 :=
  simplexHomotopyRel n (e01.trans e12).toContinuousMap e02.toContinuousMap {0,1} (by
    intro t ht
    rcases ht with rfl | rfl
    · exact (e01.trans e12).source.trans e02.source.symm
    · exact (e01.trans e12).target.trans e02.target.symm)

end AutomaticCoherence.Geometric
