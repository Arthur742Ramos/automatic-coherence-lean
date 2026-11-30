module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalAmbientClock

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval GeometricTrack GeometricTrackClasses
open private lineTrack evaluate from EqualDurationUnitalClockTracks
open private castClock cast_clock_eval from EqualDurationUnitalAmbientClock
open private cast_source from EqualDurationReferenceCoherence

noncomputable section
variable {K : KanComplex}

/-- The real clock has a convex relative space of comparisons. -/
private def compareReal {x y : ℝ} {p q : Path x y} (A B : p.Homotopy q) :
    A.toContinuousMap.HomotopyRel B.toContinuousMap trackBoundary := by
  let H : C(I×(I×I),ℝ) :=
    ⟨fun z => (1-(z.1:ℝ))*A z.2+(z.1:ℝ)*B z.2,by fun_prop⟩
  refine ⟨⟨H,?_ ,?_⟩,?_⟩
  · intro z; change (1-0)*A z+0*B z=A z; ring
  · intro z; change (1-1)*A z+1*B z=B z; ring
  · intro t z hz
    obtain ⟨s,u⟩ := z
    change s=0 ∨ s=1 ∨ u=0 ∨ u=1 at hz
    have e : A (s,u)=B (s,u) := by
      rcases hz with rfl|rfl|rfl|rfl
      · exact (A.apply_zero _).trans (B.apply_zero _).symm
      · exact (A.apply_one _).trans (B.apply_one _).symm
      · exact (A.source _).trans (B.source _).symm
      · exact (A.target _).trans (B.target _).symm
    change (1-(t:ℝ))*A (s,u)+(t:ℝ)*B (s,u)=A (s,u)
    rw [←e]
    ring

/-- The exact chosen analytic clock reference stays coherent through
every actual ambient structural route, with zero-duration units and
the empty reference path included. -/
theorem ambient_reference_relation {a b : K.Obj} {T U : Expr K a b} (R : Route T U) :
    relation ((referenceTrack T).trans (ambient R))
      (Path.Homotopy.cast (referenceTrack U) (route_uniform R).symm rfl) := by
  let C := liftClock R
  let A := lineTrack (affineClock (len T)) (clock T)
  let B := lineTrack (affineClock (len T)) (castClock (route_len R) (clock U))
  let G := evaluate T
  have eA (z : I×I) : G (A z)=referenceTrack T z := rfl
  have eC (z : I×I) : G (C.H z)=ambient R z := C.projected z
  have eB (z : I×I) : G (B z)=Path.Homotopy.cast (referenceTrack U) (route_uniform R).symm rfl z := by
    have e : B z=lineTrack (affineClock (len U)) (clock U) z := by
      change (1-(z.1:ℝ))*((len T:ℝ)*(z.2:ℝ))+(z.1:ℝ)*clock U z.2 =
        (1-(z.1:ℝ))*((len U:ℝ)*(z.2:ℝ))+(z.1:ℝ)*clock U z.2
      rw [congrArg (fun n : Nat => (n:ℝ)) (route_len R)]
    change (timed T).eval (B z)=(timed U).eval _
    rw [e,route_timed R]
  let H := compareReal (A.trans C.H) B
  exact ⟨(H.compContinuousMap G).cast (ContinuousMap.ext (trans_eval G A C.H _ _ eA eC))
    (ContinuousMap.ext eB)⟩

theorem ambient_reference_class {a b : K.Obj} {T U : Expr K a b} (R : Route T U) :
    classOf (referenceTrack T) ≫ classOf (ambient R)=
      eqToHom (congrArg PObj (route_uniform R)) ≫ classOf (referenceTrack U) := by
  rw [←classOf_trans,←cast_source (route_uniform R) (referenceTrack U)]
  exact (classOf_eq_iff _ _).mpr (ambient_reference_relation R)

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
