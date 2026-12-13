import NaturalCoherence.KZ2
import AutomaticCoherence.EqualDurationUnitalDecoratedTests

/-!
# The negative decorated-route test, made unconditional in `K(ℤ, 2)`

`EqualDuration.Unital.Tests.loop_no_path3` says: a loop `H : Path2 p p` whose realized track class
is not the identity, inserted between formal units, gives a combined decorated route with no
native `Path3` to the purely structural one. Its hypothesis was not known to be satisfiable.

* `KZ2Kan.classOf_realizedPath2_ne`: in `KZ2Kan`, the loop `mkPath2 p p n` with `n ≠ 0` satisfies
  that hypothesis (via the injectivity of the native/geometric class bijection).
* `KZ2Kan.loop_no_path3`: so `Tests.loop_no_path3` applies literally.
* `KZ2Kan.decorated_loop_path3_iff`: more precisely, for the loop carrying `n`, the decorated
  routes are joined by a native `Path3` iff `n = 0`.
-/

open CategoryTheory

namespace NaturalCoherence.KZ2Kan

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrack GeometricTrackClasses EqualDuration.Unital

/-- The loop carrying `n ≠ 0` has a nontrivial realized track class. -/
theorem classOf_realizedPath2_ne {a b : KZ2Kan.Obj} (p : KZ2Kan.PathSpace a b) {n : ℤ}
    (hn : n ≠ 0) : classOf (KZ2Kan.realizedPath2 (mkPath2 p p n)) ≠ 𝟙 _ := by
  intro h
  have h' : KZ2Kan.trackGeomEquiv (VerticalClasses.ofPath2 KZ2Kan (mkPath2 p p n)) =
      KZ2Kan.trackGeomEquiv (VerticalClasses.identity KZ2Kan p) := by
    rw [KanComplex.trackGeomEquiv_apply, KanComplex.trackGeomEquiv_apply,
      KanComplex.geometricLocalImage_repr, KanComplex.geometricLocalImage_identity, h]
  have := congrArg trackVal (KZ2Kan.trackGeomEquiv.injective h')
  rw [VerticalClasses.identity, trackVal_ofPath2, trackVal_ofPath2, val_mkPath2,
    val_reflPath2] at this
  exact hn this

/-- **The negative test of the combined decorated-route classification, unconditionally**:
`Tests.loop_no_path3` applied to the loop carrying `n ≠ 0` in `KZ2Kan`. -/
theorem loop_no_path3 {a b : KZ2Kan.Obj} (p : KZ2Kan.PathSpace a b) {n : ℤ} (hn : n ≠ 0) :
    IsEmpty (KZ2Kan.Path3 (selectedDecorated (Tests.withLoop (mkPath2 p p n)))
      (selectedDecorated (Tests.withoutLoop p))) :=
  Tests.loop_no_path3 _ (classOf_realizedPath2_ne p hn)

/-- For the loop carrying `n`, the decorated routes are joined iff `n = 0`. -/
theorem decorated_loop_path3_iff {a b : KZ2Kan.Obj} (p : KZ2Kan.PathSpace a b) (n : ℤ) :
    Nonempty (KZ2Kan.Path3 (selectedDecorated (Tests.withLoop (mkPath2 p p n)))
      (selectedDecorated (Tests.withoutLoop p))) ↔ n = 0 := by
  rw [Tests.loop_comparison, nonempty_path3_iff, val_mkPath2, val_reflPath2]

end NaturalCoherence.KZ2Kan
