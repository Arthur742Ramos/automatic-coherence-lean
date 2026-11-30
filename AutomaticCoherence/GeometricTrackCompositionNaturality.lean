module

public import Mathlib
public import AutomaticCoherence.NativeFundamentalRealizationFunctor

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
open unitInterval
universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))

/-- The actual vertical pasting uses precisely the same time
parameters before and after a continuous change of target. -/
theorem trans_eval {a b : X} {a' b' : Y}
    {p q r : Path a b} {P Q R : Path a' b'} (H : p.Homotopy q) (J : q.Homotopy r)
    (H' : P.Homotopy Q) (J' : Q.Homotopy R)
    (h : ∀ z, f (H z)=H' z) (j : ∀ z, f (J z)=J' z) (z : I×I) :
    f ((H.trans J) z)=(H'.trans J') z := by
  rw [Path.Homotopy.trans_apply,Path.Homotopy.trans_apply]
  split_ifs
  · exact h _
  · exact j _

/-- The actual horizontal pasting uses precisely the same subdivided
spatial parameter on both sides of this equality. -/
theorem hcomp_eval {a b c : X} {a' b' c' : Y}
    {p q : Path a b} {r s : Path b c}
    {P Q : Path a' b'} {R S : Path b' c'} (H : p.Homotopy q) (J : r.Homotopy s)
    (H' : P.Homotopy Q) (J' : R.Homotopy S)
    (h : ∀ z, f (H z)=H' z) (j : ∀ z, f (J z)=J' z) (z : I×I) :
    f ((H.hcomp J) z)=(H'.hcomp J') z := by
  rw [Path.Homotopy.hcomp_apply,Path.Homotopy.hcomp_apply]
  split_ifs
  · exact h _
  · exact j _

theorem path_trans_eval {a b c : X} {a' b' c' : Y}
    (p : Path a b) (q : Path b c) (P : Path a' b') (Q : Path b' c')
    (hp : ∀ t, f (p t)=P t) (hq : ∀ t, f (q t)=Q t) (t : I) :
    f ((p.trans q) t)=(P.trans Q) t := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The literal ambient associator is the standard Mathlib
reparametrization; no arbitrary reassociation track is substituted. -/
theorem associator_eval {a b c d : X} {a' b' c' d' : Y}
    (p : Path a b) (q : Path b c) (r : Path c d)
    (P : Path a' b') (Q : Path b' c') (R : Path c' d')
    (hp : ∀ t, f (p t)=P t) (hq : ∀ t, f (q t)=Q t) (hr : ∀ t, f (r t)=R t)
    (t : I×I) :
    f ((Path.Homotopy.transAssoc p q r) t)=Path.Homotopy.transAssoc P Q R t := by
  unfold Path.Homotopy.transAssoc Path.Homotopy.reparam
  exact path_trans_eval f p (q.trans r) P (Q.trans R) hp (path_trans_eval f q r Q R hq hr) _

end HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrack
