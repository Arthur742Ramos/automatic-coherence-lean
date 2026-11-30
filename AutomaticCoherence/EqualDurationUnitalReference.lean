module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalClock

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval

noncomputable section
variable {K : KanComplex}

/-- Syntax leaves carry actual native edges; the formal unit is a
separate constructor and contributes no time. -/
inductive Expr (K : KanComplex) : K.Obj → K.Obj → Type
  | unit {a} : Expr K a a
  | leaf {a b} : K.PathSpace a b → Expr K a b
  | node {a b c} : Expr K a b → Expr K b c → Expr K a c

def len : ∀ {a b : K.Obj}, Expr K a b → Nat
  | _,_,.unit => 0
  | _,_,.leaf _ => 1
  | _,_,.node L R => len L+len R

noncomputable def path : ∀ {a b : K.Obj}, Expr K a b → Path (K.realizedVertex a) (K.realizedVertex b)
  | _,_,.unit => Path.refl _
  | _,_,.leaf p => K.realizedEdge p
  | _,_,.node L R => (path L).trans (path R)

noncomputable def timed : ∀ {a b : K.Obj} (T : Expr K a b),
    TimedPath (len T) (K.realizedVertex a) (K.realizedVertex b)
  | _,_,.unit => TimedPath.point _
  | _,_,.leaf p => TimedPath.unit (K.realizedEdge p)
  | _,_,.node L R => TimedPath.appendAny (timed L) (timed R)

noncomputable def uniform {a b : K.Obj} (T : Expr K a b) :
    Path (K.realizedVertex a) (K.realizedVertex b) := (timed T).normalized

inductive Route : ∀ {a b : K.Obj}, Expr K a b → Expr K a b → Type
  | id {a b} (T : Expr K a b) : Route T T
  | trans {a b} {T U V : Expr K a b} : Route T U → Route U V → Route T V
  | symm {a b} {T U : Expr K a b} : Route T U → Route U T
  | assoc {a b c d} (L : Expr K a b) (M : Expr K b c) (N : Expr K c d) :
      Route (.node (.node L M) N) (.node L (.node M N))
  | left {a b c} {L L' : Expr K a b} : Route L L' → (R : Expr K b c) → Route (.node L R) (.node L' R)
  | right {a b c} (L : Expr K a b) {R R' : Expr K b c} : Route R R' → Route (.node L R) (.node L R')
  | unitL {a b} (T : Expr K a b) : Route (.node .unit T) T
  | unitR {a b} (T : Expr K a b) : Route (.node T .unit) T

theorem route_len {a b : K.Obj} {T U : Expr K a b} (R : Route T U) : len T=len U := by
  induction R with
  | id => rfl
  | assoc => exact Nat.add_assoc _ _ _
  | left _ r ih => exact congrArg (·+len r) ih
  | right l _ ih => exact congrArg (len l+·) ih
  | symm _ ih => exact ih.symm
  | trans _ _ ihj ihk => exact ihj.trans ihk
  | unitL T => exact Nat.zero_add (len T)
  | unitR T => exact Nat.add_zero (len T)

theorem route_timed {a b : K.Obj} {T U : Expr K a b} (R : Route T U) (t : ℝ) :
    (timed T).eval t=(timed U).eval t := by
  induction R generalizing t with
  | id => rfl
  | assoc l m r => exact TimedPath.appendAny_assoc_eval (timed l) (timed m) (timed r) t
  | left j r ih =>
    simp only [timed]
    erw [TimedPath.appendAny_eval,TimedPath.appendAny_eval]
    simp only [route_len j,ih t]
  | right l j ih =>
    simp only [timed]
    erw [TimedPath.appendAny_eval,TimedPath.appendAny_eval]
    simp only [ih]
  | symm _ ih => exact (ih t).symm
  | trans _ _ ihj ihk => exact (ihj t).trans (ihk t)
  | unitL T => exact TimedPath.left_point_eval (timed T) t
  | unitR T => exact TimedPath.right_point_eval (timed T) t

/-- The common equal-duration path is unchanged under genuine formal
unit insertion/removal as well as reassociation, including when the
word has no leaves. These are strict equalities of continuous paths. -/
theorem route_uniform {a b : K.Obj} {T U : Expr K a b} (R : Route T U) : uniform T=uniform U := by
  apply Path.ext
  funext t
  change (timed T).eval ((len T:ℝ)*(t:ℝ))=(timed U).eval ((len U:ℝ)*(t:ℝ))
  rw [route_timed R,route_len R]

theorem unit_uniform {a : K.Obj} : uniform (Expr.unit (K:=K) (a:=a))=Path.refl _ := by
  apply Path.ext
  rfl

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
