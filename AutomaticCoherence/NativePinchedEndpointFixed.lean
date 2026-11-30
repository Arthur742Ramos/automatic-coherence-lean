module

public import Mathlib
public import AutomaticCoherence.OrdinaryNativeIso

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan
namespace NativeSimplicialMap
variable {S T W : SimplicialSet}

theorem extDegree (p q : NativeSimplicialMap S T) (h : ∀ n x, p.simplex n x=q.simplex n x) : p=q := by
  cases p; cases q
  have k := funext fun n => funext (h n)
  cases k; rfl

def pinchedFixed (p : NativeSimplicialMap S T) (a b : S.Obj) (c d : T.Obj)
    (ea : p.simplex 0 a=c) (eb : p.simplex 0 b=d) :
    NativeSimplicialMap (Pinched.simplicial S a b) (Pinched.simplicial T c d) := by
  subst c; subst d
  exact p.pinched a b

theorem pinchedFixed_val (p : NativeSimplicialMap S T) (a b : S.Obj) (c d : T.Obj)
    (ea : p.simplex 0 a=c) (eb : p.simplex 0 b=d) (n : Nat) (x : Pinched.Cell S a b n) :
    ((p.pinchedFixed a b c d ea eb).simplex n x).val=p.simplex (n+1) x.val := by
  subst c; subst d; rfl

theorem pinchedFixed_lifts (p : NativeSimplicialMap S T) (M : NativeBoundary.Lifts p)
    (a b : S.Obj) (c d : T.Obj) (ea : p.simplex 0 a=c) (eb : p.simplex 0 b=d) :
    NativeBoundary.Lifts (p.pinchedFixed a b c d ea eb) := by
  subst c; subst d
  exact NativeBoundary.pinched_lifts p M a b

theorem pinchedFixed_comp (p : NativeSimplicialMap S T) (q : NativeSimplicialMap T W)
    (a b : S.Obj) (c d : T.Obj) (e f : W.Obj) (ha : p.simplex 0 a=c) (hb : p.simplex 0 b=d)
    (hc : q.simplex 0 c=e) (hd : q.simplex 0 d=f) :
    (q.pinchedFixed c d e f hc hd).comp (p.pinchedFixed a b c d ha hb)=
    (q.comp p).pinchedFixed a b e f
      ((congrArg (q.simplex 0) ha).trans hc) ((congrArg (q.simplex 0) hb).trans hd) := by
  apply extDegree; intro n x; apply Subtype.ext
  change ((q.pinchedFixed c d e f hc hd).simplex n ((p.pinchedFixed a b c d ha hb).simplex n x)).val=_
  erw [pinchedFixed_val,pinchedFixed_val,pinchedFixed_val]
  rfl

theorem pinchedFixed_id (S : SimplicialSet) (a b : S.Obj) :
    (id S).pinchedFixed a b a b rfl rfl = id _ := pinched_id S a b

end NativeSimplicialMap

@[simp] theorem ordinaryNativeMap_comp {X Y Z : SSet.{0}} (f : X⟶Y) (g : Y⟶Z) :
    ordinaryNativeMap (f≫g)=(ordinaryNativeMap g).comp (ordinaryNativeMap f) := by
  apply NativeSimplicialMap.extDegree; intros; rfl

@[simp] theorem ordinaryNativeMap_id (X : SSet.{0}) :
    ordinaryNativeMap (𝟙 X)=NativeSimplicialMap.id _ := by
  apply NativeSimplicialMap.extDegree; intros; rfl

end HigherLambdaModel.Lambda.ExtensionalKan
