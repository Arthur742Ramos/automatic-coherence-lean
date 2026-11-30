module

public import AutomaticCoherence.HigherLambdaModel.Lambda.PinchedNaturality
public import Mathlib

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Exact native face data for a positive-dimensional standard boundary. -/
structure NativeBoundary (S : SimplicialSet) (n : Nat) where
  facet : Fin (n+2) → S.Simplex n
  compatible : match n with
    | 0 => True
    | m+1 => ∀ i j : Fin (m+3), i<j →
      S.face m i.val (facet j) = S.face m (j.val-1) (facet i)

namespace NativeBoundary
variable {S T : SimplicialSet}

def Matches {n : Nat} (B : NativeBoundary S n) (x : S.Simplex (n+1)) : Prop :=
  ∀ i : Fin (n+2), S.face n i.val x=B.facet i

/-- Positive-boundary lifts, together with the actual empty-boundary
lift at degree zero, for the specified native map. -/
structure Lifts (p : NativeSimplicialMap S T) : Prop where
  vertex : Function.Surjective (p.simplex 0)
  simplex : ∀ (n : Nat) (B : NativeBoundary S n) (y : T.Simplex (n+1)),
    (∀ i : Fin (n+2), p.simplex n (B.facet i)=T.face n i.val y) →
    ∃ x : S.Simplex (n+1), B.Matches x ∧ p.simplex (n+1) x=y

/-- The ordinary boundary of a would-be pinched vertex consists of
the named target and source, in that exact order. -/
def pinchedVertexBoundary (S : SimplicialSet) (a b : S.Obj) : NativeBoundary S 0 where
  facet := Fin.cases b (fun _ => a)
  compatible := True.intro

theorem lift_pinched_vertex (p : NativeSimplicialMap S T) (hp : Lifts p) (a b : S.Obj)
    (y : Pinched.Cell T (p.simplex 0 a) (p.simplex 0 b) 0) :
    ∃ x : Pinched.Cell S a b 0, (p.pinched a b).simplex 0 x=y := by
  let B := pinchedVertexBoundary S a b
  have aligned (i : Fin 2) : p.simplex 0 (B.facet i)=T.face 0 i.val y.val := by
    fin_cases i
    · exact y.property.2.symm
    · exact y.property.1.symm
  obtain ⟨x,hx,px⟩ := hp.simplex 0 B y.val aligned
  let q : Pinched.Cell S a b 0 := ⟨x,hx 1,hx 0⟩
  exact ⟨q,Subtype.ext px⟩

/-- Add the constant target face zero and shift every given pinched
boundary face. All ordinary compatibility equations are literal. -/
def liftPinchedBoundary (S : SimplicialSet) (a b : S.Obj) {n : Nat}
    (B : NativeBoundary (Pinched.simplicial S a b) n) : NativeBoundary S (n+1) where
  facet := Fin.cases (Pinched.constant S b (n+1)) (fun j => (B.facet j).val)
  compatible := by
    intro i j h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact False.elim (lt_irrefl _ h)
      · intro _
        change S.face n 0 (B.facet j).val = S.face n (j.val+1-1) (Pinched.constant S b (n+1))
        rw [(B.facet j).property.2,Pinched.face_constant S b n _ (by have := j.isLt; omega)]
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact False.elim (Fin.not_lt_zero _ h)
      · intro h
        cases n with
        | zero =>
          have e : i.val+1<j.val+1 := h
          have il := i.isLt
          have jl := j.isLt
          have hi : i=0 := Fin.ext (by change i.val=0; omega)
          have hj : j=1 := Fin.ext (by change j.val=1; omega)
          subst i
          subst j
          have e := (B.facet (0 : Fin 2)).property.1.trans (B.facet (1 : Fin 2)).property.1.symm
          exact e.symm
        | succ n =>
          have h' : i<j := Fin.succ_lt_succ_iff.mp h
          have e := congrArg Subtype.val (B.compatible i j h')
          change (Pinched.face S a b n i.val (B.facet j)).val =
            (Pinched.face S a b n (j.val-1) (B.facet i)).val at e
          erw [Pinched.face_val _ _ _ _ _ _ (by have := i.isLt; omega),
            Pinched.face_val _ _ _ _ _ _ (by have := j.isLt; omega)] at e
          change S.face (n+1) (i.val+1) (B.facet j).val =
            S.face (n+1) (j.val+1-1) (B.facet i).val
          rw [show j.val+1-1=j.val-1+1 by have : i.val<j.val := h'; omega]
          exact e

theorem lift_pinched_boundary (p : NativeSimplicialMap S T) (hp : Lifts p) (a b : S.Obj)
    (n : Nat) (B : NativeBoundary (Pinched.simplicial S a b) n)
    (y : Pinched.Cell T (p.simplex 0 a) (p.simplex 0 b) (n+1))
    (align : ∀ i : Fin (n+2), (p.pinched a b).simplex n (B.facet i)=
      (Pinched.simplicial T (p.simplex 0 a) (p.simplex 0 b)).face n i.val y) :
    ∃ x : Pinched.Cell S a b (n+1), B.Matches x ∧ (p.pinched a b).simplex (n+1) x=y := by
  let E := liftPinchedBoundary S a b B
  have aligned (i : Fin (n+3)) : p.simplex (n+1) (E.facet i)=T.face (n+1) i.val y.val := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change p.simplex (n+1) (Pinched.constant S b (n+1))=T.face (n+1) 0 y.val
      rw [p.constant_natural,y.property.2]
    · have e := congrArg Subtype.val (align j)
      change p.simplex (n+1) (B.facet j).val =
        (Pinched.face T _ _ n j.val y).val at e
      erw [Pinched.face_val _ _ _ _ _ _ (by have := j.isLt; omega)] at e
      exact e
  obtain ⟨x,ex,px⟩ := hp.simplex (n+1) E y.val aligned
  let q : Pinched.Cell S a b (n+1) := ⟨x,by
    have h := Pinched.firstVertex_face S (n+1) x (i:=1) (by omega) (by omega)
    have q := ex (0 : Fin (n+2)).succ
    change S.face (n+1) 1 x=(B.facet 0).val at q
    rw [←h,q]
    exact (B.facet 0).property.1, ex 0⟩
  refine ⟨q,?_,Subtype.ext px⟩
  intro i
  apply Subtype.ext
  change (Pinched.face S a b n i.val q).val=(B.facet i).val
  erw [Pinched.face_val _ _ _ _ _ _ (by have := i.isLt; omega)]
  exact ex i.succ

/-- Native trivial-fibration boundary lifting is preserved by this
exact endpoint-fixed left-pinched mapping construction. No choice
of a strict endpoint-preserving inverse is used. -/
theorem pinched_lifts (p : NativeSimplicialMap S T) (hp : Lifts p) (a b : S.Obj) :
    Lifts (p.pinched a b) :=
  ⟨lift_pinched_vertex p hp a b,lift_pinched_boundary p hp a b⟩

end NativeBoundary
end HigherLambdaModel.Lambda.ExtensionalKan
