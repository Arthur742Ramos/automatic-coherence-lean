module
public import Solution
@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The old full function-space assumption forces every pair of objects equal.
It needs only the section law, not extensionality or a Kan hypothesis. -/
theorem full_object_function_space_subsingleton {X : Type} (f : X → X → X)
    (g : (X → X) → X) (sectionLaw : ∀ u x, f (g u) x = u x) :
    Subsingleton X := by
  classical
  constructor
  intro a b
  apply Classical.byContradiction
  intro h
  let diag : X → X := fun x => if f x x = a then b else a
  have e := sectionLaw diag (g diag)
  by_cases t : f (g diag) (g diag) = a
  · exact h (t.symm.trans (e.trans (ite_eq_left t)))
  · exact t (e.trans (ite_eq_right t))

/-- A reusable way to supply the revised model: choose admissible unary
and valuation-dependent maps, and prove closure under projections,
application, section at a valuation, and abstraction. Evaluation is then
defined by syntax recursion, not supplied as an assumed soundness relation. -/
structure JointAdmissibleData (K : KanComplex) where
  unary : (K.Obj → K.Obj) → Prop
  joint : ((Nat → K.Obj) → K.Obj) → Prop
  F : K.Obj → FunctorSpace K unary
  G : FunctorSpace K unary → K.Obj
  eta : ∀ (f : FunctorSpace K unary) (x : K.Obj), (F (G f)).val x = f.val x
  epsilon : ∀ x, x = G (F x)
  proj : ∀ n, joint (fun ρ => ρ n)
  app : ∀ {f g}, joint f → joint g → joint (fun ρ => (F (f ρ)).val (g ρ))
  fiber : ∀ {f}, joint f → ∀ (ρ : Nat → K.Obj),
    unary (fun x => f (fun n => if n = 0 then x else ρ (n - 1)))
  lam : ∀ {f} (hf : joint f), joint
    (fun ρ => G ⟨fun x => f (fun n => if n = 0 then x else ρ (n - 1)), fiber hf ρ⟩)

def JointAdmissibleData.term {K : KanComplex} (D : JointAdmissibleData K) :
    Term → { f : (Nat → K.Obj) → K.Obj // D.joint f }
  | .var n => ⟨fun ρ => ρ n, D.proj n⟩
  | .app M N =>
    let m := D.term M
    let n := D.term N
    ⟨fun ρ => (D.F (m.val ρ)).val (n.val ρ), D.app m.property n.property⟩
  | .lam M =>
    let m := D.term M
    ⟨fun ρ => D.G ⟨fun x => m.val (fun n => if n = 0 then x else ρ (n - 1)),
      D.fiber m.property ρ⟩, D.lam m.property⟩

def JointAdmissibleData.toExtensionalKanComplex {K : KanComplex} (D : JointAdmissibleData K) :
    ExtensionalKanComplex where
  toKanComplex := K
  admissible := D.unary
  F := D.F
  G := D.G
  eta := D.eta
  epsilon := D.epsilon
  eval ρ M := (D.term M).val ρ
  eval_var _ _ := rfl
  eval_app _ _ _ := rfl
  eval_closed ρ M := D.fiber (D.term M).property ρ
  eval_lam _ _ := rfl

/-- The constructor leaves all simplices, faces, degeneracies and the
selected horn fillers unchanged. -/
theorem JointAdmissibleData.forget_toKanComplex {K : KanComplex} (D : JointAdmissibleData K) :
    D.toExtensionalKanComplex.toKanComplex = K := rfl

#print axioms full_object_function_space_subsingleton
#print axioms JointAdmissibleData.forget_toKanComplex

end HigherLambdaModel.Lambda.ExtensionalKan
