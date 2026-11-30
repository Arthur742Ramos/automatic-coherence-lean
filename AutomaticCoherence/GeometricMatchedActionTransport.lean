module

public import Mathlib
public import AutomaticCoherence.NativeGeometricLeafNaturality

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
variable {K : KanComplex}

/-- A structural route transports arbitrary actions along its same
ordered leaves, in either direction, without losing or permuting
the supplied native 2-cell at any leaf. -/
structure Moved {a b : K.Obj} {T U : Tree K a b} (R : Route T U) where
  forward : ∀ {T' : Tree K a b} (A : LeafAction T T'),
    Σ U' : Tree K a b, Σ B : LeafAction U U', {M : MatchedRoute A B // sourceRoute M=R}
  backward : ∀ {U' : Tree K a b} (B : LeafAction U U'),
    Σ T' : Tree K a b, Σ A : LeafAction T T', {M : MatchedRoute A B // sourceRoute M=R}

noncomputable def moveAction {a b : K.Obj} {T U : Tree K a b} (R : Route T U) : Moved R := by
  induction R with
  | ident T =>
    exact ⟨fun A => ⟨_,A,⟨.ident A,rfl⟩⟩, fun A => ⟨_,A,⟨.ident A,rfl⟩⟩⟩
  | rotate L M N =>
    constructor
    · intro _ A
      cases A with
      | node H C =>
        cases H with
        | node A B => exact ⟨_,.node A (.node B C),⟨.rotate A B C,rfl⟩⟩
    · intro _ A
      cases A with
      | node A H =>
        cases H with
        | node B C => exact ⟨_,.node (.node A B) C,⟨.rotate A B C,rfl⟩⟩
  | left R T ih =>
    constructor
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.forward A
        exact ⟨_,.node C B,⟨.left M B,congrArg (·.left T) h⟩⟩
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.backward A
        exact ⟨_,.node C B,⟨.left M B,congrArg (·.left T) h⟩⟩
  | right T R ih =>
    constructor
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.forward B
        exact ⟨_,.node A C,⟨.right A M,congrArg (Route.right T) h⟩⟩
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.backward B
        exact ⟨_,.node A C,⟨.right A M,congrArg (Route.right T) h⟩⟩
  | symm R ih =>
    constructor
    · intro _ B
      obtain ⟨_,A,⟨M,e⟩⟩ := ih.backward B
      exact ⟨_,A,⟨M.symm,congrArg Route.symm e⟩⟩
    · intro _ A
      obtain ⟨_,B,⟨M,e⟩⟩ := ih.forward A
      exact ⟨_,B,⟨M.symm,congrArg Route.symm e⟩⟩
  | trans R S ihr ihs =>
    constructor
    · intro _ A
      obtain ⟨_,B,⟨M,h⟩⟩ := ihr.forward A
      obtain ⟨_,C,⟨N,e⟩⟩ := ihs.forward B
      exact ⟨_,C,⟨M.trans N,congrArg₂ Route.trans h e⟩⟩
    · intro _ C
      obtain ⟨_,B,⟨N,e⟩⟩ := ihs.backward C
      obtain ⟨_,A,⟨M,h⟩⟩ := ihr.backward B
      exact ⟨_,A,⟨M.trans N,congrArg₂ Route.trans h e⟩⟩

end HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
