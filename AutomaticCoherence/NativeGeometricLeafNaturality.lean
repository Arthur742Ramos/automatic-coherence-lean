module

public import Mathlib
public import AutomaticCoherence.NativeGeometricDecoratedRoutes

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
open GeometricTrack GeometricTrackClasses
variable {K : KanComplex}

/-- A single syntactic reassociation route applied to two typed leaf
strings, together with arbitrary chosen leaf tracks between them. -/
inductive MatchedRoute : ∀ {a b : K.Obj} {T T' U U' : Tree K a b},
    LeafAction T T' → LeafAction U U' → Type
  | ident {a b} {T T' : Tree K a b} (A : LeafAction T T') : MatchedRoute A A
  | rotate {a b c d}
      {L L' : Tree K a b} {M M' : Tree K b c} {N N' : Tree K c d}
      (A : LeafAction L L') (B : LeafAction M M') (C : LeafAction N N') :
      MatchedRoute (.node (.node A B) C) (.node A (.node B C))
  | left {a b c}
      {L L' M M' : Tree K a b} {N N' : Tree K b c}
      {A : LeafAction L L'} {B : LeafAction M M'}
      (R : MatchedRoute A B) (C : LeafAction N N') : MatchedRoute (.node A C) (.node B C)
  | right {a b c}
      {L L' : Tree K a b} {M M' N N' : Tree K b c}
      (A : LeafAction L L') {B : LeafAction M M'} {C : LeafAction N N'}
      (R : MatchedRoute B C) : MatchedRoute (.node A B) (.node A C)
  | symm {a b} {T T' U U' : Tree K a b}
      {A : LeafAction T T'} {B : LeafAction U U'} :
      MatchedRoute A B → MatchedRoute B A
  | trans {a b} {T T' U U' V V' : Tree K a b}
      {A : LeafAction T T'} {B : LeafAction U U'} {C : LeafAction V V'} :
      MatchedRoute A B → MatchedRoute B C → MatchedRoute A C

def sourceRoute : ∀ {a b : K.Obj} {T T' U U' : Tree K a b}
    {A : LeafAction T T'} {B : LeafAction U U'}, MatchedRoute A B → Route T U
  | _,_,T,_,_,_,_,_,.ident _ => .ident T
  | _,_,_,_,_,_,_,_,.rotate (L:=L) (M:=M) (N:=N) _ _ _ => .rotate L M N
  | _,_,_,_,_,_,_,_,.left (N:=N) R _ => .left (sourceRoute R) N
  | _,_,_,_,_,_,_,_,.right (L:=L) _ R => .right L (sourceRoute R)
  | _,_,_,_,_,_,_,_,.symm R => .symm (sourceRoute R)
  | _,_,_,_,_,_,_,_,.trans R S => .trans (sourceRoute R) (sourceRoute S)

def targetRoute : ∀ {a b : K.Obj} {T T' U U' : Tree K a b}
    {A : LeafAction T T'} {B : LeafAction U U'}, MatchedRoute A B → Route T' U'
  | _,_,_,T',_,_,_,_,.ident _ => .ident T'
  | _,_,_,_,_,_,_,_,.rotate (L':=L) (M':=M) (N':=N) _ _ _ => .rotate L M N
  | _,_,_,_,_,_,_,_,.left (N':=N) R _ => .left (targetRoute R) N
  | _,_,_,_,_,_,_,_,.right (L':=L) _ R => .right L (targetRoute R)
  | _,_,_,_,_,_,_,_,.symm R => .symm (targetRoute R)
  | _,_,_,_,_,_,_,_,.trans R S => .trans (targetRoute R) (targetRoute S)

/-- Matched structural traversal is natural for genuinely simultaneous
geometric leaf tracks. Every finite context and inverse is included. -/
theorem ambient_leaf_naturality {a b : K.Obj} {T T' U U' : Tree K a b}
    {A : LeafAction T T'} {B : LeafAction U U'} (R : MatchedRoute A B) :
    classOf (geometricLeafTrack A) ≫ ambientRoute (targetRoute R) =
      ambientRoute (sourceRoute R) ≫ classOf (geometricLeafTrack B) := by
  induction R with
  | ident A => simp [sourceRoute,targetRoute,ambientRoute]
  | rotate A B C =>
    have h := ambient_associator_natural (geometricLeafTrack A) (geometricLeafTrack B) (geometricLeafTrack C)
    simp only [sourceRoute,targetRoute,ambientRoute,geometricLeafTrack,classOf_hcomp] at h ⊢
    exact h
  | left R C ih =>
    simp only [sourceRoute,targetRoute,ambientRoute,geometricLeafTrack,classOf_hcomp,
      ←horizontal_comp,Category.id_comp,Category.comp_id,ih]
    erw [classOf_hcomp,classOf_hcomp,←horizontal_comp,←horizontal_comp,Category.comp_id,Category.id_comp,ih]
  | right A R ih =>
    simp only [sourceRoute,targetRoute,ambientRoute,geometricLeafTrack,classOf_hcomp,
      ←horizontal_comp,Category.id_comp,Category.comp_id,ih]
    erw [classOf_hcomp,classOf_hcomp,←horizontal_comp,←horizontal_comp,Category.comp_id,Category.id_comp,ih]
  | symm R ih =>
    simp only [sourceRoute,targetRoute,ambientRoute]
    apply (cancel_epi (ambientRoute (sourceRoute R))).mp
    apply (cancel_mono (ambientRoute (targetRoute R))).mp
    simp only [Category.assoc]
    conv_lhs =>
      rw [Groupoid.inv_comp,Category.comp_id]
    conv_rhs =>
      rw [←Category.assoc (ambientRoute (sourceRoute R))
        (Groupoid.inv (ambientRoute (sourceRoute R))),Groupoid.comp_inv,Category.id_comp]
    exact ih.symm
  | trans R S ihR ihS =>
    simp only [sourceRoute,targetRoute,ambientRoute]
    rw [←Category.assoc,ihR,Category.assoc,ihS,Category.assoc]

/-- Actual independent geometric naturality reflects to the single
native tetrahedron comparing the two original chosen routes. -/
theorem native_leaf_naturality_from_geometry (F : NewFillers K) {a b : K.Obj}
    {T T' U U' : Tree K a b} {A : LeafAction T T'} {B : LeafAction U U'} (R : MatchedRoute A B) :
    Nonempty (K.Path3
      (evalDecorated F (.trans (.insert A) (.structural (targetRoute R))))
      (evalDecorated F (.trans (.structural (sourceRoute R)) (.insert B)))) := by
  apply (decorated_classification F _ _).mpr
  simpa only [ambientDecorated] using ambient_leaf_naturality R

end HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
