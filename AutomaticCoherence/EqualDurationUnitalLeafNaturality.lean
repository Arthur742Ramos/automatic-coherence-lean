module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalLeafTrack

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval GeometricTrackClasses
noncomputable section
variable {K : KanComplex}
/-- A single syntactic reassociation route applied to two typed leaf
strings, together with arbitrary chosen leaf tracks between them. -/
inductive MatchedRoute : ∀ {a b : K.Obj} {T T' U U' : Expr K a b},
    Action T T' → Action U U' → Type
  | id {a b} {T T' : Expr K a b} (A : Action T T') : MatchedRoute A A
  | assoc {a b c d}
      {L L' : Expr K a b} {M M' : Expr K b c} {N N' : Expr K c d}
      (A : Action L L') (B : Action M M') (C : Action N N') :
      MatchedRoute (.node (.node A B) C) (.node A (.node B C))
  | left {a b c}
      {L L' M M' : Expr K a b} {N N' : Expr K b c}
      {A : Action L L'} {B : Action M M'}
      (R : MatchedRoute A B) (C : Action N N') : MatchedRoute (.node A C) (.node B C)
  | right {a b c}
      {L L' : Expr K a b} {M M' N N' : Expr K b c}
      (A : Action L L') {B : Action M M'} {C : Action N N'}
      (R : MatchedRoute B C) : MatchedRoute (.node A B) (.node A C)
  | unitL {a b} {T U : Expr K a b} (A : Action T U) :
      MatchedRoute (.node .unit A) A
  | unitR {a b} {T U : Expr K a b} (A : Action T U) :
      MatchedRoute (.node A .unit) A
  | symm {a b} {T T' U U' : Expr K a b}
      {A : Action T T'} {B : Action U U'} :
      MatchedRoute A B → MatchedRoute B A
  | trans {a b} {T T' U U' V V' : Expr K a b}
      {A : Action T T'} {B : Action U U'} {C : Action V V'} :
      MatchedRoute A B → MatchedRoute B C → MatchedRoute A C

def sourceRoute : ∀ {a b : K.Obj} {T T' U U' : Expr K a b}
    {A : Action T T'} {B : Action U U'}, MatchedRoute A B → Route T U
  | _,_,T,_,_,_,_,_,.id _ => .id T
  | _,_,_,_,_,_,_,_,.assoc (L:=L) (M:=M) (N:=N) _ _ _ => .assoc L M N
  | _,_,_,_,_,_,_,_,.left (N:=N) R _ => .left (sourceRoute R) N
  | _,_,_,_,_,_,_,_,.right (L:=L) _ R => .right L (sourceRoute R)
  | _,_,_,_,_,_,_,_,.unitL (T:=V) _ => .unitL V
  | _,_,_,_,_,_,_,_,.unitR (T:=V) _ => .unitR V
  | _,_,_,_,_,_,_,_,.symm R => .symm (sourceRoute R)
  | _,_,_,_,_,_,_,_,.trans R S => .trans (sourceRoute R) (sourceRoute S)

def targetRoute : ∀ {a b : K.Obj} {T T' U U' : Expr K a b}
    {A : Action T T'} {B : Action U U'}, MatchedRoute A B → Route T' U'
  | _,_,_,T',_,_,_,_,.id _ => .id T'
  | _,_,_,_,_,_,_,_,.assoc (L':=L) (M':=M) (N':=N) _ _ _ => .assoc L M N
  | _,_,_,_,_,_,_,_,.left (N':=N) R _ => .left (targetRoute R) N
  | _,_,_,_,_,_,_,_,.right (L':=L) _ R => .right L (targetRoute R)
  | _,_,_,_,_,_,_,_,.unitL (U:=V) _ => .unitL V
  | _,_,_,_,_,_,_,_,.unitR (U:=V) _ => .unitR V
  | _,_,_,_,_,_,_,_,.symm R => .symm (targetRoute R)
  | _,_,_,_,_,_,_,_,.trans R S => .trans (targetRoute R) (targetRoute S)


/-- Rearranging an expression does not change any actual sample of the
synchronized physical-time leaf family. Unit actions are genuinely
constant and occupy zero physical duration. -/
theorem matched_physical {a b : K.Obj} {T T' U U' : Expr K a b}
    {A : Action T T'} {B : Action U U'} (R : MatchedRoute A B) (s : I) (t : ℝ) :
    leafPhysical A s t=leafPhysical B s t := by
  induction R generalizing t with
  | id A => rfl
  | assoc A B C => exact TimedPath.appendAny_assoc_eval (atTime A s) (atTime B s) (atTime C s) t
  | unitL A => exact TimedPath.left_point_eval (atTime A s) t
  | unitR A => exact TimedPath.right_point_eval (atTime A s) t
  | left R C ih =>
    have e := congrArg (fun n : Nat => (n:ℝ)) (route_len (sourceRoute R))
    unfold leafPhysical at ih ⊢
    simp only [atTime]
    erw [TimedPath.appendAny_eval,TimedPath.appendAny_eval]
    simp only [e,ih]
  | right A R ih =>
    unfold leafPhysical at ih ⊢
    simp only [atTime]
    erw [TimedPath.appendAny_eval,TimedPath.appendAny_eval]
    simp only [ih]
  | symm _ ih => exact (ih t).symm
  | trans _ _ ihj ihk => exact (ihj t).trans (ihk t)

theorem uniform_matched_leaf {a b : K.Obj} {T T' U U' : Expr K a b}
    {A : Action T T'} {B : Action U U'} (R : MatchedRoute A B) :
    classOf (uniformLeaf A) ≫ eqToHom (congrArg PObj (route_uniform (targetRoute R))) =
      eqToHom (congrArg PObj (route_uniform (sourceRoute R))) ≫ classOf (uniformLeaf B) := by
  apply aligned_morphism (route_uniform (sourceRoute R)) (route_uniform (targetRoute R))
  intro z
  change leafPhysical A z.1 ((len T:ℝ)*(z.2:ℝ))=leafPhysical B z.1 ((len U:ℝ)*(z.2:ℝ))
  rw [matched_physical R,congrArg (fun n : Nat => (n:ℝ)) (route_len (sourceRoute R))]

/-- Actual selected native leaf action. A formal unit gets the chosen
native identity 2-cell, not a new general leaf parameter. -/
def selectedLeaf : ∀ {a b : K.Obj} {T U : Expr K a b}, Action T U → K.Path2 (edge T) (edge U)
  | a,_,_,_,.unit => K.reflPath2 (K.reflPath a)
  | _,_,_,_,.leaf H => H
  | _,_,_,_,.node (L':=L') (R:=R) A B =>
    K.transPath2 (K.whiskerRightPath2 (selectedLeaf A) (edge R))
      (K.whiskerLeftPath2 (edge L') (selectedLeaf B))

theorem chosen_leaf_transport {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    coordinates T ≫ classOf (K.realizedPath2 (selectedLeaf A)) =
      classOf (geomAction A) ≫ coordinates U := by
  induction A with
  | @unit a =>
    change coordinates (Expr.unit (a:=a)) ≫ classOf (K.realizedPath2 (K.reflPath2 (K.reflPath a))) =
      classOf (Path.Homotopy.refl (Path.refl (K.realizedVertex a))) ≫ coordinates (.unit (a:=a))
    erw [K.realized_identity_transport (K.reflPath a),classOf_refl (K.realizedEdge (K.reflPath a)),
      classOf_refl (Path.refl (K.realizedVertex a)),Category.id_comp]
    exact Category.comp_id (coordinates (Expr.unit (a:=a)))
  | @leaf a b p q H =>
    change 𝟙 (PObj (K.realizedEdge p)) ≫ classOf (K.realizedPath2 H) =
      classOf (K.realizedPath2 H) ≫ 𝟙 (PObj (K.realizedEdge q))
    rw [Category.id_comp,Category.comp_id]
  | @node a b c L L' R R' A B ihA ihB =>
    let C := classOf (K.realizedCompHomotopy (edge L) (edge R))
    let D := classOf (K.realizedCompHomotopy (edge L') (edge R'))
    have h := K.realized_horizontal_transport (selectedLeaf A) (selectedLeaf B)
    change C ≫ classOf (K.realizedPath2 (selectedLeaf (.node A B))) =
      horizontal (classOf (K.realizedPath2 (selectedLeaf A))) (classOf (K.realizedPath2 (selectedLeaf B))) ≫ D at h
    change (horizontal (coordinates L) (coordinates R) ≫ C) ≫
      classOf (K.realizedPath2 (selectedLeaf (.node A B))) =
      classOf ((geomAction A).hcomp (geomAction B)) ≫ (horizontal (coordinates L') (coordinates R') ≫ D)
    erw [Category.assoc,h]
    let p := classOf (K.realizedPath2 (selectedLeaf A))
    let q := classOf (K.realizedPath2 (selectedLeaf B))
    let w := horizontal (coordinates L) (coordinates R)
    let w' := horizontal (coordinates L') (coordinates R')
    change w ≫ horizontal p q ≫ D = classOf ((geomAction A).hcomp (geomAction B)) ≫ w' ≫ D
    calc
      w ≫ horizontal p q ≫ D = (w ≫ horizontal p q) ≫ D := (Category.assoc _ _ _).symm
      _ = horizontal (coordinates L ≫ p) (coordinates R ≫ q) ≫ D :=
        congrArg (fun f => f ≫ D) (horizontal_comp _ _ _ _).symm
      _ = horizontal (classOf (geomAction A) ≫ coordinates L')
          (classOf (geomAction B) ≫ coordinates R') ≫ D := by rw [ihA,ihB]
      _ = classOf ((geomAction A).hcomp (geomAction B)) ≫ w' ≫ D := by
        rw [horizontal_comp,classOf_hcomp,Category.assoc]

theorem chosen_uniform_leaf_transport {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    u T ≫ classOf (K.realizedPath2 (selectedLeaf A))=classOf (uniformLeaf A) ≫ u U := by
  unfold u
  rw [Category.assoc,chosen_leaf_transport,←Category.assoc,←analytic_leaf_naturality,Category.assoc]

theorem route_transport_uniform {a b : K.Obj} {T U : Expr K a b} (R : Route T U) :
    u T ≫ classOf (K.realizedPath2 (selected R)) =
      eqToHom (congrArg PObj (route_uniform R)) ≫ u U := by
  rw [unital_equal_duration_normal_form,←Category.assoc,Groupoid.comp_inv,Category.id_comp]

/-- Exact original geometric naturality for arbitrary native leaf
2-cells, at typed formal units interpreted by identity actions; the
conclusion is a genuine original four-faced Path3. -/
theorem unital_leaf_path3_naturality {a b : K.Obj} {T T' U U' : Expr K a b}
    {A : Action T T'} {B : Action U U'} (R : MatchedRoute A B) :
    Nonempty (K.Path3
      (K.transPath2 (selectedLeaf A) (selected (targetRoute R)))
      (K.transPath2 (selected (sourceRoute R)) (selectedLeaf B))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  have h := (classOf_eq_iff _ _).mpr
    (K.realized_vertical_transport (selectedLeaf A) (selected (targetRoute R)))
  have h' := (classOf_eq_iff _ _).mpr
    (K.realized_vertical_transport (selected (sourceRoute R)) (selectedLeaf B))
  rw [classOf_trans] at h h'
  rw [←h,←h']
  apply (cancel_epi (u T)).mp
  rw [←Category.assoc,chosen_uniform_leaf_transport,Category.assoc,route_transport_uniform,
    ←Category.assoc,uniform_matched_leaf R,Category.assoc,←chosen_uniform_leaf_transport,
    ←Category.assoc (eqToHom (congrArg PObj (route_uniform (sourceRoute R)))),
    ←route_transport_uniform,Category.assoc]

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
