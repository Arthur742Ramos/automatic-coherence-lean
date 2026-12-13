module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalLeafNaturality
public import AutomaticCoherence.NativeGeometricConstructorEquations

@[expose] public section

/-!
# Combined unital decorated routes

This file combines the two existing theories:

* the *unit-free decorated* theory (`FillerTrees.Decorated`, `EqualDuration.timedDecorated`),
  whose words have no formal units, and
* the *undecorated unital* theory (`EqualDuration.Unital.Route`), whose routes have formal
  units but no leaf actions.

A word `Expr K a b` has indexed occurrences of labelled native edges (`Expr.leaf p`) and
formal units (`Expr.unit`). A formal unit takes zero time in the equal-duration schedule
(`len .unit = 0`) and is not the labelled degenerate edge `Expr.leaf (K.reflPath a)`, which
takes one unit of time (see `unit_ne_degenerate_leaf`).

A combined decorated route (`Decorated`) is any finite vertically parenthesized word in

* invertible structural steps (`Route`: associator, left and right unitors, inverses,
  composites and whiskerings in arbitrary nested contexts), and
* arbitrary parallel leaf actions (`Action`: an arbitrary native 2-cell at each labelled
  leaf occurrence, all at once; formal units carry the identity),

interleaved freely. Its native value `selectedDecorated` is built only from the fixed chosen
constructors of `K` (`transPath2`, the selected structural cells, `selectedLeaf`).

Main results, all relative to the common equal-duration reference path `uniform T`, empty
words included:

* `decorated_transport` and `decorated_normal_form`: the realized class of the native value
  is exactly `J(D) = (u T)⁻¹ ≫ H(D) ≫ u U`, where `H(D) = timedDecorated D` is the transported
  track in equal-duration coordinates and `u` the reference comparison;
* `decorated_classification`: for the same labelled endpoints, a single native `Path3`
  between the values of two decorated routes exists iff their transported tracks agree;
* `decorated_single_leaf_track`: every decorated route has transported track
  `classOf (uniformLeaf A) ≫ (structural cast)` for one parallel leaf action `A`;
* `empty_word_coherent`: on words with no labelled leaf, all decorated routes with the same
  endpoints are joined by native `Path3`s.
-/

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval GeometricTrack GeometricTrackClasses
noncomputable section
variable {K : KanComplex}

/-! ## Structural moves in the common reference coordinates -/

/-- A structural route acts on the common equal-duration reference path by the identity of
the strictly equal path. -/
def uCast {a b : K.Obj} {T U : Expr K a b} (R : Route T U) :
    PObj (uniform T) ⟶ PObj (uniform U) :=
  eqToHom (congrArg PObj (route_uniform R))

theorem uCast_trans {a b : K.Obj} {T U V : Expr K a b} (R : Route T U) (S : Route U V) :
    uCast R ≫ uCast S = uCast (.trans R S) := by
  simp only [uCast, eqToHom_trans]

/-- Any two structural routes with the same endpoints have the same reference cast. -/
theorem uCast_unique {a b : K.Obj} {T U : Expr K a b} (R S : Route T U) : uCast R = uCast S :=
  rfl

@[simp] theorem uCast_id {a b : K.Obj} (T : Expr K a b) : uCast (.id T) = 𝟙 _ := by
  simp only [uCast, eqToHom_refl]

/-! ## Moving parallel leaf actions through structural routes -/

/-- A structural route transports arbitrary parallel leaf actions along the same ordered
labelled leaves, in either direction; formal units carry identity actions. -/
structure Moved {a b : K.Obj} {T U : Expr K a b} (R : Route T U) where
  forward : ∀ {T' : Expr K a b} (A : Action T T'),
    Σ U' : Expr K a b, Σ B : Action U U', {M : MatchedRoute A B // sourceRoute M = R}
  backward : ∀ {U' : Expr K a b} (B : Action U U'),
    Σ T' : Expr K a b, Σ A : Action T T', {M : MatchedRoute A B // sourceRoute M = R}

def moveAction {a b : K.Obj} {T U : Expr K a b} (R : Route T U) : Moved R := by
  induction R with
  | id T =>
    exact ⟨fun A => ⟨_,A,⟨.id A,rfl⟩⟩, fun A => ⟨_,A,⟨.id A,rfl⟩⟩⟩
  | assoc L M N =>
    constructor
    · intro _ A
      cases A with
      | node H C =>
        cases H with
        | node A B => exact ⟨_,.node A (.node B C),⟨.assoc A B C,rfl⟩⟩
    · intro _ A
      cases A with
      | node A H =>
        cases H with
        | node B C => exact ⟨_,.node (.node A B) C,⟨.assoc A B C,rfl⟩⟩
  | unitL T =>
    constructor
    · intro _ A
      cases A with
      | node E B =>
        cases E with
        | unit => exact ⟨_,B,⟨.unitL B,rfl⟩⟩
    · intro _ B
      exact ⟨_,.node .unit B,⟨.unitL B,rfl⟩⟩
  | unitR T =>
    constructor
    · intro _ A
      cases A with
      | node B E =>
        cases E with
        | unit => exact ⟨_,B,⟨.unitR B,rfl⟩⟩
    · intro _ B
      exact ⟨_,.node B .unit,⟨.unitR B,rfl⟩⟩
  | left R N ih =>
    constructor
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.forward A
        exact ⟨_,.node C B,⟨.left M B,congrArg (·.left N) h⟩⟩
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.backward A
        exact ⟨_,.node C B,⟨.left M B,congrArg (·.left N) h⟩⟩
  | right L R ih =>
    constructor
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.forward B
        exact ⟨_,.node A C,⟨.right A M,congrArg (Route.right L) h⟩⟩
    · intro _ A
      cases A with
      | node A B =>
        obtain ⟨_,C,⟨M,h⟩⟩ := ih.backward B
        exact ⟨_,.node A C,⟨.right A M,congrArg (Route.right L) h⟩⟩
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

/-- Matched leaf naturality in the common reference coordinates. -/
theorem uniform_matched {a b : K.Obj} {T T' U U' : Expr K a b}
    {A : Action T T'} {B : Action U U'} (M : MatchedRoute A B) :
    classOf (uniformLeaf A) ≫ uCast (targetRoute M) =
      uCast (sourceRoute M) ≫ classOf (uniformLeaf B) :=
  uniform_matched_leaf M

/-! ## Identity and composite parallel actions -/

def idAction : ∀ {a b : K.Obj} (T : Expr K a b), Action T T
  | _,_,.unit => .unit
  | _,_,.leaf p => .leaf (K.reflPath2 p)
  | _,_,.node L R => .node (idAction L) (idAction R)

def compAction {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    ∀ {V : Expr K a b}, Action U V → Action T V := by
  induction A with
  | unit => intro V B; exact B
  | leaf η =>
    intro V B
    cases B with
    | leaf θ => exact .leaf (K.transPath2 η θ)
  | node A B ihA ihB =>
    intro V F
    cases F with
    | node C D => exact .node (ihA C) (ihB D)

theorem geom_id_action {a b : K.Obj} (T : Expr K a b) :
    classOf (geomAction (idAction T)) = 𝟙 (PObj (path T)) := by
  induction T with
  | unit => exact classOf_refl _
  | leaf p =>
    change classOf (K.realizedPath2 (K.reflPath2 p)) = _
    rw [K.realized_identity_transport, classOf_refl]
    rfl
  | node L R hL hR =>
    change classOf ((geomAction (idAction L)).hcomp (geomAction (idAction R))) = _
    rw [classOf_hcomp, hL, hR, horizontal_id]
    rfl

theorem geom_comp_action {a b : K.Obj} {T U V : Expr K a b}
    (A : Action T U) (B : Action U V) :
    classOf (geomAction (compAction A B)) =
      classOf (geomAction A) ≫ classOf (geomAction B) := by
  induction A with
  | unit =>
    change classOf (geomAction B) = classOf (Path.Homotopy.refl _) ≫ _
    rw [classOf_refl, Category.id_comp]
  | leaf η =>
    cases B with
    | leaf θ =>
      change classOf (K.realizedPath2 (K.transPath2 η θ)) =
        classOf (K.realizedPath2 η) ≫ classOf (K.realizedPath2 θ)
      exact ConstructorEquations.vertical K η θ
  | node A₀ A₁ ihA₀ ihA₁ =>
    cases B with
    | node B₀ B₁ =>
      change classOf ((geomAction (compAction A₀ B₀)).hcomp (geomAction (compAction A₁ B₁))) =
        classOf ((geomAction A₀).hcomp (geomAction A₁)) ≫
          classOf ((geomAction B₀).hcomp (geomAction B₁))
      rw [classOf_hcomp, classOf_hcomp, classOf_hcomp, ihA₀, ihA₁, horizontal_comp]

/-- The equal-duration leaf track is the geometric leaf action conjugated by the reference
tracks of its source and target. -/
theorem uniform_leaf_class {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    classOf (uniformLeaf A) =
      classOf (referenceTrack T) ≫ classOf (geomAction A) ≫
        Groupoid.inv (classOf (referenceTrack U)) := by
  rw [← Category.assoc, ← analytic_leaf_naturality, Category.assoc, Groupoid.comp_inv,
    Category.comp_id]

theorem uniform_id_action {a b : K.Obj} (T : Expr K a b) :
    classOf (uniformLeaf (idAction T)) = 𝟙 (PObj (uniform T)) := by
  rw [uniform_leaf_class, geom_id_action, Category.id_comp, Groupoid.comp_inv]

theorem uniform_comp_action {a b : K.Obj} {T U V : Expr K a b}
    (A : Action T U) (B : Action U V) :
    classOf (uniformLeaf (compAction A B)) =
      classOf (uniformLeaf A) ≫ classOf (uniformLeaf B) := by
  rw [uniform_leaf_class, uniform_leaf_class, uniform_leaf_class, geom_comp_action]
  simp only [Category.assoc]
  rw [← Category.assoc (Groupoid.inv (classOf (referenceTrack U))), Groupoid.inv_comp,
    Category.id_comp]

/-! ## Combined decorated routes -/

/-- Combined unital decorated syntax: invertible structural steps (with formal units) and
arbitrary parallel leaf actions, interleaved in an arbitrary fixed vertical
parenthesization. -/
inductive Decorated : ∀ {a b : K.Obj}, Expr K a b → Expr K a b → Type
  | structural {a b} {T U : Expr K a b} : Route T U → Decorated T U
  | leaves {a b} {T U : Expr K a b} : Action T U → Decorated T U
  | trans {a b} {T U V : Expr K a b} : Decorated T U → Decorated U V → Decorated T V

/-- The native value, built only from the fixed chosen constructors of `K`. -/
def selectedDecorated {a b : K.Obj} : ∀ {T U : Expr K a b},
    Decorated T U → K.Path2 (edge T) (edge U)
  | _,_,.structural R => selected R
  | _,_,.leaves A => selectedLeaf A
  | _,_,.trans D E => K.transPath2 (selectedDecorated D) (selectedDecorated E)

/-- The transported track `H(D)` in common equal-duration coordinates. -/
def timedDecorated {a b : K.Obj} : ∀ {T U : Expr K a b},
    Decorated T U → (PObj (uniform T) ⟶ PObj (uniform U))
  | _,_,.structural R => uCast R
  | _,_,.leaves A => classOf (uniformLeaf A)
  | _,_,.trans D E => timedDecorated D ≫ timedDecorated E

theorem decorated_len {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) : len T = len U := by
  induction D with
  | structural R => exact route_len R
  | leaves A => exact action_len A
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem decorated_transport {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) :
    u T ≫ classOf (K.realizedPath2 (selectedDecorated D)) = timedDecorated D ≫ u U := by
  induction D with
  | structural R => exact route_transport_uniform R
  | leaves A => exact chosen_uniform_leaf_transport A
  | trans D E ihD ihE =>
    change u _ ≫ classOf (K.realizedPath2 (K.transPath2 (selectedDecorated D)
      (selectedDecorated E))) = (timedDecorated D ≫ timedDecorated E) ≫ _
    rw [ConstructorEquations.vertical, ← Category.assoc, ihD, Category.assoc, ihE,
      Category.assoc]

/-- Exact normal form `J(D) = (u T)⁻¹ ≫ H(D) ≫ u U`. -/
theorem decorated_normal_form {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) :
    classOf (K.realizedPath2 (selectedDecorated D)) =
      Groupoid.inv (u T) ≫ timedDecorated D ≫ u U := by
  rw [← decorated_transport, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

/-- Classification: for the same labelled endpoints and arbitrary fixed vertical
parenthesizations, a single native `Path3` between the two values exists iff the
transported tracks agree. -/
theorem decorated_classification {a b : K.Obj} {T U : Expr K a b} (D E : Decorated T U) :
    Nonempty (K.Path3 (selectedDecorated D) (selectedDecorated E)) ↔
      timedDecorated D = timedDecorated E := by
  rw [ConstructorEquations.path3_iff_class, decorated_normal_form, decorated_normal_form]
  constructor
  · intro h
    exact (cancel_mono (u U)).mp ((cancel_epi (Groupoid.inv (u T))).mp h)
  · intro h
    rw [h]

/-- Every combined decorated route transports to one parallel leaf action followed by a
structural cast. -/
theorem decorated_single_leaf_track {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) :
    ∃ (V : Expr K a b) (A : Action T V) (R : Route V U),
      timedDecorated D = classOf (uniformLeaf A) ≫ uCast R := by
  induction D with
  | @structural T U R =>
    exact ⟨T, idAction T, R, by rw [uniform_id_action, Category.id_comp]; rfl⟩
  | leaves A =>
    exact ⟨_, A, .id _, by rw [uCast_id, Category.comp_id]; rfl⟩
  | trans D E ihD ihE =>
    obtain ⟨W,A,R,hR⟩ := ihD
    obtain ⟨Y,B,S,hS⟩ := ihE
    obtain ⟨V,C,⟨P,_⟩⟩ := (moveAction R).backward B
    refine ⟨V, compAction A C, .trans (targetRoute P) S, ?_⟩
    have m := uniform_matched P
    have hc : uCast R = uCast (sourceRoute P) := uCast_unique _ _
    change timedDecorated D ≫ timedDecorated E = _
    rw [hR, hS, uniform_comp_action, ← uCast_trans]
    simp only [Category.assoc]
    rw [← Category.assoc (uCast R), hc, ← m, Category.assoc]

/-- The same normal form, as a single native `Path3` to the canonical decorated route
"one parallel leaf action, then one structural route". -/
theorem decorated_single_leaf_path3 {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) :
    ∃ (V : Expr K a b) (A : Action T V) (R : Route V U),
      Nonempty (K.Path3 (selectedDecorated D) (K.transPath2 (selectedLeaf A) (selected R))) := by
  obtain ⟨V,A,R,h⟩ := decorated_single_leaf_track D
  exact ⟨V, A, R, (decorated_classification D (.trans (.leaves A) (.structural R))).mpr h⟩

/-! ## Empty words -/

theorem uniform_eq_of_len_zero {a b : K.Obj} {T U : Expr K a b}
    (hT : len T = 0) (hU : len U = 0) : uniform T = uniform U := by
  apply Path.ext
  funext t
  change (timed T).eval ((len T:ℝ)*(t:ℝ)) = (timed U).eval ((len U:ℝ)*(t:ℝ))
  have h1 : (len T:ℝ)*(t:ℝ) ≤ 0 := by rw [hT]; simp
  have h2 : (len U:ℝ)*(t:ℝ) ≤ 0 := by rw [hU]; simp
  rw [TimedPath.eval_source _ h1, TimedPath.eval_source _ h2]

/-- On a word with no labelled leaf, a parallel leaf action has the trivial transported
track: it is the constant homotopy at the common constant reference path. -/
theorem uniform_leaf_empty {a b : K.Obj} {T U : Expr K a b} (A : Action T U) (hT : len T = 0) :
    classOf (uniformLeaf A) =
      eqToHom (congrArg PObj (uniform_eq_of_len_zero hT ((action_len A).symm.trans hT))) := by
  have h := aligned_morphism (uniform_eq_of_len_zero hT ((action_len A).symm.trans hT)) rfl
    (uniformLeaf A) (Path.Homotopy.refl (uniform U)) (by
      intro z
      change leafPhysical A z.1 ((len T:ℝ)*(z.2:ℝ)) = (timed U).eval ((len U:ℝ)*(z.2:ℝ))
      have h1 : (len T:ℝ)*(z.2:ℝ) ≤ 0 := by rw [hT]; simp
      have h2 : (len U:ℝ)*(z.2:ℝ) ≤ 0 := by rw [← action_len A, hT]; simp
      unfold leafPhysical
      rw [TimedPath.eval_source _ h1, TimedPath.eval_source _ h2])
  simpa only [eqToHom_refl, Category.comp_id, classOf_refl] using h

theorem timed_empty {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) (hT : len T = 0) :
    timedDecorated D =
      eqToHom (congrArg PObj (uniform_eq_of_len_zero hT ((decorated_len D).symm.trans hT))) := by
  induction D with
  | structural R => rfl
  | leaves A => exact uniform_leaf_empty A hT
  | trans D E ihD ihE =>
    change timedDecorated D ≫ timedDecorated E = _
    rw [ihD hT, ihE ((decorated_len D).symm.trans hT), eqToHom_trans]

/-- Empty words: all combined decorated routes between words with no labelled leaf are
joined by native `Path3`s. -/
theorem empty_word_coherent {a b : K.Obj} {T U : Expr K a b} (hT : len T = 0)
    (D E : Decorated T U) :
    Nonempty (K.Path3 (selectedDecorated D) (selectedDecorated E)) :=
  (decorated_classification D E).mpr (by rw [timed_empty D hT, timed_empty E hT])

/-! ## Exact consequences: structural insensitivity, pentagon, triangle, interchange -/

/-- In any decorated context, two structural routes with the same endpoints give native
values joined by a single `Path3`. -/
theorem structural_insensitive {a b : K.Obj} {X T U Y : Expr K a b}
    (D : Decorated X T) (R S : Route T U) (E : Decorated U Y) :
    Nonempty (K.Path3 (selectedDecorated (.trans D (.trans (.structural R) E)))
      (selectedDecorated (.trans D (.trans (.structural S) E)))) :=
  (decorated_classification _ _).mpr rfl

/-- The two pentagon routes of the chosen associators, for arbitrary words (formal units
and empty words allowed), inside arbitrary decorated contexts with leaf actions. -/
theorem decorated_pentagon {a b c d e : K.Obj} {X Y : Expr K a e}
    (L : Expr K a b) (M : Expr K b c) (N : Expr K c d) (P : Expr K d e)
    (D : Decorated X (.node (.node (.node L M) N) P))
    (E : Decorated (.node L (.node M (.node N P))) Y) :
    Nonempty (K.Path3
      (selectedDecorated (.trans D (.trans (.structural
        (.trans (.assoc (.node L M) N P) (.assoc L M (.node N P)))) E)))
      (selectedDecorated (.trans D (.trans (.structural
        (.trans (.left (.assoc L M N) P)
          (.trans (.assoc L (.node M N) P) (.right L (.assoc M N P))))) E)))) :=
  structural_insensitive D _ _ E

/-- The triangle route of the chosen associator and unitors, in arbitrary decorated
contexts. -/
theorem decorated_triangle {a b c : K.Obj} {X Y : Expr K a c}
    (L : Expr K a b) (N : Expr K b c)
    (D : Decorated X (.node (.node L .unit) N)) (E : Decorated (.node L N) Y) :
    Nonempty (K.Path3
      (selectedDecorated (.trans D (.trans (.structural
        (.trans (.assoc L .unit N) (.right L (.unitL N)))) E)))
      (selectedDecorated (.trans D (.trans (.structural (.left (.unitR L) N)) E)))) :=
  structural_insensitive D _ _ E

/-- Interchange of parallel leaf actions on the two sides of a node, with the chosen
identity actions on the other side. -/
theorem decorated_interchange {a b c : K.Obj} {L L' : Expr K a b} {R R' : Expr K b c}
    (A : Action L L') (B : Action R R') :
    Nonempty (K.Path3
      (selectedDecorated (.trans (.leaves (.node A (idAction R))) (.leaves (.node (idAction L') B))))
      (selectedDecorated (.trans (.leaves (.node (idAction L) B)) (.leaves (.node A (idAction R')))))) := by
  apply (decorated_classification _ _).mpr
  change classOf (uniformLeaf _) ≫ classOf (uniformLeaf _) =
    classOf (uniformLeaf _) ≫ classOf (uniformLeaf _)
  have e : classOf (geomAction (Action.node A (idAction R))) ≫
      classOf (geomAction (Action.node (idAction L') B)) =
      classOf (geomAction (Action.node (idAction L) B)) ≫
        classOf (geomAction (Action.node A (idAction R'))) := by
    change classOf ((geomAction A).hcomp (geomAction (idAction R))) ≫
        classOf ((geomAction (idAction L')).hcomp (geomAction B)) =
      classOf ((geomAction (idAction L)).hcomp (geomAction B)) ≫
        classOf ((geomAction A).hcomp (geomAction (idAction R')))
    rw [classOf_hcomp, classOf_hcomp, classOf_hcomp, classOf_hcomp, geom_id_action,
      geom_id_action, geom_id_action, geom_id_action, ← horizontal_comp, ← horizontal_comp,
      Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]
  rw [← uniform_comp_action, ← uniform_comp_action, uniform_leaf_class, uniform_leaf_class,
    geom_comp_action, geom_comp_action, e]

/-- Composing two parallel leaf actions is the same as performing their leafwise composite. -/
theorem decorated_leaves_comp {a b : K.Obj} {T U V : Expr K a b}
    (A : Action T U) (B : Action U V) :
    Nonempty (K.Path3 (selectedDecorated (.trans (.leaves A) (.leaves B)))
      (selectedDecorated (.leaves (compAction A B)))) :=
  (decorated_classification _ _).mpr (uniform_comp_action A B).symm

/-- The chosen identity action is a unit for decorated composition. -/
theorem decorated_leaves_id {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) :
    Nonempty (K.Path3 (selectedDecorated (.trans (.leaves (idAction T)) D))
      (selectedDecorated D)) :=
  (decorated_classification _ _).mpr (by
    change classOf (uniformLeaf (idAction T)) ≫ _ = _
    rw [uniform_id_action, Category.id_comp])

/-! ## Formal units versus labelled degenerate edges -/

/-- A formal unit occupies zero time, a labelled degenerate edge one unit of time; hence
no structural route (and no decorated route) relates them. -/
theorem unit_ne_degenerate_leaf (a : K.Obj) :
    IsEmpty (Decorated (Expr.unit (K := K) (a := a)) (.leaf (K.reflPath a))) :=
  ⟨fun D => absurd (decorated_len D) (by simp [len])⟩

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
