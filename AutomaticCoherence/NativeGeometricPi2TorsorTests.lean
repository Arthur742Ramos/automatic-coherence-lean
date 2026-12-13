module

public import Mathlib
public import AutomaticCoherence.NativeGeometricPi2Torsor

@[expose] public section

noncomputable section

/-!
# Tests for the `π₂`-torsor of parallel comparison classes

Each `example` instantiates an exported statement, so that weakening a statement (adding a
hypothesis, changing the acting group, dropping uniqueness) breaks this file.
-/

open CategoryTheory
open scoped Topology
namespace HigherLambdaModel.Lambda.ExtensionalKan.Pi2TorsorTests
open GeometricTrackClasses Pi2Torsor

universe u
variable {X : Type u} [TopologicalSpace X] {a b : X}

/-- The action is the explicit whiskering formula: compose at the target with the left-unitor
conjugate of `γ ▷ q`. -/
example {p q : Path a b} (γ : LoopPi2 a) (θ : PObj p ⟶ PObj q) :
    act γ θ = θ ≫ Groupoid.inv (classOf (Path.Homotopy.reflTrans q)) ≫
      horizontal γ.asHom (𝟙 (PObj q)) ≫ classOf (Path.Homotopy.reflTrans q) :=
  act_def γ θ

/-- It is an action, it is free, and it is transitive, on every comparison set. -/
example {p q : Path a b} (γ δ : LoopPi2 a) (θ θ' : PObj p ⟶ PObj q) :
    act 1 θ = θ ∧ act (γ * δ) θ = act γ (act δ θ) ∧ (act γ θ = θ → γ = 1) ∧
      ∃! g : LoopPi2 a, act g θ = θ' :=
  ⟨act_one θ, act_mul γ δ θ, act_free γ θ, existsUnique_act θ θ'⟩

/-- In particular the automorphism classes of the constant loop act simply transitively on the
automorphism classes of any path `q` out of `a` (the comparison set `q ⟶ q` is nonempty). -/
example (q : Path a b) : Function.Bijective (fun γ : LoopPi2 a => act γ (𝟙 (PObj q))) :=
  (refEquiv (𝟙 (PObj q))).bijective

/-- Changing the reference multiplies by the difference class. -/
example {p q : Path a b} (θ θ' : PObj p ⟶ PObj q) (γ : LoopPi2 a) :
    act γ θ' = act (γ * diff θ' θ) θ :=
  refEquiv_change θ θ' γ

/-- The acting group is Mathlib's `π_ 2 X a`, through an explicit group isomorphism. -/
example : π_ 2 X a ≃* LoopPi2 a := pi2MulEquiv a

example {p q : Path a b} (θ θ' : PObj p ⟶ PObj q) : ∃! g : π_ 2 X a, actPi2 g θ = θ' :=
  existsUnique_actPi2 θ θ'

/-- **Native form.** For a native Kan complex `K` and parallel native paths `p q`, Mathlib's
`π₂` of the carrier at `a` acts simply transitively on `VerticalClasses.Hom K p q`, and the
difference class of `[θ]` and `[η]` is trivial exactly when one native `Path3 η θ` exists. -/
example (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b} (η θ : K.Path2 p q) :
    (∃! g : π_ 2 _ (K.toSimplicialSet.realizedVertex a),
        g • VerticalClasses.ofPath2 K η = VerticalClasses.ofPath2 K θ) ∧
      (K.trackDiffPi2 (VerticalClasses.ofPath2 K θ) (VerticalClasses.ofPath2 K η) = 1 ↔
        Nonempty (K.Path3 η θ)) :=
  ⟨K.existsUnique_trackPi2Smul _ _, K.trackDiffPi2_eq_one_iff_path3 η θ⟩

/-- Native freeness and transitivity for `carrierPi2`, and the reference change. -/
example (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (x x' : VerticalClasses.Hom K p q) (γ : K.carrierPi2 a) :
    (γ • x = x → γ = 1) ∧ (∃ g : K.carrierPi2 a, g • x = x') ∧
      K.trackRefEquiv x' γ = K.trackRefEquiv x (γ * K.trackDiff x' x) :=
  ⟨K.trackSmul_free γ x, MulAction.exists_smul_eq _ x x', K.trackRefEquiv_change x x' γ⟩

/-- The native comparison set of a path with itself is parametrized by `π₂` of the carrier,
from the selected identity class. -/
example (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) :
    K.carrierPi2 a ≃ VerticalClasses.Hom K p p :=
  K.trackRefEquiv (VerticalClasses.identity K p)

/-- The action on representatives is read off from realized track classes. -/
example (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b} (γ : K.carrierPi2 a)
    (η θ : K.Path2 p q) :
    γ • VerticalClasses.ofPath2 K η = VerticalClasses.ofPath2 K θ ↔
      classOf (K.realizedPath2 θ) =
        classOf (K.realizedPath2 η) ≫ whiskerEnd (K.realizedEdge q) γ.asHom :=
  K.trackSmul_ofPath2_iff γ η θ

end HigherLambdaModel.Lambda.ExtensionalKan.Pi2TorsorTests

end
