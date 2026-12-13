import NaturalCoherence.Recipes
import AutomaticCoherence.EqualDurationUnitalDecorated

/-!
# Strict naturality of the unital decorated structural witnesses

For a map `F : NKan.Hom K L` of native Kan complexes that commutes with faces, degeneracies and
the chosen fillers (for instance `ChosenKan.Hom.toN g` for a strict map `g` of chosen Kan
complexes), and for the representing data transported along `F`:

* `leftUnitorPath2_map`, `rightUnitorPath2_map`: the selected unitors are preserved (the other
  recipes are in `Recipes.lean`);
* `mapExpr`, `mapRoute`, `mapAction`, `mapDecorated`: words with labelled leaves and formal
  units, structural routes, parallel leaf actions and combined decorated routes are
  transported constructor by constructor (formal units stay formal units);
* `edge_map`, `selected_map`, `selectedLeaf_map`, `selectedDecorated_map`: the chosen edge of a
  word and the selected native 2-cell of every structural route, every leaf action and every
  combined decorated route of `L` at the transported data is, as a simplex, the image of the
  one of `K`.

So the structural witnesses are strictly natural, as simplices, once the chosen fillers and the
transported representing data are fixed. This does not say that the `Path3`s produced by the
classification theorem are natural: those are obtained by choice.
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda
open HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital

namespace NKan
open ExtensionalKan

variable {K L : NKan}

namespace Hom

variable (F : Hom K L)

section Unitors

variable {a b : K.Obj} {a' b' : L.Obj}

lemma leftUnitorPath2_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.leftUnitorPath2 p').simplex = F.map 2 (K.leftUnitorPath2 p).simplex := by
  change L.face 2 1 (L.fill (L.leftUnitorHorn p')) = F.map 2 (K.face 2 1 (K.fill (K.leftUnitorHorn p)))
  rw [F.map_face 2 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.leftUnitorHorn]
  split_ifs
  · exact F.reflPath2_map _ _ hp
  · exact F.sourceDegenerateTriangle_map _ _ hp
  · exact F.compTriangle_map _ _ _ _ (F.reflPath_map a a' ha) hp

lemma rightUnitorPath2_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.rightUnitorPath2 p').simplex = F.map 2 (K.rightUnitorPath2 p).simplex := by
  change L.face 2 1 (L.fill (L.rightUnitorHorn p')) =
    F.map 2 (K.face 2 1 (K.fill (K.rightUnitorHorn p)))
  rw [F.map_face 2 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.rightUnitorHorn]
  split_ifs
  · exact F.reflPath2_map _ _ (F.reflPath_map b b' hb)
  · exact F.reflPath2_map _ _ hp
  · exact F.compTriangle_map _ _ _ _ hp (F.reflPath_map b b' hb)

end Unitors

/-! ### Transport of words, routes, actions and decorated routes -/

def mapExpr : ∀ {a b : K.Obj}, Expr K a b → Expr L (F.obj a) (F.obj b)
  | _, _, .unit => .unit
  | _, _, .leaf p => .leaf (F.path p)
  | _, _, .node T U => .node (mapExpr T) (mapExpr U)

def mapRoute : ∀ {a b : K.Obj} {T U : Expr K a b}, Route T U → Route (F.mapExpr T) (F.mapExpr U)
  | _, _, _, _, .id T => .id (F.mapExpr T)
  | _, _, _, _, .trans R S => .trans (mapRoute R) (mapRoute S)
  | _, _, _, _, .symm R => .symm (mapRoute R)
  | _, _, _, _, .assoc L M N => .assoc (F.mapExpr L) (F.mapExpr M) (F.mapExpr N)
  | _, _, _, _, .left R N => .left (mapRoute R) (F.mapExpr N)
  | _, _, _, _, .right L R => .right (F.mapExpr L) (mapRoute R)
  | _, _, _, _, .unitL T => .unitL (F.mapExpr T)
  | _, _, _, _, .unitR T => .unitR (F.mapExpr T)

def mapAction : ∀ {a b : K.Obj} {T U : Expr K a b}, Action T U →
    Action (F.mapExpr T) (F.mapExpr U)
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .leaf η => .leaf (F.path2 η)
  | _, _, _, _, .node A B => .node (mapAction A) (mapAction B)

def mapDecorated {a b : K.Obj} : ∀ {T U : Expr K a b}, Decorated T U →
    Decorated (F.mapExpr T) (F.mapExpr U)
  | _, _, .structural R => .structural (F.mapRoute R)
  | _, _, .leaves A => .leaves (F.mapAction A)
  | _, _, .trans D E => .trans (mapDecorated D) (mapDecorated E)

theorem mapExpr_len {a b : K.Obj} (T : Expr K a b) : len (F.mapExpr T) = len T := by
  induction T with
  | unit => rfl
  | leaf p => rfl
  | node T U hT hU => exact congrArg₂ (· + ·) hT hU

/-! ### Strict naturality of the selected witnesses -/

theorem edge_map {a b : K.Obj} (T : Expr K a b) :
    (edge (F.mapExpr T)).simplex = F.map 1 (edge T).simplex := by
  induction T with
  | unit => exact F.reflPath_map _ _ rfl
  | leaf p => rfl
  | node T U hT hU => exact F.compPath_map _ _ _ _ hT hU

theorem selected_map {a b : K.Obj} {T U : Expr K a b} (R : Route T U) :
    (selected (F.mapRoute R)).simplex = F.map 2 (selected R).simplex := by
  induction R with
  | id T => exact F.reflPath2_map _ _ (F.edge_map T)
  | trans R S hR hS => exact F.transPath2_map _ _ _ _ rfl hR hS
  | @symm a b T U R hR => exact F.symmPath2_map _ _ rfl (F.edge_map T) hR
  | assoc L M N => exact F.associatorPath2_map _ _ _ _ _ _ (F.edge_map L) (F.edge_map M) (F.edge_map N)
  | @left a b c L L' R N hR =>
    exact F.whiskerRightPath2_map _ _ _ _ rfl (F.edge_map L) (F.edge_map L') hR (F.edge_map N)
  | @right a b c L N N' R hR =>
    exact F.whiskerLeftPath2_map _ _ _ _ (F.edge_map L) (F.edge_map N) (F.edge_map N') hR
  | unitL T => exact F.leftUnitorPath2_map _ _ rfl (F.edge_map T)
  | unitR T => exact F.rightUnitorPath2_map _ _ rfl (F.edge_map T)

theorem selectedLeaf_map {a b : K.Obj} {T U : Expr K a b} (A : Action T U) :
    (selectedLeaf (F.mapAction A)).simplex = F.map 2 (selectedLeaf A).simplex := by
  induction A with
  | unit => exact F.reflPath2_map _ _ (F.reflPath_map _ _ rfl)
  | leaf η => rfl
  | @node a b c L L' R R' A B hA hB =>
    exact F.transPath2_map _ _ _ _ rfl
      (F.whiskerRightPath2_map _ _ _ _ rfl (F.edge_map L) (F.edge_map L') hA (F.edge_map R))
      (F.whiskerLeftPath2_map _ _ _ _ (F.edge_map L') (F.edge_map R) (F.edge_map R') hB)

/-- **Strict naturality of every combined unital decorated structural witness.** -/
theorem selectedDecorated_map {a b : K.Obj} {T U : Expr K a b} (D : Decorated T U) :
    (selectedDecorated (F.mapDecorated D)).simplex = F.map 2 (selectedDecorated D).simplex := by
  induction D with
  | structural R => exact F.selected_map R
  | leaves A => exact F.selectedLeaf_map A
  | trans D E hD hE => exact F.transPath2_map _ _ _ _ rfl hD hE

end Hom
end NKan

namespace ChosenKan

variable {K L : ChosenKan.{0}} (g : K ⟶ L)

/-- For a strict map of chosen Kan complexes, every combined decorated structural witness at
the transported data is the image of the witness at the original data. -/
theorem selectedDecorated_strict {a b : K.toNKan.Obj} {T U : Expr K.toNKan a b}
    (D : Decorated T U) :
    (selectedDecorated ((Hom.toN g).mapDecorated D)).simplex =
      g.hom.app _ (selectedDecorated D).simplex :=
  (Hom.toN g).selectedDecorated_map D

end ChosenKan

end NaturalCoherence
