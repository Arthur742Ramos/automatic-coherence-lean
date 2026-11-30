module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- For an actual flag of simplices, keep each ordinal occurrence and
not just the relation in the face poset. -/
def carrierOrdinalMap {X : SSet.{u}} {x y : X.Elementsᵒᵖ} (f : x ⟶ y) :
    x.unop.1.unop ⟶ y.unop.1.unop :=
  f.unop.hom.unop

theorem carrierOrdinalMap_label {X : SSet.{u}} {x y : X.Elementsᵒᵖ} (f : x ⟶ y) :
    X.map (carrierOrdinalMap f).op y.unop.2 = x.unop.2 :=
  f.unop.map_val

theorem carrierOrdinalMap_comp {X : SSet.{u}} {x y z : X.Elementsᵒᵖ}
    (f : x ⟶ y) (g : y ⟶ z) :
    carrierOrdinalMap (f ≫ g) = carrierOrdinalMap f ≫ carrierOrdinalMap g := rfl

def edgeOfFlag {X : SSet.{u}} {n : Nat} (F : ComposableArrows (X.Elementsᵒᵖ) n)
    {i j : Fin (n+1)} (h : i≤j) : (F.obj i).unop.1.unop ⟶ (F.obj j).unop.1.unop :=
  carrierOrdinalMap (F.map (homOfLE h))

private theorem edgeOfFlag_comp {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (X.Elementsᵒᵖ) n) {i j l : Fin (n+1)}
    (ij : i≤j) (jl : j≤l) :
    edgeOfFlag F (ij.trans jl) = edgeOfFlag F ij ≫ edgeOfFlag F jl := by
  unfold edgeOfFlag
  rw [show homOfLE (ij.trans jl) = homOfLE ij ≫ homOfLE jl by subsingleton,
    Functor.map_comp,carrierOrdinalMap_comp]

/-- The last vertex of every carrier in a flag, read in the actual
terminal carrier of that flag via its literal ordinal morphisms.
These vertices are monotone even when some labels repeat. -/
def flagVertexMap {X : SSet.{u}} {n : Nat} (F : ComposableArrows (X.Elementsᵒᵖ) n) :
    mk n ⟶ (F.obj (Fin.last n)).unop.1.unop :=
  SimplexCategory.Hom.mk {
    toFun i := (edgeOfFlag F (Fin.le_last i)).toOrderHom
      (Fin.last (F.obj i).unop.1.unop.len)
    monotone' := by
      intro i j le
      change (edgeOfFlag F (Fin.le_last i)).toOrderHom (Fin.last (F.obj i).unop.1.unop.len) ≤
        (edgeOfFlag F (Fin.le_last j)).toOrderHom (Fin.last (F.obj j).unop.1.unop.len)
      rw [show edgeOfFlag F (Fin.le_last i) =
          edgeOfFlag F le ≫ edgeOfFlag F (Fin.le_last j) from edgeOfFlag_comp F le (Fin.le_last j)]
      exact (edgeOfFlag F (Fin.le_last j)).toOrderHom.monotone (Fin.le_last _) }

private theorem edgeOfFlag_whisker {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (X.Elementsᵒᵖ) b.len)
    {i j : Fin (a.len+1)} (h : i≤j) :
    edgeOfFlag ((SimplexCategory.toCat.map φ).toFunctor ⋙ F) h =
      edgeOfFlag F (φ.toOrderHom.monotone h) := rfl

private theorem flagVertexMap_naturality {X : SSet.{u}} {a b : SimplexCategory}
    (φ : a ⟶ b) (F : ComposableArrows (X.Elementsᵒᵖ) b.len) :
    flagVertexMap ((SimplexCategory.toCat.map φ).toFunctor ⋙ F) ≫ edgeOfFlag F (Fin.le_last (φ.toOrderHom (Fin.last a.len))) =
      φ ≫ flagVertexMap F := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  have h := edgeOfFlag_comp F (φ.toOrderHom.monotone (Fin.le_last i))
    (Fin.le_last (φ.toOrderHom (Fin.last a.len)))
  change (edgeOfFlag F (Fin.le_last (φ.toOrderHom (Fin.last a.len)))).toOrderHom
    ((edgeOfFlag ((SimplexCategory.toCat.map φ).toFunctor ⋙ F) (Fin.le_last i)).toOrderHom
      (Fin.last (F.obj (φ.toOrderHom i)).unop.1.unop.len)) =
    (edgeOfFlag F (Fin.le_last (φ.toOrderHom i))).toOrderHom
      (Fin.last (F.obj (φ.toOrderHom i)).unop.1.unop.len)
  rw [edgeOfFlag_whisker]
  exact (congrArg (fun g => g.toOrderHom (Fin.last (F.obj (φ.toOrderHom i)).unop.1.unop.len)) h).symm

private theorem map_map_of_comp_eq (X : SSet.{u}) {A B C D : SimplexCategory}
    {u' : A ⟶ B} {w : B ⟶ C} {φ : A ⟶ D} {t : D ⟶ C} (h : u' ≫ w = φ ≫ t)
    (v : X.obj (op C)) :
    X.map u'.op (X.map w.op v) = X.map φ.op (X.map t.op v) := by
  rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, ← op_comp, ← op_comp, h]

/-- The genuine last-vertex simplicial map from the nerve of the
category of actual simplex occurrences. Keeping ordinal maps makes
this well-defined across all faces, degeneracies and identified
carrier occurrences. No arbitrary choice of occurrence is used. -/
def carrierFlagLastVertex (X : SSet.{u}) : CategoryTheory.nerve (X.Elementsᵒᵖ) ⟶ X where
  app n := ↾fun F => X.map (flagVertexMap F).op (F.obj (Fin.last n.unop.len)).unop.2
  naturality {a b} f := by
    ext F
    let φ := f.unop
    let G : ComposableArrows (X.Elementsᵒᵖ) b.unop.len := (SimplexCategory.toCat.map φ).toFunctor ⋙ F
    let p := edgeOfFlag F (Fin.le_last (φ.toOrderHom (Fin.last b.unop.len)))
    have h := flagVertexMap_naturality φ F
    have label :
        X.map p.op (F.obj (Fin.last a.unop.len)).unop.2 =
          (G.obj (Fin.last b.unop.len)).unop.2 :=
      carrierOrdinalMap_label (F.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last b.unop.len)))))
    change X.map (flagVertexMap G).op (G.obj (Fin.last b.unop.len)).unop.2 =
      X.map f (X.map (flagVertexMap F).op (F.obj (Fin.last a.unop.len)).unop.2)
    rw [←label]
    exact map_map_of_comp_eq X h _

/-- The monotone inclusion of an initial ordinal segment. -/
def prefixMap {m n : Nat} (h : m≤n) : mk m ⟶ mk n :=
  mkHom (Fin.castLEOrderEmb (Nat.succ_le_succ h)).toOrderHom

theorem prefixMap_id {n : Nat} : prefixMap (le_rfl : n≤n) = 𝟙 (mk n) := rfl

theorem prefixMap_comp {a b c : Nat} (ab : a≤b) (bc : b≤c) :
    prefixMap ab ≫ prefixMap bc = prefixMap (ab.trans bc) := rfl

/-- Every original simplex has a canonical prefix flag of actual
occurrences, including when some prefixes are degenerate. -/
def prefixFlag (X : SSet.{u}) {n : Nat} (x : X.obj (op (mk n))) :
    ComposableArrows (X.Elementsᵒᵖ) n where
  obj i := op (X.elementsMk (op (mk i.val))
    (X.map (prefixMap (Nat.le_of_lt_succ i.isLt)).op x))
  map {i j} f := by
    let ab : i.val≤j.val := leOfHom f
    let ni : i.val≤n := Nat.le_of_lt_succ i.isLt
    let nj : j.val≤n := Nat.le_of_lt_succ j.isLt
    refine (Functor.Elements.homMk (prefixMap ab).op ?_).op
    change X.map (prefixMap ab).op (X.map (prefixMap nj).op x) = X.map (prefixMap ni).op x
    rw [←FunctorToTypes.map_comp_apply,←op_comp,prefixMap_comp]
  map_id _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (by rfl))
  map_comp _ _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (by rfl))

/-- Every original simplex is recovered by applying the actual
last-vertex map to its prefix flag. This proves degreewise surjectivity,
not a simplicial section that would preserve its entire boundary. -/
theorem carrierFlagLastVertex_prefix (X : SSet.{u}) {n : Nat}
    (x : X.obj (op (mk n))) :
    (X.carrierFlagLastVertex.app (op (mk n))) (prefixFlag X x) = x := by
  change X.map (flagVertexMap (prefixFlag X x)).op
    ((prefixFlag X x).obj (Fin.last n)).unop.2 = x
  have f : flagVertexMap (prefixFlag X x) = 𝟙 (mk n) := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    rfl
  change X.map (flagVertexMap (prefixFlag X x)).op (X.map (prefixMap (le_rfl : n≤n)).op x) = x
  rw [f,prefixMap_id]
  rw [op_id,FunctorToTypes.map_id_apply]
  exact FunctorToTypes.map_id_apply X x


end SSet
