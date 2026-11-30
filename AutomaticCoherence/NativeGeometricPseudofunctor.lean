module

public import AutomaticCoherence.GeometricPathBicategory
public import AutomaticCoherence.NativeGeometricHorizontalTransport
public import Mathlib

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrack GeometricTrackClasses

noncomputable section
variable (K : KanComplex)

local instance instNativeGeometricPseudofunctorLocal1 : Bicategory (NativeBigroupoidObj K) := K.nativeBicategory
local instance instNativeGeometricPseudofunctorLocalC1 {X : Type*} [TopologicalSpace X] : Bicategory (GeometricPathVertex X) := pathBicategory X

def targetObj (a : NativeBigroupoidObj K) : GeometricPathVertex K.realization :=
  ⟨K.toSimplicialSet.realizedVertex a.vertex⟩

def idComparison (a : NativeBigroupoidObj K) :
    PObj (K.realizedEdge (K.reflPath a.vertex)) ≅ PObj (Path.refl (targetObj K a).point) :=
  eqToIso (congrArg PObj (K.realizedRefl a.vertex))

def compComparison {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    PObj (K.realizedEdge (K.compPath p q)) ≅ PObj ((K.realizedEdge p).trans (K.realizedEdge q)) :=
  (geomIso (classOf (K.realizedCompHomotopy p q))).symm

theorem left_at_eq {X : Type*} [TopologicalSpace X] {a b : X}
    (e : Path a a) (p : Path a b) (he : e=Path.refl a) :
    horizontal (eqToHom (congrArg PObj he)) (𝟙 (PObj p)) ≫
      classOf (Path.Homotopy.reflTrans p)=classOf (leftUnitAt e p he) := by
  subst e
  rw [eqToHom_refl,horizontal_id,Category.id_comp]
  rfl

theorem right_at_eq {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (e : Path b b) (he : e=Path.refl b) :
    horizontal (𝟙 (PObj p)) (eqToHom (congrArg PObj he)) ≫
      classOf (Path.Homotopy.transRefl p)=classOf (rightUnitAt p e he) := by
  subst e
  rw [eqToHom_refl,horizontal_id,Category.id_comp,rightUnitAt_refl]

/-- The actual realization comparison is a bundled pseudofunctor:
the local functor is the endpoint-relative class map, its compositor
is the inverse chosen triangle class, and its unit is the strict
degenerate-edge equality. -/
def KanComplex.geometricPseudofunctor :
    Pseudofunctor (NativeBigroupoidObj K) (GeometricPathVertex K.realization) where
  obj := targetObj K
  map := fun {_ _} p => PObj (K.realizedEdge p)
  map₂ := fun {_ _ _ _} η => K.geometricLocalImage η
  map₂_id p := K.geometricLocalImage_identity p
  map₂_comp η θ := K.geometricLocalImage_comp η θ
  mapId a := idComparison K a
  mapComp p q := compComparison K p q
  map₂_whisker_left := by
    intro a b c r p q η
    refine Quotient.inductionOn η ?_
    intro t
    change classOf (K.realizedPath2 (K.whiskerLeftPath2 r t)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy r p)) ≫
        horizontal (𝟙 (PObj (K.realizedEdge r))) (classOf (K.realizedPath2 t)) ≫
          classOf (K.realizedCompHomotopy r q)
    apply (cancel_epi (classOf (K.realizedCompHomotopy r p))).mp
    erw [←Category.assoc,Groupoid.comp_inv,Category.id_comp,K.realized_left_whisker_transport]
  map₂_whisker_right := by
    intro a b c p q η s
    refine Quotient.inductionOn η ?_
    intro t
    change classOf (K.realizedPath2 (K.whiskerRightPath2 t s)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy p s)) ≫
        horizontal (classOf (K.realizedPath2 t)) (𝟙 (PObj (K.realizedEdge s))) ≫
          classOf (K.realizedCompHomotopy q s)
    apply (cancel_epi (classOf (K.realizedCompHomotopy p s))).mp
    erw [←Category.assoc,Groupoid.comp_inv,Category.id_comp,K.realized_right_whisker_transport]
  map₂_associator := by
    intro a b c d p q r
    let A := classOf (Path.Homotopy.transAssoc (K.realizedEdge p) (K.realizedEdge q) (K.realizedEdge r))
    let C := classOf (K.realizedCompHomotopy p q)
    let D := classOf (K.realizedCompHomotopy (K.compPath p q) r)
    let E := classOf (K.realizedCompHomotopy q r)
    let F := classOf (K.realizedCompHomotopy p (K.compPath q r))
    let R := 𝟙 (PObj (K.realizedEdge r))
    let P := 𝟙 (PObj (K.realizedEdge p))
    change classOf (K.realizedPath2 (K.associatorPath2 p q r)) =
      Groupoid.inv D ≫ horizontal (Groupoid.inv C) R ≫ A ≫ horizontal P E ≫ F
    apply (cancel_epi (horizontal C R ≫ D)).mp
    have h := K.realized_associator_transport p q r
    dsimp only at h
    simp only [classOf_hcomp,classOf_refl] at h
    change (horizontal C R ≫ D) ≫ classOf (K.realizedPath2 (K.associatorPath2 p q r)) =
      (A ≫ horizontal P E) ≫ F at h
    rw [h,Category.assoc]
    conv_rhs =>
      rw [Category.assoc (horizontal C R) D,←Category.assoc D,Groupoid.comp_inv,Category.id_comp,
        ←Category.assoc (horizontal C R),←horizontal_comp,Groupoid.comp_inv]
    simp only [R,Category.id_comp,horizontal_id]
  map₂_left_unitor := by
    intro a b p
    change classOf (K.realizedPath2 (K.leftUnitorPath2 p)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy (K.reflPath a.vertex) p)) ≫
        horizontal (eqToHom (congrArg PObj (K.realizedRefl a.vertex))) (𝟙 (PObj (K.realizedEdge p))) ≫
          classOf (Path.Homotopy.reflTrans (K.realizedEdge p))
    rw [left_at_eq]
    apply (cancel_epi (classOf (K.realizedCompHomotopy (K.reflPath a.vertex) p))).mp
    rw [←Category.assoc,Groupoid.comp_inv,Category.id_comp]
    exact K.realized_left_unitor_transport p
  map₂_right_unitor := by
    intro a b p
    change classOf (K.realizedPath2 (K.rightUnitorPath2 p)) =
      Groupoid.inv (classOf (K.realizedCompHomotopy p (K.reflPath b.vertex))) ≫
        horizontal (𝟙 (PObj (K.realizedEdge p))) (eqToHom (congrArg PObj (K.realizedRefl b.vertex))) ≫
          classOf (Path.Homotopy.transRefl (K.realizedEdge p))
    rw [right_at_eq]
    apply (cancel_epi (classOf (K.realizedCompHomotopy p (K.reflPath b.vertex)))).mp
    rw [←Category.assoc,Groupoid.comp_inv,Category.id_comp]
    exact K.realized_right_unitor_transport p

end
end HigherLambdaModel.Lambda.ExtensionalKan
