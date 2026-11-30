module

public import Mathlib
public import AutomaticCoherence.NativeGeometricFillerRoutes

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
open GeometricTrackClasses
variable {K : KanComplex}

/-- A change of leaf tracks at fixed tree shape, with all vertex
endpoints kept literal. These are arbitrary native 2-cells. -/
inductive LeafAction : ∀ {a b : K.Obj}, Tree K a b → Tree K a b → Type
  | leaf {a b} {p q : K.PathSpace a b} (η : K.Path2 p q) : LeafAction (.leaf p) (.leaf q)
  | node {a b c} {l l' : Tree K a b} {r r' : Tree K b c} :
      LeafAction l l' → LeafAction r r' → LeafAction (.node l r) (.node l' r')

def leafAction (F : NewFillers K) :
    ∀ {a b : K.Obj} {T U : Tree K a b}, LeafAction T U → K.Path2 (eval F T) (eval F U)
  | _,_,_,_,.leaf η => η
  | _,_,_,_,.node (r:=r) (l':=l') A B =>
    let η := F.path2 (leafAction F A)
    let θ := F.path2 (leafAction F B)
    F.path2Back (F.model.transPath2
      (F.model.whiskerRightPath2 η (F.path (eval F r)))
      (F.model.whiskerLeftPath2 (F.path (eval F l')) θ))

/-- The actual independent continuous track, obtained by using every
leaf track at the same homotopy time, and the spatial schedule of this
tree. No synthetic quotient-level operation substitutes for it. -/
noncomputable def geometricLeafTrack :
    ∀ {a b : K.Obj} {T U : Tree K a b}, LeafAction T U → (geom T).Homotopy (geom U)
  | _,_,_,_,.leaf η => K.realizedPath2 η
  | _,_,_,_,.node A B => (geometricLeafTrack A).hcomp (geometricLeafTrack B)

theorem leaf_action_transport (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b} (A : LeafAction T U) :
    v F T ≫ classOf (K.realizedPath2 (leafAction F A))=
      classOf (geometricLeafTrack A) ≫ v F U := by
  induction A with
  | leaf η =>
    change 𝟙 _ ≫ classOf (K.realizedPath2 η) = classOf (K.realizedPath2 η) ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
  | @node a b c l l' r r' A B ihA ihB =>
    let C := classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F r)))
    let D := classOf (K.realizedTriangleHomotopy (triangle F (eval F l') (eval F r')))
    have h := F.model.realized_horizontal_transport (F.path2 (leafAction F A)) (F.path2 (leafAction F B))
    change C ≫ classOf (K.realizedPath2 (leafAction F (.node A B))) =
      horizontal (classOf (K.realizedPath2 (leafAction F A))) (classOf (K.realizedPath2 (leafAction F B))) ≫ D at h
    change (horizontal (v F l) (v F r) ≫ C) ≫ _ =
      classOf ((geometricLeafTrack A).hcomp (geometricLeafTrack B)) ≫ (horizontal (v F l') (v F r') ≫ D)
    erw [Category.assoc,h,←Category.assoc,←horizontal_comp,ihA,ihB,horizontal_comp,classOf_hcomp,Category.assoc]

/-- Exact native leafwise gauge comparison, allowing a separate common
final vertical filling choice and arbitrary nonstructural leaf tracks. -/
theorem leaf_action_gauge (F G C : NewFillers K) {a b : K.Obj} {T U : Tree K a b} (A : LeafAction T U) :
    Nonempty (K.Path3
      (C.path2Back (C.model.transPath2 (C.path2 (leafAction F A)) (C.path2 (kappa F G U))))
      (C.path2Back (C.model.transPath2 (C.path2 (kappa F G T)) (C.path2 (leafAction G A))))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  have h := (classOf_eq_iff _ _).mpr
    (C.model.realized_vertical_transport (C.path2 (leafAction F A)) (C.path2 (kappa F G U)))
  have h' := (classOf_eq_iff _ _).mpr
    (C.model.realized_vertical_transport (C.path2 (kappa F G T)) (C.path2 (leafAction G A)))
  change _ = classOf (K.realizedPath2 (C.path2Back (C.model.transPath2
    (C.path2 (leafAction F A)) (C.path2 (kappa F G U))))) at h
  change _ = classOf (K.realizedPath2 (C.path2Back (C.model.transPath2
    (C.path2 (kappa F G T)) (C.path2 (leafAction G A))))) at h'
  rw [←h,←h']
  change classOf ((K.realizedPath2 (leafAction F A)).trans (K.realizedPath2 (kappa F G U))) =
    classOf ((K.realizedPath2 (kappa F G T)).trans (K.realizedPath2 (leafAction G A)))
  rw [classOf_trans,classOf_trans,kappa_transport,kappa_transport]
  apply (cancel_epi (v F T)).mp
  rw [←Category.assoc,leaf_action_transport,Category.assoc,←Category.assoc (v F U),
    Groupoid.comp_inv,Category.id_comp]
  conv_rhs =>
    simp only [Category.assoc]
    rw [←Category.assoc (v F T) (Groupoid.inv (v F T)),Groupoid.comp_inv,Category.id_comp,leaf_action_transport]

end HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
