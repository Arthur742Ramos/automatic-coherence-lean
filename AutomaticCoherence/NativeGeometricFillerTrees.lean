module

public import Mathlib
public import AutomaticCoherence.NativeGeometricHorizontalTransport
public import AutomaticCoherence.NativeChangeOfFillersLocal

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrackClasses

namespace FillerTrees

variable {K : KanComplex}

/-- Nonempty planar binary trees over typed original edges. -/
inductive Tree (K : KanComplex) : K.Obj → K.Obj → Type
  | leaf {a b} (p : K.PathSpace a b) : Tree K a b
  | node {a b c} : Tree K a b → Tree K b c → Tree K a c

def chosen (K : KanComplex) : NewFillers K := ⟨K.fill,K.fill_spec⟩

def eval (F : NewFillers K) : ∀ {a b : K.Obj}, Tree K a b → K.PathSpace a b
  | _,_,.leaf p => p
  | _,_,.node l r => F.pathBack (F.model.compPath (F.path (eval F l)) (F.path (eval F r)))

noncomputable def geom : ∀ {a b : K.Obj}, Tree K a b →
    Path (K.realizedVertex a) (K.realizedVertex b)
  | _,_,.leaf p => K.realizedEdge p
  | _,_,.node l r => (geom l).trans (geom r)

/-- Actual selected triangle for F, retyped in the equal underlying K. -/
def triangle (F : NewFillers K)
    {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    K.Triangle p (F.pathBack (F.model.compPath (F.path p) (F.path q))) q :=
  let T := F.model.compTriangle (F.path p) (F.path q)
  ⟨T.simplex,T.face0,T.face1,T.face2⟩

@[simp] theorem original_triangle (F : NewFillers K)
    {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    F.triangle (triangle F p q)=F.model.compTriangle (F.path p) (F.path q) := rfl

/-- Selected χ with F supplying the comparison horn but both original
chosen composition triangles held as its literal outer faces. -/
def chi (F G : NewFillers K)
    {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    K.Path2 (F.pathBack (F.model.compPath (F.path p) (F.path q)))
      (G.pathBack (G.model.compPath (G.path p) (G.path q))) :=
  F.path2Back (F.model.trianglePath2 (F.triangle (triangle F p q)) (F.triangle (triangle G p q)))

noncomputable def v (F : NewFillers K) : ∀ {a b : K.Obj} (T : Tree K a b),
    PObj (geom T) ⟶ PObj (K.realizedEdge (eval F T))
  | _,_,.leaf p => 𝟙 (PObj (K.realizedEdge p))
  | _,_,.node l r => horizontal (v F l) (v F r) ≫
      classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F r)))

/-- The original recursive κ, using the same F for both the horizontal
formation and the vertical pasting with the terminal comparison. -/
def kappa (F G : NewFillers K) : ∀ {a b : K.Obj} (T : Tree K a b), K.Path2 (eval F T) (eval G T)
  | _,_,.leaf p => K.reflPath2 p
  | _,_,.node l r =>
    let η := F.path2 (kappa F G l)
    let θ := F.path2 (kappa F G r)
    let H := F.model.transPath2 (F.model.whiskerRightPath2 η (F.path (eval F r)))
      (F.model.whiskerLeftPath2 (F.path (eval G l)) θ)
    F.path2Back (F.model.transPath2 H (F.path2 (chi F G (eval G l) (eval G r))))

/-- Changing fillers does not change the projected geometric square of
an already-specified 2-simplex. -/
theorem realized_path2_same (F : NewFillers K) {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) : F.model.realizedPath2 (F.path2 η)=K.realizedPath2 η := rfl

theorem realized_triangle_same (F : NewFillers K)
    {a b c : K.Obj} {p : K.PathSpace a b} {q : K.PathSpace b c} {m : K.PathSpace a c}
    (T : K.Triangle p m q) : F.model.realizedTriangleHomotopy (F.triangle T)=K.realizedTriangleHomotopy T := rfl

theorem chi_transport (F G : NewFillers K)
    {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    classOf (K.realizedPath2 (chi F G p q)) =
      Groupoid.inv (classOf (K.realizedTriangleHomotopy (triangle F p q))) ≫
        classOf (K.realizedTriangleHomotopy (triangle G p q)) :=
  F.model.realized_triangle_comparison_transport _ _

/-- The recursive original κ is exactly the difference of the
two tree evaluations in unchanged geometric traversal coordinates. -/
theorem kappa_transport (F G : NewFillers K) {a b : K.Obj} (T : Tree K a b) :
    classOf (K.realizedPath2 (kappa F G T))=Groupoid.inv (v F T) ≫ v G T := by
  induction T with
  | leaf p =>
    change classOf (K.realizedPath2 (K.reflPath2 p))=Groupoid.inv (𝟙 _) ≫ 𝟙 _
    rw [K.realized_identity_transport,classOf_refl,←Category.id_comp (Groupoid.inv (𝟙 _)),Groupoid.comp_inv]
    rw [Category.id_comp]
  | node l r ihl ihr =>
    let η := F.path2 (kappa F G l)
    let θ := F.path2 (kappa F G r)
    let H := F.model.transPath2 (F.model.whiskerRightPath2 η (F.path (eval F r)))
      (F.model.whiskerLeftPath2 (F.path (eval G l)) θ)
    let X := F.path2 (chi F G (eval G l) (eval G r))
    let C := classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F r)))
    let D := classOf (K.realizedTriangleHomotopy (triangle F (eval G l) (eval G r)))
    let E := classOf (K.realizedTriangleHomotopy (triangle G (eval G l) (eval G r)))
    have hc : classOf (F.model.realizedPath2 (F.model.transPath2 H X)) =
        classOf (F.model.realizedPath2 H) ≫ classOf (F.model.realizedPath2 X) := by
      rw [←(classOf_eq_iff _ _).mpr (F.model.realized_vertical_transport H X),classOf_trans]
    have hh := F.model.realized_horizontal_transport η θ
    change C ≫ classOf (F.model.realizedPath2 H) =
      horizontal (classOf (K.realizedPath2 (kappa F G l))) (classOf (K.realizedPath2 (kappa F G r))) ≫ D at hh
    have hx : classOf (F.model.realizedPath2 X)=Groupoid.inv D ≫ E :=
      chi_transport F G (eval G l) (eval G r)
    change classOf (F.model.realizedPath2 (F.model.transPath2 H X))=
      Groupoid.inv (horizontal (v F l) (v F r) ≫ C) ≫ (horizontal (v G l) (v G r) ≫ E)
    rw [hc]
    erw [hx]
    apply (cancel_epi (horizontal (v F l) (v F r) ≫ C)).mp
    have h₀ :
        (horizontal (v F l) (v F r) ≫ C) ≫ classOf (F.model.realizedPath2 H) =
          horizontal (v G l) (v G r) ≫ D := by
      erw [Category.assoc,hh,←Category.assoc,←horizontal_comp,ihl,ihr,
        ←Category.assoc (v F l),←Category.assoc (v F r),
        Groupoid.comp_inv,Groupoid.comp_inv,Category.id_comp,Category.id_comp]
      rfl
    erw [←Category.assoc,h₀,Category.assoc,←Category.assoc D,Groupoid.comp_inv,Category.id_comp]
    erw [←Category.assoc (horizontal (v F l) (v F r) ≫ C),Groupoid.comp_inv,Category.id_comp]
    rfl

/-- The independent reference track can be placed in front of both
tree coordinates without changing κ. In particular this applies to
the same reference schedule in both filler implementations. -/
theorem kappa_transport_after_common_reference (F G : NewFillers K)
    {a b : K.Obj} (T : Tree K a b)
    {ref : Path (K.realizedVertex a) (K.realizedVertex b)} (r : PObj ref ⟶ PObj (geom T)) :
    classOf (K.realizedPath2 (kappa F G T))=
      Groupoid.inv (r ≫ v F T) ≫ (r ≫ v G T) := by
  apply (cancel_epi (r ≫ v F T)).mp
  rw [kappa_transport,Category.assoc,←Category.assoc (v F T),Groupoid.comp_inv,Category.id_comp,
    ←Category.assoc (r ≫ v F T),Groupoid.comp_inv,Category.id_comp]

/-- The three-filler cocycle in the original native simplex language,
allowing an independently supplied choice for the final vertical composite. -/
theorem kappa_cocycle (F G H C : NewFillers K) {a b : K.Obj} (T : Tree K a b) :
    Nonempty (K.Path3
      (C.path2Back (C.model.transPath2 (C.path2 (kappa F G T)) (C.path2 (kappa G H T))))
      (kappa F H T)) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  have hv := (classOf_eq_iff _ _).mpr
    (C.model.realized_vertical_transport (C.path2 (kappa F G T)) (C.path2 (kappa G H T)))
  change classOf ((K.realizedPath2 (kappa F G T)).trans (K.realizedPath2 (kappa G H T))) =
    classOf (K.realizedPath2
      (C.path2Back (C.model.transPath2 (C.path2 (kappa F G T)) (C.path2 (kappa G H T))))) at hv
  rw [←hv,classOf_trans,kappa_transport,kappa_transport,kappa_transport,Category.assoc,
    ←Category.assoc (v G T),Groupoid.comp_inv,Category.id_comp]

theorem kappa_identity (F : NewFillers K) {a b : K.Obj} (T : Tree K a b) :
    Nonempty (K.Path3 (kappa F F T) (K.reflPath2 (eval F T))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  exact (classOf_eq_iff _ _).mp (by
    rw [kappa_transport,K.realized_identity_transport,classOf_refl,Groupoid.inv_comp])

end FillerTrees
end HigherLambdaModel.Lambda.ExtensionalKan
