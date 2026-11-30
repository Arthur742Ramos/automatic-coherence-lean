module

public import AutomaticCoherence.NativeGeometricTriangleComparison
public import Mathlib

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrackClasses
variable {X : Type*} [TopologicalSpace X] {a b c : X}

noncomputable def horizontalFunctor (a b c : X) :
    FundamentalGroupoid (Path a b) × FundamentalGroupoid (Path b c) ⥤
      FundamentalGroupoid (Path a c) :=
  FundamentalGroupoidFunctor.prodToProdTop (TopCat.of (Path a b)) (TopCat.of (Path b c)) ⋙
    FundamentalGroupoid.fundamentalGroupoidFunctor.map
      (TopCat.ofHom ⟨fun p : Path a b × Path b c => p.1.trans p.2, Path.continuous_trans⟩)

noncomputable def horizontal {p p' : Path a b} {q q' : Path b c}
    (h : PObj p ⟶ PObj p') (k : PObj q ⟶ PObj q') :
    PObj (p.trans q) ⟶ PObj (p'.trans q') :=
  (horizontalFunctor a b c).map (X := (PObj p,PObj q)) (Y := (PObj p',PObj q')) (h,k)

@[simp] theorem classOf_hcomp {p p' : Path a b} {q q' : Path b c}
    (H : p.Homotopy p') (J : q.Homotopy q') :
    classOf (H.hcomp J)=horizontal (classOf H) (classOf J) := by
  change Quotient.mk _ (asPath (H.hcomp J)) =
    Quotient.mk _ ((asPath H).prod (asPath J) |>.map Path.continuous_trans)
  apply congrArg (Quotient.mk _)
  apply Path.ext
  funext t
  apply Path.ext
  funext u
  change (H.hcomp J) (t,u)=((H.eval t).trans (J.eval t)) u
  rw [Path.Homotopy.hcomp_apply,Path.trans_apply]

@[simp] theorem horizontal_id (p : Path a b) (q : Path b c) :
    horizontal (𝟙 (PObj p)) (𝟙 (PObj q)) = 𝟙 (PObj (p.trans q)) :=
  (horizontalFunctor a b c).map_id (PObj p,PObj q)

theorem horizontal_comp {p p' p'' : Path a b} {q q' q'' : Path b c}
    (h : PObj p ⟶ PObj p') (h' : PObj p' ⟶ PObj p'')
    (k : PObj q ⟶ PObj q') (k' : PObj q' ⟶ PObj q'') :
    horizontal (h ≫ h') (k ≫ k') = horizontal h k ≫ horizontal h' k' :=
  (horizontalFunctor a b c).map_comp
    (X := (PObj p,PObj q)) (Y := (PObj p',PObj q')) (Z := (PObj p'',PObj q'')) (h,k) (h',k')

theorem horizontal_inverse {p p' : Path a b} {q q' : Path b c}
    (h : PObj p ⟶ PObj p') (k : PObj q ⟶ PObj q') :
    horizontal (Groupoid.inv h) (Groupoid.inv k) = Groupoid.inv (horizontal h k) := by
  apply (cancel_epi (horizontal h k)).mp
  rw [Groupoid.comp_inv,←horizontal_comp,Groupoid.comp_inv,Groupoid.comp_inv,horizontal_id]

end HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrackClasses
