import HigherLambdaModel.Lambda.ExtensionalKanCore
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-! The repository's native simplicial operators bind to the exact Mathlib
generators-and-relations simplex presentation. This does not assert that its
canonical functor to the ordinary simplex category is an equivalence. -/

open CategoryTheory Opposite

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The native in-range face and degeneracy actions on free generators. -/
def SimplicialSet.onFreeQuiver (S : SimplicialSet) : FreeSimplexQuiver ⥤q (Type)ᵒᵖ where
  obj x := op (S.Simplex x.len)
  map f := match f with
    | @FreeSimplexQuiver.Hom.δ n i => Quiver.Hom.op (X := S.Simplex (n+1)) (Y := S.Simplex n) (S.face n i.val)
    | @FreeSimplexQuiver.Hom.σ n i => Quiver.Hom.op (X := S.Simplex n) (Y := S.Simplex (n+1)) (S.degen n i.val)

/-- The native operators therefore define a contravariant functor on the
presentation by generators and relations, without adding simplicial laws. -/
def SimplicialSet.onPresentation (S : SimplicialSet) : SimplexCategoryGenRel ⥤ (Type)ᵒᵖ :=
  CategoryTheory.Quotient.lift _ (Paths.lift S.onFreeQuiver)
    (fun _ _ _ _ h => by
      apply Quiver.Hom.unop_inj
      funext x
      cases h with
      | @δ_comp_δ n i j H =>
        simp only [Functor.map_comp, Paths.of, Paths.lift_toPath,
          SimplicialSet.onFreeQuiver, unop_comp, Quiver.Hom.unop_op, types_comp_apply]
        exact S.face_face n x (i:=i.val) (j:=j.val) (by exact H) (by have := j.isLt; omega)
      | @δ_comp_σ_of_le n i j H =>
        simp only [Functor.map_comp, Paths.of, Paths.lift_toPath,
          SimplicialSet.onFreeQuiver, unop_comp, Quiver.Hom.unop_op, types_comp_apply]
        simpa only [Nat.add_sub_cancel] using
          S.face_degen_lt n x (i:=i.val) (j:=j.val+1) (by change i.val ≤ j.val at H; omega)
            (by have := j.isLt; omega)
      | @δ_comp_σ_self n i =>
        simp only [Functor.map_comp, Paths.of, Paths.lift_toPath,
          SimplicialSet.onFreeQuiver, unop_comp, Quiver.Hom.unop_op, types_comp_apply]
        cases n with
        | zero =>
          have hi : i.val=0 := by have := i.isLt; omega
          change S.face 0 i.val (S.degen 0 i.val x) = x
          rw [hi]
          exact S.face_degen0_eq x
        | succ n =>
          exact S.face_degen_eq n x (i:=i.val) (by have := i.isLt; omega)
      | @δ_comp_σ_succ n i =>
        simp only [Functor.map_comp, Paths.of, Paths.lift_toPath,
          SimplicialSet.onFreeQuiver, unop_comp, Quiver.Hom.unop_op, types_comp_apply]
        cases n with
        | zero =>
          have hi : i.val=0 := by have := i.isLt; omega
          change S.face 0 (i.val+1) (S.degen 0 i.val x) = x
          rw [hi]
          exact S.face_degen0_succ x
        | succ n =>
          exact S.face_degen_succ n x (i:=i.val) (by have := i.isLt; omega)
      | @δ_comp_σ_of_gt n i j H =>
        simp only [Functor.map_comp, Paths.of, Paths.lift_toPath,
          SimplicialSet.onFreeQuiver, unop_comp, Quiver.Hom.unop_op, types_comp_apply]
        simpa only [Nat.add_sub_cancel] using
          S.face_degen_gt n x (i:=i.val+1) (j:=j.val)
            (by change j.val < i.val at H; omega) (by have := i.isLt; omega)
      | @σ_comp_σ n i j H =>
        simp only [Functor.map_comp, Paths.of, Paths.lift_toPath,
          SimplicialSet.onFreeQuiver, unop_comp, Quiver.Hom.unop_op, types_comp_apply]
        exact (S.degen_degen n x (i:=i.val) (j:=j.val) (by exact H) (by have := j.isLt; omega)).symm)

abbrev SimplicialSet.presheafOnPresentation (S : SimplicialSet) :
    SimplexCategoryGenRelᵒᵖ ⥤ Type :=
  S.onPresentation.leftOp

/-- Passage to the ordinary Mathlib SSet interface, conditional on the
canonical presentation acting as an equivalence. This instance is not
provided by the pinned Mathlib presentation files. -/
noncomputable def SimplicialSet.toMathlibSSet (S : SimplicialSet)
    [SimplexCategoryGenRel.toSimplexCategory.IsEquivalence] : SSet :=
  SimplexCategoryGenRel.toSimplexCategory.asEquivalence.inverse.op ⋙ S.presheafOnPresentation

end HigherLambdaModel.Lambda.ExtensionalKan
