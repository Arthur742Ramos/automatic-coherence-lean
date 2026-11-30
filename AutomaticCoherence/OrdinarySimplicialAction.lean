module

public import AutomaticCoherence.PresentationEquivalence
public import AutomaticCoherence.HigherLambdaModel.Lambda.NativeSimplexPresentation
public import Mathlib

@[expose] public section

/-! The exact native HigherLambdaModel face/degen data give an ordinary
Mathlib simplicial set, with a degreewise equivalence retrieving each of
the original face and degeneracy operators. No comparison axiom assumed. -/

open CategoryTheory Opposite

namespace HigherLambdaModel.Lambda.ExtensionalKan

local instance instOrdinarySimplicialActionLocalC1 : SimplexCategoryGenRel.toSimplexCategory.IsEquivalence :=
  SimplexCategoryGenRel.canonical_isEquivalence

noncomputable def SimplicialSet.ordinary (S : SimplicialSet) : SSet :=
  S.toMathlibSSet

noncomputable def SimplicialSet.ordinaryComparison (S : SimplicialSet) :
    (SimplexCategoryGenRel.toSimplexCategory.op ⋙ S.ordinary) ≅ S.presheafOnPresentation := by
  let e := SimplexCategoryGenRel.toSimplexCategory.asEquivalence
  let P := S.presheafOnPresentation
  change (e.functor.op ⋙ (e.inverse.op ⋙ P)) ≅ P
  exact (Functor.associator e.functor.op e.inverse.op P).symm ≪≫
    Functor.isoWhiskerRight (Functor.opComp e.functor e.inverse).symm P ≪≫
    Functor.isoWhiskerRight (NatIso.op e.unitIso) P ≪≫ Functor.leftUnitor P

noncomputable def SimplicialSet.ordinaryDegree (S : SimplicialSet) (n : Nat) :
    S.ordinary.obj (op (SimplexCategory.mk n)) ≃ S.Simplex n :=
  ((S.ordinaryComparison).app (op (SimplexCategoryGenRel.mk n))).toEquiv

theorem SimplicialSet.ordinary_face (S : SimplicialSet) (n : Nat) (i : Fin (n+2))
    (x : S.ordinary.obj (op (SimplexCategory.mk (n+1)))) :
    S.ordinaryDegree n (S.ordinary.map (SimplexCategory.δ i).op x) =
      S.face n i.val (S.ordinaryDegree (n+1) x) := by
  have h := S.ordinaryComparison.hom.naturality (SimplexCategoryGenRel.δ i).op
  exact ConcreteCategory.congr_hom h x

theorem SimplicialSet.ordinary_degen (S : SimplicialSet) (n : Nat) (i : Fin (n+1))
    (x : S.ordinary.obj (op (SimplexCategory.mk n))) :
    S.ordinaryDegree (n+1) (S.ordinary.map (SimplexCategory.σ i).op x) =
      S.degen n i.val (S.ordinaryDegree n x) := by
  have h := S.ordinaryComparison.hom.naturality (SimplexCategoryGenRel.σ i).op
  exact ConcreteCategory.congr_hom h x

end HigherLambdaModel.Lambda.ExtensionalKan
