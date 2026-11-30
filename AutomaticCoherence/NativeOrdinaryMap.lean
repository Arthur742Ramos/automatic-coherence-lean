module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.NativeOrdinaryBoundaryAdapter

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory
namespace NativeSimplicialMap
variable {S T R : SimplicialSet}

noncomputable def ordinaryApp (p : NativeSimplicialMap S T) (n : Nat)
    (x : S.ordinary.obj (op (SimplexCategory.mk n))) : T.ordinary.obj (op (SimplexCategory.mk n)) :=
  (T.ordinaryDegree n).symm (p.simplex n (S.ordinaryDegree n x))

theorem ordinaryApp_face (p : NativeSimplicialMap S T) (n : Nat) (i : Fin (n+2))
    (x : S.ordinary.obj (op (SimplexCategory.mk (n+1)))) :
    ordinaryApp p n (S.ordinary.map (δ i).op x)=
      T.ordinary.map (δ i).op (ordinaryApp p (n+1) x) := by
  apply (T.ordinaryDegree n).injective
  unfold ordinaryApp
  rw [Equiv.apply_symm_apply,T.ordinary_face,Equiv.apply_symm_apply,S.ordinary_face,p.face_comm]
  exact Nat.le_of_lt_succ i.isLt

theorem ordinaryApp_degen (p : NativeSimplicialMap S T) (n : Nat) (i : Fin (n+1))
    (x : S.ordinary.obj (op (SimplexCategory.mk n))) :
    ordinaryApp p (n+1) (S.ordinary.map (σ i).op x)=
      T.ordinary.map (σ i).op (ordinaryApp p n x) := by
  apply (T.ordinaryDegree (n+1)).injective
  unfold ordinaryApp
  rw [Equiv.apply_symm_apply,T.ordinary_degen,Equiv.apply_symm_apply,S.ordinary_degen,p.degen_comm]
  exact Nat.le_of_lt_succ i.isLt

local instance instNativeOrdinaryMapLocalC1 : SimplexCategoryGenRel.toSimplexCategory.IsEquivalence :=
  SimplexCategoryGenRel.canonical_isEquivalence

theorem ordinaryApp_natural (p : NativeSimplicialMap S T) {c d : SimplexCategory} (f : c⟶d)
    (x : S.ordinary.obj (op d)) :
    ordinaryApp p c.len (S.ordinary.map f.op x)=
      T.ordinary.map f.op (ordinaryApp p d.len x) := by
  induction c using SimplexCategory.rec
  induction d using SimplexCategory.rec
  let F := SimplexCategoryGenRel.toSimplexCategory
  let v : SimplexCategoryGenRel.mk _ ⟶ SimplexCategoryGenRel.mk _ := F.preimage f
  have eq : F.map v=f := F.map_preimage f
  rw [←eq]
  revert x
  let P : MorphismProperty SimplexCategoryGenRel := fun c d w =>
    ∀ x : S.ordinary.obj (op (F.obj d)),
      ordinaryApp p (F.obj c).len (S.ordinary.map (F.map w).op x)=
        T.ordinary.map (F.map w).op (ordinaryApp p (F.obj d).len x)
  have idp {k : ℕ} : P (𝟙 (SimplexCategoryGenRel.mk k)) := by
    intro x
    simp
  have mul {c d e : SimplexCategoryGenRel} (r : c⟶d) (s : d⟶e) (hr : P r) (hs : P s) : P (r≫s) := by
    intro x
    simp only [Functor.map_comp,op_comp,FunctorToTypes.map_comp_apply,ConcreteCategory.comp_apply]
    rw [hr,hs]
  have facep {k : ℕ} (i : Fin (k+2)) : P (SimplexCategoryGenRel.δ i) :=
    ordinaryApp_face p k i
  have degenp {k : ℕ} (i : Fin (k+1)) : P (SimplexCategoryGenRel.σ i) :=
    ordinaryApp_degen p k i
  exact SimplexCategoryGenRel.hom_induction P idp
    (fun r i ih => mul r _ ih (facep i)) (fun r i ih => mul r _ ih (degenp i)) v

/-- A genuinely natural ordinary map induced by the given native
simplicial map, matching every original degree, face, and degeneracy. -/
noncomputable def ordinary (p : NativeSimplicialMap S T) : S.ordinary⟶T.ordinary where
  app a := ↾fun x => ordinaryApp p a.unop.len x
  naturality _ _ f := by ext x; exact ordinaryApp_natural p f.unop x

theorem ordinary_degree (p : NativeSimplicialMap S T) (n : Nat)
    (x : S.ordinary.obj (op (SimplexCategory.mk n))) :
    T.ordinaryDegree n (p.ordinary.app _ x)=p.simplex n (S.ordinaryDegree n x) :=
  Equiv.apply_symm_apply _ _

theorem ordinary_id (S : SimplicialSet) : (NativeSimplicialMap.id S).ordinary=𝟙 S.ordinary := by
  apply NatTrans.ext; funext a; ext x
  exact Equiv.symm_apply_apply _ _

theorem ordinary_comp (f : NativeSimplicialMap S T) (g : NativeSimplicialMap T R) :
    (g.comp f).ordinary=f.ordinary≫g.ordinary := by
  apply NatTrans.ext; funext a; ext x
  change (R.ordinaryDegree a.unop.len).symm (g.simplex _ (f.simplex _ (S.ordinaryDegree _ x))) =
    (R.ordinaryDegree a.unop.len).symm (g.simplex _ (T.ordinaryDegree _
      ((T.ordinaryDegree a.unop.len).symm (f.simplex _ (S.ordinaryDegree _ x)))))
  rw [Equiv.apply_symm_apply]

theorem boundaryLifts_of_ordinary_rlp (p : NativeSimplicialMap S T)
    (h : ∀ n, HasLiftingProperty (SSet.boundary n).ι p.ordinary) :
    NativeBoundary.Lifts p :=
  nativeBoundaryLifts_of_ordinary p p.ordinary p.ordinary_degree h

end NativeSimplicialMap
end HigherLambdaModel.Lambda.ExtensionalKan
