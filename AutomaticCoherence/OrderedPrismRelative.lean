module

public import Mathlib
public import AutomaticCoherence.OrderedPrismProjection

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory unitInterval
universe u
variable {P : Type} [PartialOrder P]

def prismOverFst (A : (orderedNerve.{u} P).Subcomplex) :
    (prismOver A).toSSet ⟶ A.toSSet where
  app a := ↾fun p => ⟨(prismFst P).app a p.val,p.property⟩
  naturality _ _ _ := rfl

private theorem mapped_comp_point {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : SSet.nnToTop.obj X) :
    SSet.nnToTop.map (f≫g) x=SSet.nnToTop.map g (SSet.nnToTop.map f x) := by
  rw [Functor.map_comp]
  rfl

theorem realizePrism_marked_evaluation {X : SSet.{u}}
    (A B : (orderedNerve.{u} P).Subcomplex) (inc : B ≤ A)
    (H : orderedNerve.{u} (P×Fin 2) ⟶ X) (g : B.toSSet ⟶ X)
    (marked : (prismOver B).ι ≫ H = prismOverFst B ≫ g)
    (t : I) (z : SSet.nnToTop.obj B.toSSet) :
    SSet.nnToTop.map H (realizePrism A (t,SSet.nnToTop.map (Subfunctor.homOfLe inc) z)) =
      SSet.nnToTop.map g z := by
  obtain ⟨q,hq⟩ := realizePrism_in_marked A B inc t z
  have first : SSet.nnToTop.map (prismOverFst B) q=z := by
    apply B.realization_injective
    rw [←mapped_comp_point]
    have eq : prismOverFst B ≫ B.ι = (prismOver B).ι ≫ prismFst P := rfl
    rw [eq,mapped_comp_point,hq,realizePrism_fst,←mapped_comp_point]
    rfl
  rw [←hq,←mapped_comp_point,marked,mapped_comp_point,first]

/-- An actual native prism with time-independent marked restriction
induces a continuous ordinary homotopy fixed pointwise on the entire
realization of that subcomplex. -/
theorem realizePrism_relative {X : SSet.{u}}
    (A B : (orderedNerve.{u} P).Subcomplex) (inc : B ≤ A)
    (H : orderedNerve.{u} (P×Fin 2) ⟶ X)
    (f₀ f₁ : A.toSSet ⟶ X) (g : B.toSSet ⟶ X)
    (bottom : A.ι ≫ OrdinalCarrierData.endpoint 0 ≫ H = f₀)
    (top : A.ι ≫ OrdinalCarrierData.endpoint 1 ≫ H = f₁)
    (marked : (prismOver B).ι ≫ H = prismOverFst B ≫ g) :
    Nonempty ((SSet.nnToTop.map f₀).hom.HomotopyRel (SSet.nnToTop.map f₁).hom
      (Set.range (SSet.nnToTop.map (Subfunctor.homOfLe inc)))) := by
  let R := (SSet.nnToTop.map H).hom.comp (realizePrism A)
  have h₀ (x : SSet.nnToTop.obj A.toSSet) : R (0,x)=SSet.nnToTop.map f₀ x := by
    change SSet.nnToTop.map H (realizePrism A (0,x))=_
    rw [show (0:I)=(if (0:Fin 2)=0 then 0 else 1) by rfl,realizePrism_end,
      ←mapped_comp_point,Category.assoc,bottom]
  have h₁ (x : SSet.nnToTop.obj A.toSSet) : R (1,x)=SSet.nnToTop.map f₁ x := by
    change SSet.nnToTop.map H (realizePrism A (1,x))=_
    rw [show (1:I)=(if (1:Fin 2)=0 then 0 else 1) by rfl,realizePrism_end,
      ←mapped_comp_point,Category.assoc,top]
  refine ⟨⟨⟨R,h₀,h₁⟩,?_⟩⟩
  intro t x hx
  obtain ⟨z,rfl⟩ := hx
  exact (realizePrism_marked_evaluation A B inc H g marked t z).trans
    ((realizePrism_marked_evaluation A B inc H g marked 0 z).symm.trans (h₀ _))

end SSet.OrderedPrismMass
