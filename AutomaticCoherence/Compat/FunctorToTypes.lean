module

public import Mathlib

/-!
# Compatibility lemmas for functors to types

Older Mathlib provided `FunctorToTypes.map_comp_apply`, `FunctorToTypes.map_id_apply` and
`FunctorToTypes.naturality`. They were removed in favour of the general concrete-category
versions (`Functor.map_comp_apply`, `Functor.map_id_apply`, `NatTrans.naturality_apply`).
We restate them here, with their old argument conventions.
-/

@[expose] public section

namespace CategoryTheory.FunctorToTypes

universe w v u

variable {C : Type u} [Category.{v} C] (F G : C ⥤ Type w) {X Y Z : C}

theorem map_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (a : F.obj X) :
    (F.map (f ≫ g)) a = (F.map g) ((F.map f) a) := by
  simp

theorem map_id_apply (a : F.obj X) : (F.map (𝟙 X)) a = a := by
  simp

theorem naturality (σ : F ⟶ G) (f : X ⟶ Y) (x : F.obj X) :
    σ.app Y ((F.map f) x) = (G.map f) (σ.app X x) :=
  NatTrans.naturality_apply σ f x

end CategoryTheory.FunctorToTypes
