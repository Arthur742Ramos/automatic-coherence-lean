module

public import AutomaticCoherence.NativeOrdinaryPrismHorn
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

abbrev Prism (a : SimplexCategory) : SSet.{u} :=
  orderedNerve.{u} (Fin (a.len+1)×Fin 2)

def prismMap {a b : SimplexCategory} (f : a ⟶ b) : Prism.{u} a ⟶ Prism.{u} b :=
  orderedNerveMap ⟨fun p => (f.toOrderHom p.1,p.2),fun _ _ h => ⟨f.toOrderHom.monotone h.1,h.2⟩⟩

/-- The ordinary (unpinched) path object in actual standard-prism
presentation. Its operators precompose the true ordered ordinal product. -/
def pathObject (Y : SSet.{u}) : SSet.{u} where
  obj a := Prism.{u} a.unop ⟶ Y
  map f := ↾fun H => prismMap f.unop ≫ H
  map_id a := by
    ext H : 3
    have e : prismMap.{u} (𝟙 a.unop) = 𝟙 _ := rfl
    change prismMap (𝟙 a.unop) ≫ H = H
    rw [e,Category.id_comp]
  map_comp f g := by
    ext H : 3
    change prismMap (g.unop ≫ f.unop) ≫ H = prismMap g.unop ≫ (prismMap f.unop ≫ H)
    have e : prismMap.{u} (g.unop ≫ f.unop)=prismMap g.unop ≫ prismMap f.unop := rfl
    rw [e,Category.assoc]

def prismPoint (a : SimplexCategory) (s : Fin (a.len+1) →o Fin 2) :
    (Prism.{u} a).obj (op a) :=
  ULift.up ⟨fun i => (i,s i),fun _ _ h => ⟨h,s.monotone h⟩⟩

def timeConstant (a : SimplexCategory) (t : Fin 2) : Fin (a.len+1) →o Fin 2 :=
  ⟨fun _ => t,fun _ _ _ => le_rfl⟩

/-- Literal endpoint evaluation on the same original standard prism. -/
def eval (Y : SSet.{u}) (t : Fin 2) : pathObject Y ⟶ Y where
  app a := ↾fun H => H.app a (prismPoint a.unop (timeConstant a.unop t))
  naturality a b f := by
    ext H : 3
    exact ConcreteCategory.congr_hom (H.naturality f) (prismPoint a.unop (timeConstant a.unop t))

def projection {a b : SimplexCategory} (p : (Prism.{u} b).obj (op a)) : a ⟶ b :=
  Hom.mk ⟨fun i => (p.down i).1,fun _ _ h => (p.down.monotone h).1⟩

def time {a b : SimplexCategory} (p : (Prism.{u} b).obj (op a)) : Fin (a.len+1) →o Fin 2 :=
  ⟨fun i => (p.down i).2,fun _ _ h => (p.down.monotone h).2⟩

def zeroPrism (n : Nat) : Δ[n] ⟶ Prism.{u} (mk n) where
  app a := ↾fun x => (prismMap (stdSimplex.objEquiv x)).app a (prismPoint a.unop (timeConstant a.unop 0))
  naturality _ _ _ := rfl

/-- Characteristic map for an actual cell of the path object. -/
def mapOfCell (Y : SSet.{u}) (n : Nat) (G : Prism.{u} (mk n) ⟶ Y) : Δ[n] ⟶ pathObject Y where
  app _ := ↾fun x => prismMap (stdSimplex.objEquiv x) ≫ G
  naturality a b f := by
    ext x : 3
    change (prismMap (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map f x))) ≫ G =
      prismMap f.unop ≫ (prismMap (stdSimplex.objEquiv x) ≫ G)
    rw [←Category.assoc]
    rfl

theorem cell_eval_zero (Y : SSet.{u}) (n : Nat) (G : Prism.{u} (mk n) ⟶ Y) :
    mapOfCell Y n G ≫ eval Y 0 = zeroPrism n ≫ G := rfl

end SSet.OrdinaryKanMappingPath
