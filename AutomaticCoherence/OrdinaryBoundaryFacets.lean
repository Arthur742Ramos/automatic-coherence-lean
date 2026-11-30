module

public import Mathlib
public import AutomaticCoherence.NativeSkeletalBoundaryRLP

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet
open SimplexCategory
universe u

theorem ordinalFactor_through_omission {a : SimplexCategory} {n : Nat}
    (f : a⟶mk (n+1)) (i : Fin (n+2)) (avoid : ∀ k, f.toOrderHom k≠i) :
    ∃ g : a⟶mk n, g≫δ i=f := by
  let pick : Fin (a.len+1) → Fin (n+1) := fun k => (Fin.exists_succAbove_eq (avoid k)).choose
  have atK k : i.succAbove (pick k)=f.toOrderHom k := (Fin.exists_succAbove_eq (avoid k)).choose_spec
  have mon : Monotone pick := by
    intro x y e
    apply (Fin.succAboveOrderEmb i).le_iff_le.mp
    change i.succAbove (pick x) ≤ i.succAbove (pick y)
    rw [atK,atK]
    exact f.toOrderHom.monotone e
  refine ⟨Hom.mk ⟨pick,mon⟩,?_⟩
  apply Hom.ext; apply OrderHom.ext; funext k
  exact atK k

theorem ordinalFactor_unique {a : SimplexCategory} {n : Nat}
    {i : Fin (n+2)} {f g : a⟶mk n} (e : f≫δ i=g≫δ i) : f=g := by
  apply Hom.ext; apply OrderHom.ext; funext k
  apply (Fin.succAboveOrderEmb i).injective
  exact congrArg (fun h : a ⟶ mk (n+1) => h.toOrderHom k) e

theorem ordinalFactor_missed {a : SimplexCategory} {n : Nat}
    (g : a⟶mk n) (i : Fin (n+2)) (k : Fin (a.len+1)) :
    (g≫δ i).toOrderHom k≠i := Fin.succAbove_ne i _

theorem boundary_has_facet {a : SimplexCategoryᵒᵖ} {n : Nat}
    (x : (SSet.boundary.{u} (n+1)).toSSet.obj a) :
    ∃ i : Fin (n+2), ∃ g : a.unop⟶mk n, g≫δ i=stdSimplex.objEquiv x.val := by
  have e := x.property
  change ¬Function.Surjective (stdSimplex.objEquiv x.val).toOrderHom at e
  unfold Function.Surjective at e
  push_neg at e
  obtain ⟨i,h⟩ := e
  obtain ⟨g,gEq⟩ := ordinalFactor_through_omission (stdSimplex.objEquiv x.val) i h
  exact ⟨i,g,gEq⟩

/-- Literal codimension-two overlap of two different omitted facets.
No pointwise ordering choices or degeneracy exceptions enter. -/
theorem ordinalFacet_overlap {a : SimplexCategory} {m : Nat} {i j : Fin (m+3)}
    (lt : i < j) {G H : a⟶mk (m+1)} (E : G≫δ i=H≫δ j) :
    ∃ (i' j' : Fin (m+2)), i'.val=i.val ∧ j'.val=j.val-1 ∧
      ∃ k : a⟶mk m, k≫δ i'=H ∧ k≫δ j'=G := by
  let i' : Fin (m+2) := ⟨i.val,by have := j.isLt; change i.val < j.val at lt; omega⟩
  let j' : Fin (m+2) := ⟨j.val-1,by have := j.isLt; omega⟩
  have jc : j'.succ=j := by
    apply Fin.ext
    change j.val-1+1=j.val
    have h : i.val < j.val := lt
    omega
  have ic : i'.castSucc=i := rfl
  have IJ : i' ≤ j' := by change i.val ≤ j.val-1; have h : i.val < j.val := lt; omega
  have skip : j.succAbove i'=i := (Fin.succAbove_of_castSucc_lt _ _ (show i'.castSucc < j from lt)).trans ic
  have no (x : Fin (a.len+1)) : H.toOrderHom x≠i' := by
    intro e
    have r : (H≫δ j).toOrderHom x=i := by
      change j.succAbove (H.toOrderHom x)=i
      rw [e,skip]
    exact ordinalFactor_missed G i x (by rw [E]; exact r)
  obtain ⟨k,kh⟩ := ordinalFactor_through_omission H i' no
  refine ⟨i',j',rfl,rfl,k,kh,?_⟩
  apply ordinalFactor_unique (i:=i)
  rw [Category.assoc,←ic,←δ_comp_δ IJ,←Category.assoc,kh,ic,jc,←E]

end SSet
