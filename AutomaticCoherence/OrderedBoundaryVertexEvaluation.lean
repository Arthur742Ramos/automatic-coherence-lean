module

public import Mathlib
public import AutomaticCoherence.CarrierOrdinalPrism

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

def orderedNerveVertex {P : Type} [PartialOrder P] (p : P) :
    (orderedNerve.{u} P).obj (op (mk 0)) :=
  ULift.up (OrderHom.const _ p)

private def orderedNerveEdge {P : Type} [PartialOrder P] {a b : P} (h : a ≤ b) :
    (orderedNerve.{u} P).obj (op (mk 1)) := ULift.up
  ⟨![a,b],by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    exact h⟩

private def boundaryVertexValue {m : Nat}
    (x : (SSet.boundary.{u} (m+1)).toSSet.obj (op (mk 0))) : Fin (m+2) :=
  stdSimplex.obj₀Equiv.{u} (n := m+1) x.val

/-- Every actual simplicial map from a small poset nerve into the
standard boundary has a monotone vertex label. This is deduced from
the genuine image of each ordered edge. -/
noncomputable def boundaryVertexOrderHom {P : Type} [PartialOrder P] {m : Nat}
    (F : orderedNerve.{u} P ⟶ (SSet.boundary.{u} (m+1)).toSSet) : P→o Fin (m+2) where
  toFun a := boundaryVertexValue (F.app _ (orderedNerveVertex.{u} a))
  monotone' a b h := by
    let w := orderedNerveEdge.{u} h
    let e := stdSimplex.objEquiv (F.app (op (mk 1)) w).val
    have atVertex (i : Fin 2) (x : P)
        (eq : (orderedNerve.{u} P).map (SimplexCategory.const (mk 0) (mk 1) i).op w =
          orderedNerveVertex.{u} x) :
        boundaryVertexValue (F.app _ (orderedNerveVertex.{u} x))=e.toOrderHom i := by
      rw [←eq]
      let g := SimplexCategory.const (mk 0) (mk 1) i
      have ne : F.app _ ((orderedNerve.{u} P).map g.op w) =
        (SSet.boundary.{u} (m+1)).toSSet.map g.op (F.app _ w) :=
        ConcreteCategory.congr_hom (F.naturality g.op) w
      change boundaryVertexValue (F.app _ ((orderedNerve.{u} P).map g.op w))=_
      rw [ne]
      rfl
    have fa : boundaryVertexValue (F.app _ (orderedNerveVertex.{u} a))=e.toOrderHom 0 :=
      atVertex 0 a (by rfl)
    have fb : boundaryVertexValue (F.app _ (orderedNerveVertex.{u} b))=e.toOrderHom 1 :=
      atVertex 1 b (by rfl)
    change boundaryVertexValue (F.app _ (orderedNerveVertex.{u} a))≤
      boundaryVertexValue (F.app _ (orderedNerveVertex.{u} b))
    rw [fa,fb]
    exact e.toOrderHom.monotone (Fin.zero_le _)

theorem orderedBoundary_app_vertex {P : Type} [PartialOrder P] {m : Nat}
    (F : orderedNerve.{u} P ⟶ (SSet.boundary.{u} (m+1)).toSSet)
    {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} P).obj a) (i : Fin (a.unop.len+1)) :
    (stdSimplex.objEquiv (F.app a p).val).toOrderHom i = boundaryVertexOrderHom F (p.down i) := by
  let g := SimplexCategory.const (mk 0) a.unop i
  have E : F.app _ ((orderedNerve.{u} P).map g.op p) =
    (SSet.boundary.{u} (m+1)).toSSet.map g.op (F.app _ p) :=
    ConcreteCategory.congr_hom (F.naturality g.op) p
  change boundaryVertexValue ((SSet.boundary.{u} (m+1)).toSSet.map g.op (F.app _ p)) =
    boundaryVertexValue (F.app _ ((orderedNerve.{u} P).map g.op p))
  rw [E]

end SSet
