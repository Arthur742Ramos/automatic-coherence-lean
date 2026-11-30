module

public import Mathlib
public import AutomaticCoherence.OrderedCylinderPresence

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrderedCylinderCertificate
universe u

theorem eligible_data {n : Nat} {s : Step} (h : eligible n s=true) :
    2 ≤ s.upper.length ∧ s.drop < s.upper.length ∧
    (∀ v∈s.upper, 0 < v ∧ v < base n+n+1) ∧
    ∀ (i j : Fin s.upper.length), i < j → ltCode n s.upper[i] s.upper[j]=true := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true'] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩
  intro i j hij
  have k := (h.2 i i.isLt j j.isLt).resolve_left (by simpa using hij)
  simpa [List.getElem?_eq_getElem, i.isLt,j.isLt] using k

def chartVertex {n : Nat} {s : Step} (h : eligible n s=true) (i : Fin s.upper.length) :
    Vertex n := ⟨s.upper[i],(eligible_data h).2.2.1 _ (List.getElem_mem _)⟩

theorem chartVertex_strict {n : Nat} {s : Step} (h : eligible n s=true) :
    StrictMono (chartVertex h) := by
  intro i j hij
  exact (ltCode_iff _ _).mp ((eligible_data h).2.2.2 i j hij)

def chartDim (s : Step) := s.upper.length-2

theorem chartLength {n : Nat} {s : Step} (h : eligible n s=true) :
    chartDim s+1+1=s.upper.length := by
  have := (eligible_data h).1
  unfold chartDim
  omega

def chartOrdinal {n : Nat} {s : Step} (h : eligible n s=true) :
    Fin (chartDim s+1+1) →o Vertex n where
  toFun i := chartVertex h (Fin.cast (chartLength h) i)
  monotone' := (chartVertex_strict h).monotone.comp (fun _ _ e => e)

theorem chartOrdinal_injective {n : Nat} {s : Step} (h : eligible n s=true) :
    Function.Injective (chartOrdinal h) := by
  intro x y e
  have he := (chartVertex_strict h).injective e
  exact Fin.ext (congrArg (fun i : Fin s.upper.length => i.val) he)

def cylinderChart {n : Nat} {s : Step} (h : eligible n s=true) :
    Δ[chartDim s+1] ⟶ orderedNerve.{u} (Vertex n) where
  app _ := ↾fun p => ULift.up ((chartOrdinal h).comp (stdSimplex.objEquiv p).toOrderHom)
  naturality _ _ _ := rfl

theorem cylinderChart_injective {n : Nat} {s : Step} (h : eligible n s=true) :
    ∀ a, Function.Injective ((cylinderChart.{u} h).app a) := by
  intro a p q e
  apply stdSimplex.objEquiv.injective
  ext i
  apply congrArg (fun x : Fin (chartDim s+1+1) => x.val)
  apply chartOrdinal_injective h
  exact congrFun (congrArg (fun (x : (orderedNerve.{u} (Vertex n)).obj a) =>
    (x.down : Fin (a.unop.len+1) → Vertex n)) e) i

end SSet.OrderedCylinderCertificate
