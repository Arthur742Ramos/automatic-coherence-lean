module

public import Mathlib
public import AutomaticCoherence.OrderedCylinderExactHorn

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrderedCylinderCertificate
universe u

theorem chartRange_iff {n : Nat} {s : Step} (h : eligible n s=true)
    {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (Vertex n)).obj a) :
    p ∈ (SSet.Subcomplex.range (cylinderChart h)).obj a ↔
        subsetChain (vertexCodes p) s.upper=true := by
  change p∈Set.range ((cylinderChart h).app a) ↔ _
  rw [subsetChain_iff]
  constructor
  · rintro ⟨q,rfl⟩ v hv
    obtain ⟨j,hj⟩ := (chartCodes h q).mp hv
    rw [←hj]
    exact List.getElem_mem _
  · intro sub
    have anchors (i : Fin (a.unop.len+1)) :
        ∃ j : Fin (chartDim s+1+1), chartOrdinal h j=p.down i := by
      obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp
        (sub (p.down i).val (List.mem_ofFn.mpr ⟨i,rfl⟩))
      exact ⟨⟨j,(chartLength h).symm ▸ hj⟩,Subtype.ext e⟩
    let code : Fin (a.unop.len+1) → Fin (chartDim s+1+1) := fun i => (anchors i).choose
    have code_eq i : chartOrdinal h (code i)=p.down i := (anchors i).choose_spec
    have mon : Monotone code := by
      intro i j ij
      by_contra ne
      have lt := (chartVertex_strict h) (show Fin.cast (chartLength h) (code j) <
          Fin.cast (chartLength h) (code i) from lt_of_not_ge ne)
      change chartOrdinal h (code j) < chartOrdinal h (code i) at lt
      rw [code_eq,code_eq] at lt
      exact (not_lt_of_ge (p.down.monotone ij)) lt
    let f : a.unop ⟶ SimplexCategory.mk (chartDim s+1) :=
      SimplexCategory.Hom.mk ⟨code,mon⟩
    refine ⟨stdSimplex.objEquiv.symm f,?_⟩
    change ULift.up ((chartOrdinal h).comp
        (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm f)).toOrderHom)=p
    rw [Equiv.apply_symm_apply]
    apply ULift.ext
    ext i
    exact code_eq i

theorem attachedComplex_cons {n : Nat} {prior : List Step} {s : Step}
    (h : eligible n s=true) :
    attachedComplex.{u} n (s::prior) =
      attachedComplex n prior ⊔ SSet.Subcomplex.range (cylinderChart h) := by
  ext a p
  change present n (s::prior) (vertexCodes p)=true ↔
    present n prior (vertexCodes p)=true ∨ p∈(SSet.Subcomplex.range (cylinderChart h)).obj a
  rw [chartRange_iff h]
  simp only [present,List.any_cons,Bool.or_eq_true]
  tauto

/-- All checked steps interpret into a genuine oriented horn
filtration of native simplicial sets; degeneracies are included. -/
theorem validReverse_native {n : Nat} (prior todo : List Step)
    (h : validReverse n prior todo=true) :
    NativeHornFiltration (attachedComplex.{u} n prior)
      (attachedComplex n (todo.reverse++prior)) := by
  induction todo generalizing prior with
  | nil => exact .refl _
  | cons step rest ih =>
    have hv : hornIntersection n prior step=true ∧
      validReverse n (step::prior) rest=true := by simpa only [validReverse,Bool.and_eq_true] using h
    have he := (intersectionData hv.1).1.1
    have move : NativeHornFiltration (attachedComplex.{u} n prior)
        (attachedComplex n (step::prior)) := by
      rw [attachedComplex_cons he]
      exact .extend (.refl _) (missingIndex he) (cylinderChart he)
        (cylinderChart_injective he) (verifiedChartExactHorn hv.1)
    have concatenate {Y : SSet.{u}} {A B C : Y.Subcomplex}
        (bc : NativeHornFiltration B C) (ab : NativeHornFiltration A B) :
        NativeHornFiltration A C := by
      induction bc with
      | refl => exact ab
      | extend _ i c inject inter rec => exact .extend rec i c inject inter
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      concatenate (ih (step::prior) hv.2) move

end SSet.OrderedCylinderCertificate
