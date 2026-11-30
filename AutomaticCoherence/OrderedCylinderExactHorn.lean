module

public import Mathlib
public import AutomaticCoherence.OrderedCylinderCharts

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrderedCylinderCertificate
universe u

def missingIndex {n : Nat} {s : Step} (h : eligible n s=true) : Fin (chartDim s+1+1) :=
  ⟨s.drop, (chartLength h).symm ▸ (eligible_data h).2.1⟩

theorem facetCodes {n : Nat} {s : Step} (h : eligible n s=true)
    (j : Fin (chartDim s+1+1)) {v : Nat} :
    v ∈ s.upper.eraseIdx j.val ↔
      ∃ i : Fin (chartDim s+1+1), i≠j ∧ (chartOrdinal h i).val=v := by
  rw [List.mem_eraseIdx_iff_getElem]
  constructor
  · rintro ⟨i,hi,ne,e⟩
    exact ⟨⟨i,(chartLength h).symm ▸ hi⟩,fun q => ne (congrArg Fin.val q),e⟩
  · rintro ⟨i,ne,e⟩
    exact ⟨i.val,chartLength h ▸ i.isLt,fun q => ne (Fin.ext q),e⟩

theorem chartCodes {n : Nat} {s : Step} (h : eligible n s=true)
    {a : SimplexCategoryᵒᵖ} (p : (Δ[chartDim s+1] : SSet.{u}).obj a) {v : Nat} :
    v ∈ vertexCodes ((cylinderChart h).app a p) ↔
     ∃ i : Fin (a.unop.len+1), (chartOrdinal h ((stdSimplex.objEquiv p).toOrderHom i)).val=v :=
  List.mem_ofFn

theorem hornSlots {m : Nat} (i : Fin (m+1))
    {a : SimplexCategoryᵒᵖ} (p : (Δ[m] : SSet.{u}).obj a) :
    p ∈ (SSet.horn m i).obj a ↔
      ∃ j : Fin (m+1), j≠i ∧
        ∀ k : Fin (a.unop.len+1), (stdSimplex.objEquiv p).toOrderHom k ≠ j := by
  cases a using Opposite.rec
  rename_i o
  cases o using SimplexCategory.rec
  simp [SSet.horn_eq_iSup, stdSimplex.mem_face_iff]

theorem intersectionData {n : Nat} {prior : List Step} {s : Step}
    (valid : hornIntersection n prior s=true) :
    (eligible n s=true ∧ present n prior (s.upper.eraseIdx s.drop)=false) ∧
    ((List.range s.upper.length).all
      (fun j => j == s.drop || present n prior (s.upper.eraseIdx j)))=true := by
  simpa only [hornIntersection,Bool.and_eq_true,Bool.not_eq_true'] using valid

theorem verifiedChartExactHorn {n : Nat} {prior : List Step} {s : Step}
    (valid : hornIntersection n prior s=true) :
    let h : eligible n s=true := (intersectionData valid).1.1
    ∀ a p, (cylinderChart.{u} h).app a p ∈ (attachedComplex n prior).obj a ↔
       p ∈ (SSet.horn (chartDim s+1) (missingIndex h)).obj a := by
  dsimp
  intro a p
  have valid' := intersectionData valid
  have h : eligible n s=true := valid'.1.1
  change present n prior (vertexCodes ((cylinderChart h).app a p))=true ↔ _
  rw [hornSlots]
  have absent : present n prior (s.upper.eraseIdx s.drop)=false :=
    valid'.1.2
  have other (j : Fin (chartDim s+1+1)) (ne : j≠missingIndex h) :
      present n prior (s.upper.eraseIdx j.val)=true := by
    have q := List.all_eq_true.mp valid'.2 j.val
      (List.mem_range.mpr (chartLength h ▸ j.isLt))
    rw [Bool.or_eq_true] at q
    apply q.resolve_left
    simp only [beq_iff_eq]
    exact fun eq => ne (Fin.ext eq)
  constructor
  · intro old
    by_contra hn
    push_neg at hn
    have subset : ∀ v∈s.upper.eraseIdx s.drop, v∈vertexCodes ((cylinderChart h).app a p) := by
      intro v hv
      obtain ⟨j,ne,e⟩ := (facetCodes h (missingIndex h)).mp hv
      obtain ⟨k,hk⟩ := hn j ne
      exact (chartCodes h p).mpr ⟨k,by rw [hk,e]⟩
    have contradict := present_mono subset old
    rw [absent] at contradict
    cases contradict
  · rintro ⟨j,ne,omitted⟩
    apply present_mono _ (other j ne)
    intro v hv
    obtain ⟨k,hk⟩ := (chartCodes h p).mp hv
    exact (facetCodes h j).mpr ⟨_,omitted k,hk⟩

end SSet.OrderedCylinderCertificate
