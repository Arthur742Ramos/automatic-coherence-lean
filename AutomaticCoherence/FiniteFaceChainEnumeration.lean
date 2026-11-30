module

public import AutomaticCoherence.BarycentricSubdivisionCover
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {C : Finset (Finset ι)}
  (H : FaceChain s C)
include H

omit [DecidableEq ι] in
theorem faceChain_card_inj : Set.InjOn Finset.card (↑C : Set (Finset ι)) := by
  intro f hf g hg e
  rcases H.2.2 f hf g hg with h|h
  · exact Finset.eq_of_subset_of_card_le h (le_of_eq e.symm)
  · exact (Finset.eq_of_subset_of_card_le h (le_of_eq e)).symm

def faceChainSteps (C : Finset (Finset ι)) : Nat := C.card-1

omit [DecidableEq ι] in
private theorem faceChain_card_succ : C.card = faceChainSteps C+1 :=
  (Nat.sub_add_cancel (Finset.card_pos.mpr H.1)).symm

omit [DecidableEq ι] in
theorem faceChain_image_card :
    (C.image Finset.card).card = faceChainSteps C+1 := by
  rw [Finset.card_image_of_injOn (faceChain_card_inj H)]
  exact faceChain_card_succ H

noncomputable def orderedFaceSize :=
  (C.image Finset.card).orderEmbOfFin (faceChain_image_card H)

omit [DecidableEq ι] in
theorem exists_face_of_ordered_size (i : Fin (faceChainSteps C+1)) :
    ∃ f ∈ C, f.card = orderedFaceSize H i := by
  exact Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ (faceChain_image_card H) i)

/-- The canonical enumeration by strictly increasing cardinality of
the literal face subsets of any finite chain. -/
noncomputable def orderedFaces (i : Fin (faceChainSteps C+1)) : Finset ι :=
  (exists_face_of_ordered_size H i).choose

omit [DecidableEq ι] in
theorem orderedFaces_mem (i : Fin (faceChainSteps C+1)) : orderedFaces H i ∈ C :=
  (exists_face_of_ordered_size H i).choose_spec.1

omit [DecidableEq ι] in
theorem orderedFaces_card (i : Fin (faceChainSteps C+1)) :
    (orderedFaces H i).card = orderedFaceSize H i :=
  (exists_face_of_ordered_size H i).choose_spec.2

omit [DecidableEq ι] in
theorem orderedFaces_strict : StrictMono (orderedFaces H) := by
  intro i j ij
  have ch := H.2.2 (orderedFaces H i) (orderedFaces_mem H i)
    (orderedFaces H j) (orderedFaces_mem H j)
  have hcard : (orderedFaces H i).card < (orderedFaces H j).card := by
    rw [orderedFaces_card,orderedFaces_card]
    exact (orderedFaceSize H).strictMono ij
  rcases ch with h|h
  · exact lt_of_le_of_ne h (fun e => lt_irrefl _ (e ▸ hcard))
  · exact False.elim (hcard.not_ge (Finset.card_le_card h))

omit [DecidableEq ι] in
theorem orderedFaces_range : Set.range (orderedFaces H) = ↑C := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    exact orderedFaces_mem H i
  · intro hf
    have cf : f.card ∈ C.image Finset.card := Finset.mem_image.mpr ⟨f,hf,rfl⟩
    have mem : f.card ∈ Set.range (orderedFaceSize H) := by
      rw [orderedFaceSize, Finset.range_orderEmbOfFin]; exact cf
    obtain ⟨i,ei⟩ := mem
    exact ⟨i,faceChain_card_inj H (orderedFaces_mem H i) hf ((orderedFaces_card H i).trans ei)⟩

theorem orderedFaces_sum {M : Type*} [AddCommMonoid M] (f : Finset ι → M) :
    (∑ i, f (orderedFaces H i)) = ∑ a ∈ C, f a := by
  let inj := (orderedFaces_strict H).injective
  rw [←Finset.sum_image (f := f) (g := orderedFaces H) (fun _ _ _ _ e => inj e)]
  congr 1
  ext x
  have := Set.ext_iff.mp (orderedFaces_range H) x
  simp only [Set.mem_range, Finset.mem_coe] at this
  simpa only [Finset.mem_image,Finset.mem_univ,true_and] using this

end
end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
