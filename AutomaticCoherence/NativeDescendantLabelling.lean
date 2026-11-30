module

public import Mathlib
public import AutomaticCoherence.OrderedDescendantSimplicialSet
public import AutomaticCoherence.NativeSingularFatTetrahedron

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
namespace SSet
universe u
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

/-- Take the literal last-vertex maps through both occurrence
subdivisions. This is an actual simplicial morphism to X, not a choice
of comparable labels on each tetrahedron independently. -/
noncomputable def secondFlagOriginalLastVertex (X : SSet.{u}) :
    RegularSecondFlagNerve X ⟶ X :=
  (X.regularSecondFlagNerveIso).hom ≫ X.regularSecondFlagSubcomplex.ι ≫
    (FirstFlagNerve X).monicCarrierLastVertex ≫ X.monicCarrierLastVertex

/-- A continuous actual fat filling provides entirely genuine
compatible source labels on a sufficiently fine finite ordered grid.
The simplicial map is not claimed to restrict to an unrefined boundary
label; the accompanying occurrence data supplies literal face
containment for that still-separate relative cancellation task. -/
theorem fat_has_native_descendant_labelling (X : SSet.{u}) (n : Nat)
    (F : C((SimplexCategory.mk n).toTopObj,X.fatRealization)) :
    ∃ (k : Nat) (tag : ActiveVertex n (k+1) → RegularFlagFace X),
      ∃ (L : orderedDescendantSSet.{u} n k (descendantTagVertexOrder tag) ⟶ RegularSecondFlagNerve X)
        (label : orderedDescendantSSet.{u} n k (descendantTagVertexOrder tag) ⟶ X),
      label=L≫X.secondFlagOriginalLastVertex ∧
      (∀ (a : SimplexCategoryᵒᵖ) (s : (orderedDescendantSSet.{u} n k (descendantTagVertexOrder tag)).obj a)
        (i : Fin (a.unop.len+1)), (L.app a s).obj i=tag (s.down.val i)) ∧
      Nonempty (∀ v : ActiveVertex n (k+1), FatControlledVertexOccurrence (F v.coord) (tag v)) := by
  obtain ⟨k,tag,common,occ⟩ := X.fat_subdivision_controlled_occurrences n F
  have C (t : Finset (Label (Fin (n+1)) (k+1))) (D : Descendant Finset.univ (k+1) t)
      (v w : ActiveVertex n (k+1)) (hv : v.val∈t) (hw : w.val∈t) :
      tag v ≤ tag w ∨ tag w ≤ tag v := by
    obtain ⟨d,G,g⟩ := common _ t D v.coord (v.coord_mem hv)
    obtain ⟨i,e⟩ := g v hv
    obtain ⟨j,f⟩ := g w hw
    have mono := (nondegenerate_regularFlag_order_strict X G).monotone
    rw [←e,←f]
    exact (le_total i j).imp (fun h => mono h) (fun h => mono h)
  let L := descendantTagSimplicialMap tag C
  refine ⟨k,tag,L,L≫X.secondFlagOriginalLastVertex,rfl,?_,occ⟩
  intro a s i
  rfl

end SSet
