module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.FatChartOccurrence

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

/-- A global source-vertex tag stores one literal ordinal position of
its target carrier in the positive normalization of the source image.
It is not re-selected separately for the different marked charts. -/
structure FatControlledVertexOccurrence {X : SSet.{u}}
    (z : X.fatRealization) (v : RegularFlagFace X) where
  ord : SimplexCategory.mk v.originalCell.1 ⟶ SimplexCategory.mk (X.fatCellLabel z).1
  mono : Mono ord
  label : X.map ord.op (X.fatCellLabel z).2=v.originalCell.2

namespace FatControlledVertexOccurrence
variable {X : SSet.{u}} {z : X.fatRealization} {v : RegularFlagFace X}

theorem exists_of_face (h : FatCarrierFace v.originalCell (X.fatCellLabel z)) :
    Nonempty (FatControlledVertexOccurrence z v) := by
  obtain ⟨f,fm,l⟩ := h
  exact ⟨⟨f,fm,l⟩⟩

noncomputable def inOriginalChart (V : FatControlledVertexOccurrence z v)
    {n : Nat} {x : X.obj (op (SimplexCategory.mk n))} {p : (SimplexCategory.mk n).toTopObj}
    (occ : FatChartOccurrence (X.fatInteriorEquiv.symm z) x p) :
    SimplexCategory.mk v.originalCell.1 ⟶ SimplexCategory.mk n :=
  V.ord≫occ.ord

theorem inOriginalChart_mono (V : FatControlledVertexOccurrence z v)
    {n : Nat} {x : X.obj (op (SimplexCategory.mk n))} {p : (SimplexCategory.mk n).toTopObj}
    (occ : FatChartOccurrence (X.fatInteriorEquiv.symm z) x p) :
    Mono (V.inOriginalChart occ) := by
  letI : Mono V.ord := V.mono
  letI : Mono occ.ord := occ.mono
  unfold inOriginalChart
  exact @mono_comp _ _ _ _ _ _ V.mono _ occ.mono

theorem inOriginalChart_label (V : FatControlledVertexOccurrence z v)
    {n : Nat} {x : X.obj (op (SimplexCategory.mk n))} {p : (SimplexCategory.mk n).toTopObj}
    (occ : FatChartOccurrence (X.fatInteriorEquiv.symm z) x p) :
    X.map (V.inOriginalChart occ).op x=v.originalCell.2 := by
  erw [inOriginalChart,op_comp,FunctorToTypes.map_comp_apply,occ.label]
  exact V.label

/-- Despite repeated local labels, the emitted ordinal positions on
two incident original charts are the same after literal face gluing. -/
theorem inOriginalChart_alongFace (V : FatControlledVertexOccurrence z v)
    {m n : Nat} {x : X.obj (op (SimplexCategory.mk n))} {p : (SimplexCategory.mk m).toTopObj}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) [Mono f]
    (a : FatChartOccurrence (X.fatInteriorEquiv.symm z) (X.map f.op x) p)
    (b : FatChartOccurrence (X.fatInteriorEquiv.symm z) x (toTopMap f p)) :
    V.inOriginalChart b=V.inOriginalChart a≫f := by
  unfold inOriginalChart
  erw [FatChartOccurrence.exact_positions_alongFace f a b,Category.assoc]
  rfl

end FatControlledVertexOccurrence

/-- A global tag per actual domain vertex, one literal carrier
occurrence per tag, and a common genuine target chain on every closed
source cell. The chart-compatibility theorem above is independent of
any ambiguity between coincident fat labels. -/
theorem fat_subdivision_controlled_occurrences (X : SSet.{u}) (n : Nat)
    (F : C((mk n).toTopObj,X.fatRealization)) :
    ∃ (k : Nat) (tag : ActiveVertex n (k+1) → RegularFlagFace X),
      (∀ (s : Finset (Fin (n+1))) (t : Finset (Label (Fin (n+1)) (k+1))),
        Descendant s (k+1) t → ∀ z ∈ standardCell n (k+1) t,
        ∃ (d : Nat) (G : (RegularSecondFlagNerve X).nonDegenerate d),
          ∀ v : ActiveVertex n (k+1), v.val∈t → tag v∈Set.range G.val.obj) ∧
      Nonempty (∀ v : ActiveVertex n (k+1), FatControlledVertexOccurrence (F v.coord) (tag v)) := by
  obtain ⟨k,tag,common,carrier,_⟩ := X.fat_subdivision_vertex_labels n F
  exact ⟨k,tag,common,⟨fun v => Classical.choice (FatControlledVertexOccurrence.exists_of_face (carrier v))⟩⟩

end SSet
