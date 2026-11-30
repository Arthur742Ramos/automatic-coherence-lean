module

public import Mathlib
public import AutomaticCoherence.NerveCoordinateOpenStars

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

open private originalMonicCarrierLabel carrierOfFirstFlag from CompactFatCarrierSupport

/-- A vertex of the second order complex records an actual terminal
original fat carrier, not a type of ambient labels. -/
def RegularFlagFace.originalTerminal {X : SSet.{u}} (z : RegularFlagFace X) :
    MonicCarrier X :=
  z.val.occurrence.unop.2.obj (Fin.last z.val.dimension)

def RegularFlagFace.originalCell {X : SSet.{u}} (z : RegularFlagFace X) : X.FatCell :=
  originalMonicCarrierLabel X z.originalTerminal

/-- Literal incidence in the second complex induces an actual monic
ordinal restriction between its two terminal original labels. -/
theorem RegularFlagFace.originalCell_face {X : SSet.{u}} {a b : RegularFlagFace X}
    (ab : a≤b) : FatCarrierFace a.originalCell b.originalCell := by
  let N := FirstFlagNerve X
  let f : a.val ⟶ b.val := ab.some
  let g := carrierOrdinalMap f.val
  let F := b.val.occurrence.unop.2
  have label : N.map g.op F=a.val.occurrence.unop.2 := carrierOrdinalMap_label f.val
  let j := g.toOrderHom (Fin.last a.val.dimension)
  have e : F.obj j=a.originalTerminal :=
    congrArg (fun K : ComposableArrows (MonicCarrier X) a.val.dimension => K.obj (Fin.last a.val.dimension)) label
  let h : a.originalTerminal ⟶ b.originalTerminal :=
    eqToHom e.symm ≫ F.map (homOfLE (Fin.le_last j))
  refine ⟨carrierOrdinalMap h.val,h.property,?_⟩
  exact carrierOrdinalMap_label h.val

private theorem secondPositiveChart_originalCell (X : SSet.{u}) {n : Nat}
    (F : (RegularSecondFlagNerve X).nonDegenerate n) (p : (mk n).toTopObj)
    (pos : ∀ i, 0<p.val i) :
    X.fatCellLabel (X.secondFlagOrderComplexHomeomorph
      ((RegularSecondFlagNerve X).characteristicMapAt (mk n) F.val p)) =
    (F.val.obj (Fin.last n)).originalCell := by
  let N := FirstFlagNerve X
  let G := F.val ⋙ X.regularFlagFaceInclusion
  let z := F.val.obj (Fin.last n)
  rw [X.secondFlagOrderComplexHomeomorph_characteristic]
  dsimp only
  let w := monicFlagNestedCoordinates G p
  have nd : z.val.occurrence.unop.2 ∈ N.nonDegenerate z.val.dimension :=
    (monicFlag_nonDegenerate_iff_strict X z.val.occurrence.unop.2).mpr z.property
  let label : N.nonDegenerate z.val.dimension := ⟨z.val.occurrence.unop.2,nd⟩
  have wp : ∀ i, 0<w.val i := flagOccurrence_coordinate_positive G p pos
  change X.fatCellLabel (X.monicFlagFatHomeomorph (N.characteristicMapAt
    (mk z.val.dimension) label.val w))=_
  rw [X.fatCellLabel_from_firstFlag]
  have h : N.cellLabel (N.characteristicMapAt (mk z.val.dimension) label.val w) =
      (⟨z.val.dimension,label⟩ : InteriorCellLabel N) := by
    unfold cellLabel
    rw [N.interiorRepresentative_of_positive_nondegenerate label w wp]
  change carrierOfFirstFlag X (N.cellLabel (N.characteristicMapAt
    (mk z.val.dimension) label.val w))=_
  rw [h]
  rfl

/-- Every second-complex open-star choice retains an original face of
the very same actual positive fat cell at that point. No arbitrary
face representative is substituted for the original vertex. -/
theorem regularSecond_star_originalFace (X : SSet.{u}) (v : RegularFlagFace X)
    (q : SSet.nnToTop.obj (RegularSecondFlagNerve X))
    (h : q ∈ nerveCoordinateOpenStar (RegularFlagFace X) v) :
    FatCarrierFace v.originalCell (X.fatCellLabel (X.secondFlagOrderComplexHomeomorph q)) := by
  let N := RegularSecondFlagNerve X
  obtain ⟨n,F,p,rfl,pos⟩ := N.exists_positive_nondegenerate_characteristic_preimage q
  obtain ⟨i,hi⟩ := (nerveCoordinateOpenStar_positiveChart_iff (RegularFlagFace X) F.val p pos v).mp h
  rw [←hi,secondPositiveChart_originalCell X F p pos]
  exact RegularFlagFace.originalCell_face
    (leOfHom (F.val.map (homOfLE (Fin.le_last i))))

end SSet
