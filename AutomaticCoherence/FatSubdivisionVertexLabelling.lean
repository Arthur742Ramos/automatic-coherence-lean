module

public import Mathlib
public import AutomaticCoherence.RegularFlagOriginalCarriers
public import AutomaticCoherence.BarycentricSubdivisionVertexStars

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

open private originalMonicCarrierLabel fatCellLabel_positiveChartAt from CompactFatCarrierSupport

/-- A positive fat normalization of any literal chart point chooses
one of that chart's actual monic original faces. -/
theorem fatCellLabel_face_of_characteristic (X : SSet.{u}) {d : Nat}
    (x : X.obj (op (mk d))) (q : (mk d).toTopObj) :
    FatCarrierFace (X.fatCellLabel (X.fatCharacteristic x q)) ⟨d,x⟩ := by
  obtain ⟨m,f,mono,p,qp,positive,_⟩ := barycentricPositiveFace q
  letI : Mono f := mono
  rw [←qp,←X.fatCharacteristic_mono_naturality f]
  let a : MonicCarrier X := ⟨op ⟨op (mk m),X.map f.op x⟩⟩
  have E : X.fatCellLabel (X.fatCharacteristic (X.map f.op x) p)=⟨m,X.map f.op x⟩ :=
    fatCellLabel_positiveChartAt X a p positive
  rw [E]
  exact ⟨f,mono,rfl⟩

/-- Genuine vertex choices for the entire actual barycentric source
subdivision. They work on every closed source cell and on every
original boundary face using the same vertex labels. Each set of
chosen labels lies in one actual target simplex at every point of
that source cell. The carrier control is literal: whenever a source
vertex lies geometrically in a marked original chart, its chosen
terminal label is a monic original face of that chart. -/
theorem fat_subdivision_vertex_labels (X : SSet.{u}) (n : Nat)
    (F : C((mk n).toTopObj,X.fatRealization)) :
    ∃ (k : Nat) (tag : ActiveVertex n (k+1) → RegularFlagFace X),
      (∀ (s : Finset (Fin (n+1))) (t : Finset (Label (Fin (n+1)) (k+1))),
        Descendant s (k+1) t → ∀ z ∈ standardCell n (k+1) t,
        ∃ (d : Nat) (G : (RegularSecondFlagNerve X).nonDegenerate d),
          ∀ v : ActiveVertex n (k+1), v.val∈t → tag v∈Set.range G.val.obj) ∧
      (∀ (v : ActiveVertex n (k+1)), FatCarrierFace (tag v).originalCell (X.fatCellLabel (F v.coord))) ∧
      (∀ (v : ActiveVertex n (k+1)) (d : Nat) (x : X.obj (op (mk d))) (q : (mk d).toTopObj),
        F v.coord=X.fatCharacteristic x q → FatCarrierFace (tag v).originalCell ⟨d,x⟩) := by
  let B := X.secondFlagOrderComplexHomeomorph
  let Binv : C(X.fatRealization,SSet.nnToTop.obj (RegularSecondFlagNerve X)) := ⟨B.symm,B.symm.continuous⟩
  let M : C((mk n).toTopObj,SSet.nnToTop.obj (RegularSecondFlagNerve X)) := Binv.comp F
  let U := nerveCoordinateOpenStar (RegularFlagFace X)
  obtain ⟨k,tag,h⟩ := exists_uniform_vertex_star_cover n M U
    (nerveCoordinateOpenStar_isOpen (RegularFlagFace X))
    (fun z => nerveCoordinateOpenStar_cover (RegularFlagFace X) (M z))
  have tagCell (v : ActiveVertex n (k+1)) :
      FatCarrierFace (tag v).originalCell (X.fatCellLabel (F v.coord)) := by
    obtain ⟨t,D,vt⟩ := v.property
    have V : M v.coord∈U (tag v) := h Finset.univ t D v vt v.coord (v.coord_mem vt)
    have H := X.regularSecond_star_originalFace (tag v) (M v.coord) V
    change FatCarrierFace (tag v).originalCell (X.fatCellLabel (B (B.symm (F v.coord)))) at H
    rw [B.apply_symm_apply] at H
    exact H
  refine ⟨k,tag,?_,tagCell,?_⟩
  · intro s t D z hz
    let V := {w | ∃ v : ActiveVertex n (k+1), v.val∈t ∧ tag v=w}
    have hV (w : RegularFlagFace X) (hw : w∈V) : M z∈U w := by
      rcases hw with ⟨v,hv,rfl⟩
      exact h s t D v hv z hz
    obtain ⟨d,G,g⟩ := X.regularSecondFlag_common_stars_actual_simplex V (M z) hV
    exact ⟨d,G,fun v hv => g ⟨v,hv,rfl⟩⟩
  · intro v d x q hq
    have h := tagCell v
    rw [hq] at h
    exact h.trans (X.fatCellLabel_face_of_characteristic x q)

end SSet
