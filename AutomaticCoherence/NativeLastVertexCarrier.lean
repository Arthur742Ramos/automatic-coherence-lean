module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.SingularUnitExactNativeGrid

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

/-- Every output simplex of the two actual last-vertex maps is a
literal ordinal restriction of the ambient terminal original carrier.
The ordinal map may be noninjective, as is necessary for degeneracies. -/
theorem secondFlagOriginalLastVertex_factors_terminal (X : SSet.{u}) {d : Nat}
    (C : ComposableArrows (RegularFlagFace X) d) :
    let v := C.obj (Fin.last d)
    ∃ f : mk d ⟶ mk v.originalCell.1,
      X.secondFlagOriginalLastVertex.app (op (mk d)) C = X.map f.op v.originalCell.2 := by
  let P := FirstFlagNerve X
  let G := C ⋙ X.regularFlagFaceInclusion ⋙ P.monicCarrierInclusion
  let v := C.obj (Fin.last d)
  let w := v.val.occurrence.unop.2
  let H := w ⋙ X.monicCarrierInclusion
  let f := flagVertexMap G
  let h := flagVertexMap H
  refine ⟨f≫h,?_⟩
  change X.monicCarrierLastVertex.app _ (P.map f.op w) = X.map (f≫h).op _
  have nty : X.monicCarrierLastVertex.app _ (P.map f.op w) =
    X.map f.op (X.monicCarrierLastVertex.app _ w) :=
    ConcreteCategory.congr_hom (X.monicCarrierLastVertex.naturality f.op) w
  rw [nty,op_comp,FunctorToTypes.map_comp_apply]
  rfl

/-- On a marked standard chart, a second-order star tag can only
select an actual vertex of the physical positive-support face.
This is stronger than saying that its named local target label
matches after quotienting repeated faces. -/
theorem standardChart_star_lastVertex_in_support {m : Nat}
    (p : (mk m).toTopObj) (v : RegularFlagFace (StdBlockSimplex.{u} m))
    (h : standardChartFlagLift.{u} m p ∈ nerveCoordinateOpenStar _ v) :
    let X := StdBlockSimplex.{u} m
    let w := X.secondFlagOriginalLastVertex.app (op (mk 0))
      ((CategoryTheory.nerveEquiv (C := RegularFlagFace X)).symm v)
    0 < p.val (stdSimplex.obj₀Equiv.{u} (n := m) w) := by
  let X := StdBlockSimplex.{u} m
  let C := (CategoryTheory.nerveEquiv (C := RegularFlagFace X)).symm v
  let x := stdBlockLabel.{u} (𝟙 (mk m))
  let P := X.secondFlagOrderComplexHomeomorph
  let r := X.fatInteriorEquiv.symm (standardFatSection.{u} m p)
  have st := X.regularSecond_star_originalFace v (standardChartFlagLift.{u} m p) h
  have H : P (standardChartFlagLift.{u} m p)=standardFatSection.{u} m p := P.apply_symm_apply _
  rw [H] at st
  change FatCarrierFace v.originalCell r.1 at st
  obtain ⟨g,_,hg⟩ := st
  obtain ⟨occ⟩ := FatChartOccurrence.exists_of_value x p
    (X.fatInteriorEquiv.apply_symm_apply (standardFatSection.{u} m p))
  obtain ⟨f,hf⟩ := X.secondFlagOriginalLastVertex_factors_terminal C
  change X.secondFlagOriginalLastVertex.app (op (mk 0)) C =
    X.map f.op v.originalCell.2 at hf
  have fEq : X.secondFlagOriginalLastVertex.app (op (mk 0)) C =
      stdBlockLabel.{u} (f≫g≫occ.ord) := by
    rw [hf,←hg,←occ.label,←FunctorToTypes.map_comp_apply,
      ←FunctorToTypes.map_comp_apply,←op_comp,←op_comp]
    change X.map (f≫g≫occ.ord).op (stdBlockLabel (𝟙 (mk m)))=_
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id (f≫g≫occ.ord)
  change 0 < p.val (stdSimplex.obj₀Equiv.{u} (n := m) (X.secondFlagOriginalLastVertex.app _ C))
  rw [fEq]
  have hi : stdSimplex.obj₀Equiv.{u} (n := m) (stdBlockLabel.{u} (f≫g≫occ.ord)) ∈
      Set.range occ.ord.toOrderHom :=
    ⟨g.toOrderHom (f.toOrderHom 0),rfl⟩
  rw [←barycentricSupport_range_of_positive occ.ord r.2.val r.2.property,
    occ.coordinates] at hi
  exact (mem_barycentricSupport _ _).mp hi

end SSet
