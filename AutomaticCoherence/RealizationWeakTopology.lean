module

public import Mathlib
public import AutomaticCoherence.RealizationInteriorCells

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet

/-- Native realization has the actual weak topology of its
characteristic simplexes. The use of the quantifier over every ordinal
object is harmless: all simplex objects are of the form [n]. -/
theorem realization_isClosed_iff (X : SSet.{u}) (B : Set (SSet.nnToTop.obj X)) :
    IsClosed B ↔ ∀ (a : SimplexCategory) (x : X.obj (op a)), IsClosed (X.characteristicMapAt a x ⁻¹' B) := by
  constructor
  · intro h a x
    exact h.preimage (X.characteristicMapAt a x).continuous
  · intro h
    letI : SSet.nnToTop.{u}.IsLeftAdjoint := nnSSetTopAdj.isLeftAdjoint
    let c := SSet.nnToTop.mapCocone (Presheaf.coconeOfRepresentable.{u} X)
    let hc : IsColimit c := isColimitOfPreserves _ (Presheaf.colimitOfRepresentable.{u} X)
    apply (TopCat.isClosed_iff_of_isColimit c hc B).mpr
    intro j
    let a := j.unop.1.unop
    let x := j.unop.2
    have hf : Continuous (fun y : (SSet.stdSimplex ⋙ SSet.nnToTop).obj a =>
        ((SSet.nnToTopSimplex.hom.app a) y).down) :=
      Homeomorph.ulift.continuous.comp (SSet.nnToTopSimplex.hom.app a).hom.continuous
    have hh := (h a x).preimage hf
    have eq : ((fun y : (SSet.stdSimplex ⋙ SSet.nnToTop).obj a =>
        ((SSet.nnToTopSimplex.hom.app a) y).down) ⁻¹' (X.characteristicMapAt a x ⁻¹' B)) =
        c.ι.app j ⁻¹' B := by
      ext y
      have e : (SSet.nnToTopSimplex.inv.app a) ((SSet.nnToTopSimplex.hom.app a) y) = y := by
        change (SSet.nnToTopSimplex.hom.app a ≫ SSet.nnToTopSimplex.inv.app a) y = y
        rw [SSet.nnToTopSimplex.hom_inv_id_app]
        rfl
      change X.characteristicMapAt a x ((SSet.nnToTopSimplex.hom.app a) y).down ∈ B ↔
        (SSet.nnToTop.map (SSet.yonedaEquiv.symm x)) y ∈ B
      change (SSet.nnToTop.map (SSet.yonedaEquiv.symm x))
          ((SSet.nnToTopSimplex.inv.app a) ((SSet.nnToTopSimplex.hom.app a) y)) ∈ B ↔ _
      rw [e]
    rw [←eq]
    exact hh

end SSet
