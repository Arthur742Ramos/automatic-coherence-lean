module

public import Mathlib
public import AutomaticCoherence.RealizationWeakTopology

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- Continuous gluing data on the literal characteristic simplices.
No triangulation or canonical coordinate lift is required to be
continuous as a map into the space of all simplex labels. -/
structure RealizationChartMap (X : SSet.{u}) (Y : Type*) [TopologicalSpace Y] where
  chart : ∀ a : SimplexCategory, X.obj (op a) → C(a.toTopObj,Y)
  agree : ∀ {a b : SimplexCategory} (f : a ⟶ b) (x : X.obj (op b)) (t : a.toTopObj),
    chart a (X.map f.op x) t = chart b x (toTopMap f t)

namespace RealizationChartMap

variable {X : SSet.{u}} {Y : Type*} [TopologicalSpace Y] (F : RealizationChartMap X Y)

private noncomputable def candidate (z : SSet.nnToTop.obj X) : Y :=
  let r := X.interiorRepresentative z
  F.chart (SimplexCategory.mk r.1) r.2.1.val r.2.2.val

private theorem candidate_characteristic (a : SimplexCategory) (x : X.obj (op a))
    (q : a.toTopObj) : F.candidate (X.characteristicMapAt a x q) = F.chart a x q := by
  obtain ⟨n,inc,_,p,eqp,hp,_⟩ := barycentricPositiveFace q
  obtain ⟨m,deg,epi,y,ex⟩ := X.exists_nonDegenerate (X.map inc.op x)
  letI : Epi deg := epi
  let r : InteriorCellPoint X :=
    ⟨m,y,⟨toTopMap deg p,toTopMap_positive_of_epi deg p hp⟩⟩
  have e : X.interiorRepresentative (X.characteristicMapAt a x q)=r := by
    apply X.interiorCellEquiv.injective
    change X.interiorCellEquiv (X.interiorCellEquiv.symm (X.characteristicMapAt a x q)) =
      X.characteristicMapAt (SimplexCategory.mk m) y.val (toTopMap deg p)
    rw [Equiv.apply_symm_apply,←X.characteristicMapAt_naturality,←ex,
      X.characteristicMapAt_naturality,eqp]
  unfold candidate
  rw [e]
  change F.chart (SimplexCategory.mk m) y.val (toTopMap deg p) = F.chart a x q
  rw [←F.agree,←ex,F.agree,eqp]

/-- Exact continuous descent from all characteristic charts using the
actual weak topology of Mathlib realization. -/
noncomputable def descend : C(SSet.nnToTop.obj X,Y) :=
  ⟨F.candidate,by
    apply continuous_iff_isClosed.mpr
    intro s hs
    apply (X.realization_isClosed_iff _).mpr
    intro a x
    have e : X.characteristicMapAt a x ⁻¹' (F.candidate ⁻¹' s) = F.chart a x ⁻¹' s := by
      ext p
      change F.candidate (X.characteristicMapAt a x p) ∈ s ↔ F.chart a x p ∈ s
      rw [F.candidate_characteristic]
    rw [e]
    exact hs.preimage (F.chart a x).continuous⟩

@[simp] theorem descend_characteristic (a : SimplexCategory) (x : X.obj (op a)) (q : a.toTopObj) :
    F.descend (X.characteristicMapAt a x q) = F.chart a x q :=
  F.candidate_characteristic a x q

end RealizationChartMap
end SSet
