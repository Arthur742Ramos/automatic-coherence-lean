module

public import AutomaticCoherence.FatRealizationBlockHomotopy
public import AutomaticCoherence.RealizationInteriorCells
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory

/-- Literal endpoint in the ordinary realization of a fat characteristic
point. -/
@[simp] theorem fatToOrdinary_characteristic (X : SSet.{u}) {n : Nat}
    (x : X.obj (op (mk n))) (p : (mk n).toTopObj) :
    X.fatToOrdinary (X.fatCharacteristic x p) = X.characteristicMapAt (mk n) x p := rfl

theorem fatToOrdinary_surjective (X : SSet.{u}) : Function.Surjective X.fatToOrdinary := by
  intro z
  obtain ⟨n,x,t,h⟩ := X.exists_characteristic_preimage z
  exact ⟨X.fatCharacteristic x t,h⟩

/-- A positive fat representative in one ordinary point fibre consists
of an actual ordinal surjection to the canonical nondegenerate carrier
and the positive weight vector over its fixed blocks. -/
structure FatBlockPresentation {X : SSet.{u}} {m : Nat} (y : X.nonDegenerate m)
    (p : (mk m).toTopObj) (z : X.fatRealization) where
  dim : Nat
  ord : mk dim ⟶ mk m
  epi : Epi ord
  point : (mk dim).toTopObj
  positive : ∀ i, 0<point.val i
  pushed : toTopMap ord point=p
  exact_fat : X.fatCharacteristic (X.map ord.op y.val) point=z

theorem fatBlockPresentation_nonempty (X : SSet.{u}) {m : Nat}
    (y : X.nonDegenerate m) (p : (mk m).toTopObj) (pp : ∀ j, 0<p.val j)
    (z : X.fatRealization) (base : X.fatToOrdinary z=X.characteristicMapAt (mk m) y.val p) :
    Nonempty (FatBlockPresentation y p z) := by
  obtain ⟨⟨⟨n,x⟩,⟨q,pq⟩⟩,zq⟩ := X.fatInteriorEquiv.surjective z
  change X.fatCharacteristic x q=z at zq
  obtain ⟨l,f,ep,core,xcore⟩ := X.exists_nonDegenerate x
  letI : Epi f := ep
  have eval : X.characteristicMapAt (mk l) core.val (toTopMap f q) =
      X.characteristicMapAt (mk m) y.val p := by
    rw [←X.characteristicMapAt_naturality,←xcore,←X.fatToOrdinary_characteristic,zq]
    exact base
  have e : (⟨l,core,⟨toTopMap f q,toTopMap_positive_of_epi f q pq⟩⟩ : InteriorCellPoint X) =
      ⟨m,y,⟨p,pp⟩⟩ :=
    X.interiorCellEquiv.injective eval
  have md : l=m := congrArg Sigma.fst e
  subst l
  have pr := eq_of_heq (Sigma.ext_iff.mp e).2
  have c : core=y := congrArg Prod.fst pr
  have w : toTopMap f q=p := congrArg (fun r => r.2.val) pr
  subst core
  exact ⟨⟨n,f,ep,q,pq,w,xcore ▸ zq⟩⟩

/-- The real topological fibre over a point of the ordinary realization. -/
def FatFibre (X : SSet.{u}) (p : SSet.nnToTop.obj X) :=
  {z : X.fatRealization // X.fatToOrdinary z=p}

instance (X : SSet.{u}) (p : SSet.nnToTop.obj X) : TopologicalSpace (FatFibre X p) :=
  inferInstanceAs (TopologicalSpace {z : X.fatRealization // X.fatToOrdinary z=p})

/-- A continuous path inside the actual topological fibre, to the
canonical original carrier. This is not yet a continuous
family in its starting point. -/
noncomputable def fatFibrePathToNormal (X : SSet.{u}) (p : SSet.nnToTop.obj X)
    (z : FatFibre X p) :
    _root_.Path z (⟨X.fatCharacteristic (X.interiorRepresentative p).2.1.val
      (X.interiorRepresentative p).2.2.val,
      X.interiorCellEquiv.apply_symm_apply p⟩ : FatFibre X p) := by
  let r := X.interiorRepresentative p
  let c := X.interiorCellEquiv.apply_symm_apply p
  have e : X.characteristicMapAt (mk r.1) r.2.1.val r.2.2.val=p := c
  let rep := Classical.choice (fatBlockPresentation_nonempty X r.2.1 r.2.2.val
    r.2.2.property z.val (z.property.trans e.symm))
  let H := X.fatBlockHomotopy rep.ord r.2.1.val r.2.2.val
  let lifted (t : unitInterval) : FatFibre X p := ⟨H (t,rep.point),
    (fatToOrdinary_fatBlockHomotopy X rep.ord r.2.1.val r.2.2.val
      rep.point rep.pushed t).trans e⟩
  refine ⟨⟨lifted,?_⟩,?_ ,?_⟩
  · exact Continuous.subtype_mk (H.continuous.comp
      (continuous_id.prodMk (continuous_const (y:=rep.point)))) _
  · apply Subtype.ext
    change X.fatBlockHomotopy rep.ord r.2.1.val r.2.2.val (0,rep.point) = z.val
    rw [fatBlockHomotopy_zero,rep.exact_fat]
  · apply Subtype.ext
    change X.fatBlockHomotopy rep.ord r.2.1.val r.2.2.val (1,rep.point) =
      X.fatCharacteristic r.2.1.val r.2.2.val
    rw [fatBlockHomotopy_one]

/-- Every actual point fibre of the continuous fat-to-ordinary
realization map is path connected. This is stronger than a discrete
carrier contraction, but does not prove a contraction continuous in the
starting point or a weak-equivalence theorem. -/
theorem fatFibre_pathConnected (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    PathConnectedSpace (FatFibre X p) := by
  let c : FatFibre X p := ⟨X.fatCharacteristic (X.interiorRepresentative p).2.1.val
    (X.interiorRepresentative p).2.2.val,X.interiorCellEquiv.apply_symm_apply p⟩
  exact ⟨⟨c⟩,fun a b => ⟨(X.fatFibrePathToNormal p a).trans
    (X.fatFibrePathToNormal p b).symm⟩⟩

end SSet
