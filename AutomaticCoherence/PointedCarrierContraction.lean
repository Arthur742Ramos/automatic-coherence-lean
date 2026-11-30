module

public import Mathlib
public import AutomaticCoherence.PointedCarrierCategory

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet.PointedCarrier
open SimplexCategory

variable {X : SSet.{u}} {p : SSet.nnToTop.obj X}

def fromNormalIndex (q : {r : InteriorCellPoint X // X.interiorCellEquiv r=p}) :
    PointedCarrier X p :=
  ⟨SimplexCategory.mk q.val.1,q.val.2.1.val,q.val.2.2.val,q.property⟩

/-- The exact unique nondegenerate positive representative, included as
an object in the category of pointed original occurrences. -/
noncomputable def normalCarrier (X : SSet.{u}) (p : SSet.nnToTop.obj X) : PointedCarrier X p :=
  fromNormalIndex ⟨X.interiorRepresentative p,X.interiorCellEquiv.apply_symm_apply p⟩

theorem normalCarrier_positive (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    (normalCarrier X p).Positive := (X.interiorRepresentative p).2.2.property

/-- Eilenberg-Zilber produces the prescribed exact arrow from a positive
carrier to the canonical normal carrier over the very same point. -/
theorem positiveArrow_nonempty {a : PointedCarrier X p} (pos : a.Positive) :
    Nonempty (a ⟶ normalCarrier X p) := by
  obtain ⟨n,g,epi,y,ey⟩ := X.exists_nonDegenerate (n:=a.dim.len) a.label
  letI : Epi g := epi
  let t := toTopMap g a.coords
  have rp : X.characteristicMapAt (SimplexCategory.mk n) y.val t=p := by
    change X.characteristicMapAt (SimplexCategory.mk n) y.val (toTopMap g a.coords)=p
    rw [←X.characteristicMapAt_naturality g y.val a.coords,←ey]
    exact a.represents
  let i : InteriorCellPoint X :=
    ⟨n,y,⟨t,fun j => toTopMap_positive_of_epi g a.coords pos j⟩⟩
  have e : i=X.interiorRepresentative p :=
    X.interiorCellEquiv.injective (rp.trans (X.interiorCellEquiv.apply_symm_apply p).symm)
  let c := fromNormalIndex (X:=X) (p:=p) ⟨i,rp⟩
  have E : c=normalCarrier X p := congrArg fromNormalIndex (Subtype.ext e)
  let f : a ⟶ c := ⟨g,ey.symm,rfl⟩
  exact ⟨E ▸ f⟩

theorem epi_to_positive {a b : PointedCarrier X p}
    (hb : b.Positive) (f : a ⟶ b) : Epi f.ord := by
  apply epi_iff_surjective.mpr
  intro i
  have hi : i ∈ barycentricSupport b.coords := (mem_barycentricSupport _ _).mpr (hb i)
  rw [←f.coord,barycentricSupport_toTopMap,Finset.mem_image] at hi
  obtain ⟨j,_,e⟩ := hi
  exact ⟨j,e⟩

/-- This uniqueness is for arrows to the exact nondegenerate reduction,
not for inclusions of a named face into an arbitrary carrier. Known
repeated incidences therefore cannot break this contraction. -/
theorem toNormal_subsingleton (a : PointedCarrier X p) :
    Subsingleton (a ⟶ normalCarrier X p) where
  allEq f g := by
    haveI : Epi f.ord := epi_to_positive (normalCarrier_positive X p) f
    haveI : Epi g.ord := epi_to_positive (normalCarrier_positive X p) g
    apply Arrow.ext
    let y := (X.interiorRepresentative p).2.1
    exact @SSet.unique_nonDegenerate_map X a.dim.len a.label _
      f.ord (epi_to_positive (normalCarrier_positive X p) f) y f.label.symm g.ord y g.label.symm

noncomputable def toNormal {a : PointedCarrier X p} (pos : a.Positive) : a ⟶ normalCarrier X p :=
  Classical.choice (positiveArrow_nonempty pos)

noncomputable def normalConstant (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    PointedCarrier X p ⥤ PointedCarrier X p :=
  (Functor.const _).obj (normalCarrier X p)

/-- The positive support functor contracts naturally to the constant
normal carrier. Together with supportToIdentity, this is an actual
categorical contraction zigzag of each pointed occurrence fibre. -/
noncomputable def supportToNormal (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    supportFunctor X p ⟶ normalConstant X p where
  app a := toNormal (positiveSupport a).positive
  naturality := by
    intros
    exact (toNormal_subsingleton _).allEq _ _

end SSet.PointedCarrier
