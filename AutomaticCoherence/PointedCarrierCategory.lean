module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.RealizationOccurrenceFactor
public import AutomaticCoherence.RealizationInteriorCells

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- A simplex occurrence over an actual geometric point. The
coordinates are part of the object, not reconstructed from its label. -/
structure PointedCarrier (X : SSet.{u}) (p : SSet.nnToTop.obj X) where
  dim : SimplexCategory
  label : X.obj (op dim)
  coords : dim.toTopObj
  represents : X.characteristicMapAt dim label coords=p

namespace PointedCarrier

variable {X : SSet.{u}} {p : SSet.nnToTop.obj X}

structure Arrow (a b : PointedCarrier X p) where
  ord : a.dim ⟶ b.dim
  label : X.map ord.op b.label=a.label
  coord : toTopMap ord a.coords=b.coords

@[ext] theorem Arrow.ext {a b : PointedCarrier X p} (f g : Arrow a b) (e : f.ord=g.ord) : f=g := by
  cases f
  cases g
  cases e
  rfl

instance : Category (PointedCarrier X p) where
  Hom := Arrow
  id a := ⟨𝟙 a.dim,by rw [op_id]; exact FunctorToTypes.map_id_apply X _,toTopMap_id_point _ _⟩
  comp {a b c} f g := ⟨f.ord≫g.ord,by rw [op_comp,FunctorToTypes.map_comp_apply,g.label,f.label],
    by rw [toTopMap_comp_point,f.coord,g.coord]⟩
  id_comp f := Arrow.ext _ _ (Category.id_comp f.ord)
  comp_id f := Arrow.ext _ _ (Category.comp_id f.ord)
  assoc f g h := Arrow.ext _ _ (Category.assoc f.ord g.ord h.ord)

@[simp] theorem ord_id (c : PointedCarrier X p) : (𝟙 c : c ⟶ c).ord = 𝟙 c.dim := rfl
@[simp] theorem ord_comp {c d e : PointedCarrier X p} (f : c ⟶ d) (g : d ⟶ e) :
    (f≫g).ord=f.ord≫g.ord := rfl

def Positive (c : PointedCarrier X p) : Prop := ∀ i, 0<c.coords.val i

/-- The occurrence data of a positive support within a given parent. -/
structure SupportOf (c : PointedCarrier X p) where
  carrier : PointedCarrier X p
  positive : carrier.Positive
  incl : carrier ⟶ c
  mono : Mono incl.ord

noncomputable def positiveSupport (c : PointedCarrier X p) : SupportOf c := by
  classical
  let data := barycentricPositiveFace c.coords
  let n := data.choose
  let i : SimplexCategory.mk n ⟶ c.dim := data.choose_spec.choose
  let M : Mono i := data.choose_spec.choose_spec.choose
  let w : (SimplexCategory.mk n).toTopObj := data.choose_spec.choose_spec.choose_spec.choose
  have eq : toTopMap i w=c.coords := data.choose_spec.choose_spec.choose_spec.choose_spec.1
  have pos : ∀ j, 0<w.val j := data.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let d : PointedCarrier X p :=
    ⟨SimplexCategory.mk n,X.map i.op c.label,w,by rw [X.characteristicMapAt_naturality,eq,c.represents]⟩
  exact ⟨d,pos,⟨i,rfl,eq⟩,M⟩

/-- The positive-support comparison on actual occurrences. One gets an
honest commutative square of ordinal maps, not an arbitrary choice of
abstract face of a carrier label. -/
theorem supportMap_exists {a b : PointedCarrier X p} (f : a ⟶ b) :
    ∃ g : (positiveSupport a).carrier ⟶ (positiveSupport b).carrier,
      Epi g.ord ∧ (positiveSupport a).incl ≫ f = g ≫ (positiveSupport b).incl := by
  let A := positiveSupport a
  let B := positiveSupport b
  letI : Mono B.incl.ord := B.mono
  have E : toTopMap f.ord (toTopMap A.incl.ord A.carrier.coords) =
      toTopMap B.incl.ord B.carrier.coords := by rw [A.incl.coord,f.coord,B.incl.coord]
  obtain ⟨h,⟨hep,hord,hpt⟩,_⟩ :=
    exists_unique_supported_map f.ord A.incl.ord B.incl.ord A.carrier.coords B.carrier.coords
      A.positive B.positive E
  have lbl : X.map h.op B.carrier.label=A.carrier.label := by
    rw [←B.incl.label,←FunctorToTypes.map_comp_apply,←op_comp,←hord,
      op_comp,FunctorToTypes.map_comp_apply,f.label,A.incl.label]
  let g : A.carrier ⟶ B.carrier := ⟨h,lbl,hpt⟩
  exact ⟨g,hep,Arrow.ext _ _ hord⟩

noncomputable def supportMap {a b : PointedCarrier X p} (f : a ⟶ b) :
    (positiveSupport a).carrier ⟶ (positiveSupport b).carrier :=
  Classical.choose (supportMap_exists f)

theorem supportMap_sq {a b : PointedCarrier X p} (f : a ⟶ b) :
    (positiveSupport a).incl ≫ f = supportMap f ≫ (positiveSupport b).incl :=
  (Classical.choose_spec (supportMap_exists f)).2

instance supportMap_epi {a b : PointedCarrier X p} (f : a ⟶ b) : Epi (supportMap f).ord :=
  (Classical.choose_spec (supportMap_exists f)).1

private theorem supportMap_unique {a b : PointedCarrier X p} (f : a ⟶ b)
    (g : (positiveSupport a).carrier ⟶ (positiveSupport b).carrier)
    (h : (positiveSupport a).incl≫f=g≫(positiveSupport b).incl) :
    supportMap f=g := by
  letI : Mono (positiveSupport b).incl.ord := (positiveSupport b).mono
  apply Arrow.ext
  apply (cancel_mono (positiveSupport b).incl.ord).mp
  exact congrArg Arrow.ord ((supportMap_sq f).symm.trans h)

noncomputable def supportFunctor (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    PointedCarrier X p ⥤ PointedCarrier X p where
  obj a := (positiveSupport a).carrier
  map f := supportMap f
  map_id a := supportMap_unique _ _ (by simp)
  map_comp f g := supportMap_unique _ _ (by
    rw [←Category.assoc,supportMap_sq f,Category.assoc,supportMap_sq g,Category.assoc])

/-- Natural comparison from the chosen support occurrence into each
literal parent occurrence over the same geometric point. -/
noncomputable def supportToIdentity (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    supportFunctor X p ⟶ 𝟭 (PointedCarrier X p) where
  app a := (positiveSupport a).incl
  naturality := by
    intro a b f
    exact (supportMap_sq f).symm

end PointedCarrier
end SSet
