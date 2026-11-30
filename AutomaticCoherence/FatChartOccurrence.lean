module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.FatSubdivisionVertexLabelling

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- A literal positive carrier occurrence of a fat point in one named
original chart. The ordinal map is retained and distinguished even if
different faces have equal local labels. -/
structure FatChartOccurrence {X : SSet.{u}} (r : X.FatInterior)
    {n : Nat} (x : X.obj (op (SimplexCategory.mk n))) (q : (SimplexCategory.mk n).toTopObj) where
  ord : SimplexCategory.mk r.1.1 ⟶ SimplexCategory.mk n
  mono : Mono ord
  label : X.map ord.op x=r.1.2
  coordinates : toTopMap ord r.2.val=q

namespace FatChartOccurrence
variable {X : SSet.{u}}

theorem same_ord {r : X.FatInterior} {n : Nat} {x : X.obj (op (SimplexCategory.mk n))}
    {q : (SimplexCategory.mk n).toTopObj} (a b : FatChartOccurrence r x q) : a.ord=b.ord := by
  letI : Mono a.ord := a.mono
  letI : Mono b.ord := b.mono
  exact positive_mono_rep_map_eq a.ord b.ord r.2.val r.2.val r.2.property r.2.property
    (a.coordinates.trans b.coordinates.symm)

instance {r : X.FatInterior} {n : Nat} {x : X.obj (op (SimplexCategory.mk n))}
    {q : (SimplexCategory.mk n).toTopObj} : Subsingleton (FatChartOccurrence r x q) where
  allEq a b := by
    have e := same_ord a b
    cases a
    cases b
    cases e
    rfl

/-- The normalized positive fat carrier admits one exact occurrence in
every named chart that represents the given point. -/
theorem exists_of_value {r : X.FatInterior} {n : Nat}
    (x : X.obj (op (SimplexCategory.mk n))) (q : (SimplexCategory.mk n).toTopObj)
    (h : X.fatInteriorEquiv r=X.fatCharacteristic x q) :
    Nonempty (FatChartOccurrence r x q) := by
  obtain ⟨k,f,mono,p,pq,pos,_⟩ := barycentricPositiveFace q
  letI : Mono f := mono
  let r' : X.FatInterior := ⟨⟨k,X.map f.op x⟩,⟨p,pos⟩⟩
  have eqH : X.fatInteriorEquiv r'=X.fatCharacteristic x q := by
    change X.fatCharacteristic (X.map f.op x) p=_
    erw [X.fatCharacteristic_mono_naturality f,pq]
  have e : r=r' := X.fatInteriorEquiv.injective (h.trans eqH.symm)
  subst r
  exact ⟨⟨f,mono,rfl,pq⟩⟩

/-- Reindex the exact chosen positive support along a literal monic
source face. Since occurrences are subsingleton, this is the same
ordinal occurrence as normalization in the larger chart. -/
def alongFace {r : X.FatInterior} {m n : Nat}
    {x : X.obj (op (SimplexCategory.mk n))} {p : (SimplexCategory.mk m).toTopObj}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) [Mono f]
    (a : FatChartOccurrence r (X.map f.op x) p) :
    FatChartOccurrence r x (toTopMap f p) :=
  ⟨a.ord≫f,by letI : Mono a.ord := a.mono; infer_instance,
    by rw [op_comp,FunctorToTypes.map_comp_apply,a.label],
    by rw [toTopMap_comp_point,a.coordinates]⟩

theorem exact_positions_alongFace {r : X.FatInterior} {m n : Nat}
    {x : X.obj (op (SimplexCategory.mk n))} {p : (SimplexCategory.mk m).toTopObj}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) [Mono f]
    (a : FatChartOccurrence r (X.map f.op x) p) (b : FatChartOccurrence r x (toTopMap f p)) :
    b.ord=a.ord≫f := same_ord b (a.alongFace f)

end FatChartOccurrence
end SSet
