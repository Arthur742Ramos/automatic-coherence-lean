module

public import Mathlib
public import AutomaticCoherence.MonicFlagFatHomeomorphism

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- Converse of strict rank for occurrence flags: a genuine degeneracy
identifies two consecutive vertex occurrences. -/
theorem monicFlag_nonDegenerate_iff_strict (X : SSet.{u}) {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) :
    F ∈ (CategoryTheory.nerve (MonicCarrier X)).nonDegenerate n ↔
      StrictMono (fun i : Fin (n+1) => (F.obj i).dimension) := by
  constructor
  · intro h
    exact nondegenerate_monicFlag_dimensions_strict X ⟨F,h⟩
  · intro s
    cases n with
    | zero =>
      erw [SSet.nonDegenerate_zero]; trivial
    | succ n =>
      erw [SSet.mem_nonDegenerate_iff_notMem_degenerate,SSet.degenerate_eq_iUnion_range_σ]
      intro h
      obtain ⟨i,G,ge⟩ := Set.mem_iUnion.mp h
      have eq : (F.obj i.castSucc).dimension=(F.obj i.succ).dimension := by
        rw [←ge]
        change (G.obj (i.predAbove i.castSucc)).dimension =
          (G.obj (i.predAbove i.succ)).dimension
        rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]
      exact (ne_of_lt (s i.castSucc_lt_succ)) eq

/-- All literal monic faces of a nondegenerate occurrence flag remain
nondegenerate, including the zero and full faces. -/
theorem monicFlag_face_nonDegenerate (X : SSet.{u}) {m n : Nat}
    (f : mk m ⟶ mk n) [Mono f]
    (F : (CategoryTheory.nerve (MonicCarrier X)).nonDegenerate n) :
    (CategoryTheory.nerve (MonicCarrier X)).map f.op F.val ∈
      (CategoryTheory.nerve (MonicCarrier X)).nonDegenerate m := by
  apply (monicFlag_nonDegenerate_iff_strict X _).mpr
  have h := f.toOrderHom.monotone.strictMono_of_injective (mono_iff_injective.mp (inferInstance : Mono f))
  exact (nondegenerate_monicFlag_dimensions_strict X F).comp h

/-- More than no repeated vertices: for one nondegenerate incident
target flag, the precise ordinal operator into it is recovered from
its restricted flag, even for nonmonic operators. -/
theorem monicFlag_distinguishes_incidence (X : SSet.{u}) {m n : Nat}
    (f g : mk m ⟶ mk n) (F : (CategoryTheory.nerve (MonicCarrier X)).nonDegenerate n)
    (h : (CategoryTheory.nerve (MonicCarrier X)).map f.op F.val =
         (CategoryTheory.nerve (MonicCarrier X)).map g.op F.val) :
    f=g := by
  apply Hom.ext
  apply OrderHom.ext
  funext i
  apply nondegenerate_monicFlag_distinct_vertices X F
  exact congrArg (fun A : ComposableArrows (MonicCarrier X) m => A.obj i) h

/-- A monic simplex occurrence in the first occurrence-flag nerve has
this property exactly when its original nerve label is nondegenerate. -/
def IsRegularFlagCarrier (X : SSet.{u})
    (z : MonicCarrier (CategoryTheory.nerve (MonicCarrier X))) : Prop :=
  StrictMono (fun i : Fin (z.dimension+1) =>
    (z.occurrence.unop.2.obj i).dimension)

theorem isRegularFlagCarrier_closed (X : SSet.{u})
    {a b : MonicCarrier (CategoryTheory.nerve (MonicCarrier X))} (f : a ⟶ b)
    (h : IsRegularFlagCarrier X b) : IsRegularFlagCarrier X a := by
  let N := CategoryTheory.nerve (MonicCarrier X)
  let P := MonicCarrier.ordinalFunctor N
  have m : Mono (P.map f) := f.property
  have H := (P.map f).toOrderHom.monotone.strictMono_of_injective (mono_iff_injective.mp m)
  have e : N.map (P.map f).op b.occurrence.unop.2 = a.occurrence.unop.2 :=
    carrierOrdinalMap_label f.val
  unfold IsRegularFlagCarrier at *
  rw [←e]
  exact h.comp H

theorem unique_monicArrow_to_regularFlag (X : SSet.{u})
    {a b : MonicCarrier (CategoryTheory.nerve (MonicCarrier X))}
    (f g : a ⟶ b) (h : IsRegularFlagCarrier X b) : f=g := by
  let P := MonicCarrier.ordinalFunctor (CategoryTheory.nerve (MonicCarrier X))
  apply P.map_injective
  apply Hom.ext
  apply OrderHom.ext
  funext i
  apply h.injective
  have fe := carrierOrdinalMap_label f.val
  have ge := carrierOrdinalMap_label g.val
  have eq := fe.trans ge.symm
  exact congrArg (fun A : ComposableArrows (MonicCarrier X) a.dimension => (A.obj i).dimension) eq

end SSet
