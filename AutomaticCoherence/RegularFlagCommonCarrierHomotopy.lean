module

public import Mathlib
public import AutomaticCoherence.RegularFlagCoordinateEmbedding

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval
universe u v

namespace RegularFlagCommonCarrier
noncomputable section
variable {X : SSet.{u}}
abbrev Real (X : SSet.{u}) := SSet.nnToTop.obj (RegularSecondFlagNerve X)
abbrev Label (X : SSet.{u}) := InteriorCellLabel (RegularSecondFlagNerve X)

def char (L : Label X) : C((SimplexCategory.mk L.1).toTopObj,Real X) :=
  (RegularSecondFlagNerve X).characteristicMapAt (SimplexCategory.mk L.1) L.2.val

theorem char_inj (L : Label X) : Function.Injective (char L) := by
  intro p q h
  apply toTopObj.ext
  funext i
  have eq := congrArg (X.regularFlagMass (L.2.val.obj i)) h
  change X.regularFlagMass (L.2.val.obj i)
      ((RegularSecondFlagNerve X).characteristicMapAt (SimplexCategory.mk L.1) L.2.val p) =
    X.regularFlagMass (L.2.val.obj i)
      ((RegularSecondFlagNerve X).characteristicMapAt (SimplexCategory.mk L.1) L.2.val q) at eq
  rwa [X.regularFlagMass_chart_slot L.2 p i,X.regularFlagMass_chart_slot L.2 q i] at eq

theorem char_closedEmbedding (L : Label X) : Topology.IsClosedEmbedding (char L) := by
  letI := toTopObj_compact (SimplexCategory.mk L.1)
  exact (char L).continuous.isClosedEmbedding (char_inj L)

noncomputable def charInverse (L : Label X) : C(Set.range (char L),(SimplexCategory.mk L.1).toTopObj) := by
  let G (z : Set.range (char L)) := z.property.choose
  have ge (z : Set.range (char L)) : char L (G z)=z.val := z.property.choose_spec
  refine ⟨G,(char_closedEmbedding L).isEmbedding.isInducing.continuous_iff.mpr ?_⟩
  have eq : char L ∘ G = Subtype.val := funext ge
  rw [eq]
  exact continuous_subtype_val

theorem charInverse_correct (L : Label X) (z : Set.range (char L)) :
    char L (charInverse L z)=z.val := z.property.choose_spec

structure Witness (X : SSet.{u}) (a b : Real X) where
  carrier : Label X
  first : (SimplexCategory.mk carrier.1).toTopObj
  second : (SimplexCategory.mk carrier.1).toTopObj
  first_exact : char carrier first=a
  second_exact : char carrier second=b
  first_positive : ∀ j, 0 < first.val j

namespace Witness
variable {a b : Real X} (W : Witness X a b)

noncomputable def blend (t : I) : Real X :=
  char W.carrier (mix (SimplexCategory.mk W.carrier.1) t W.first W.second)

theorem blend_mass (t : I) (v : RegularFlagFace X) :
    X.regularFlagMass v (W.blend t) =
      toNNReal (symm t) * X.regularFlagMass v a + toNNReal t * X.regularFlagMass v b := by
  have eq := X.regularFlagMass_affine W.carrier.2.val W.first W.second t v
  change X.regularFlagMass v (W.blend t)=_ at eq
  change X.regularFlagMass v (W.blend t)=
    toNNReal (symm t) * X.regularFlagMass v (char W.carrier W.first) +
     toNNReal t * X.regularFlagMass v (char W.carrier W.second) at eq
  rw [W.first_exact,W.second_exact] at eq
  exact eq

theorem blend_zero : W.blend 0=a := by
  unfold blend
  rw [mix_zero,W.first_exact]

theorem blend_one : W.blend 1=b := by
  unfold blend
  rw [mix_one,W.second_exact]

theorem blend_fixed (equal : a=b) (t : I) : W.blend t=a := by
  unfold blend
  have e : W.first=W.second := char_inj W.carrier (W.first_exact.trans (equal.trans W.second_exact.symm))
  rw [e,mix_self,W.second_exact,←equal]

end Witness

variable {P : Type v} [TopologicalSpace P] [CompactSpace P]

/-- Carrier interpolation on the actual standard realization of a
regular second flag complex. For each point G shares the positive
canonical carrier of F. Compactness extracts finitely many genuine
closed charts; affine coordinates force agreement on their overlaps. -/
theorem relative_blend (F G : C(P,Real X)) (A : Set P)
    (common : ∀ x, Nonempty (Witness X (F x) (G x)))
    (fixed : ∀ x∈A, F x=G x) :
    Nonempty (F.HomotopyRel G A) := by
  classical
  let S (x : P) := Classical.choice (common x)
  let H (z : I×P) := (S z.2).blend z.1
  let L := ((RegularSecondFlagNerve X).finite_cell_labels_of_isCompact
    (Set.range F) (isCompact_range F.continuous)).toFinset
  have hL (x : P) : (S x).carrier∈L := by
    change (S x).carrier ∈ L
    have hm : (S x).carrier ∈ ((RegularSecondFlagNerve X).cellLabel '' Set.range F) := by
      refine ⟨F x,⟨x,rfl⟩,?_⟩
      let W := S x
      change (RegularSecondFlagNerve X).cellLabel (F x)=W.carrier
      refine (congrArg (RegularSecondFlagNerve X).cellLabel W.first_exact.symm).trans ?_
      change (RegularSecondFlagNerve X).cellLabel
        ((RegularSecondFlagNerve X).characteristicMapAt (SimplexCategory.mk W.carrier.1)
          W.carrier.2.val W.first)=W.carrier
      unfold cellLabel
      rw [(RegularSecondFlagNerve X).interiorRepresentative_of_positive_nondegenerate
        W.carrier.2 W.first W.first_positive]
      rfl
    simpa [L] using hm
  let localDomain (C : Label X) : Set (I×P) :=
    {p | F p.2∈Set.range (char C) ∧ G p.2∈Set.range (char C)}
  have isClosedLocal (c : Label X) : IsClosed (localDomain c) := by
    have h := (char_closedEmbedding c).isClosed_range
    exact (h.preimage (F.continuous.comp continuous_snd)).inter
      (h.preimage (G.continuous.comp continuous_snd))
  have cover : (⋃ c ∈ L, localDomain c)=Set.univ := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    let W := S z.2
    exact ⟨W.carrier,hL z.2,⟨⟨W.first,W.first_exact⟩,⟨W.second,W.second_exact⟩⟩⟩
  have localContinuous (c : Label X) : ContinuousOn H (localDomain c) := by
    rw [continuousOn_iff_continuous_restrict]
    let p (z : localDomain c) := charInverse c ⟨F z.val.2,z.property.1⟩
    let q (z : localDomain c) := charInverse c ⟨G z.val.2,z.property.2⟩
    have p_cont : Continuous p := (charInverse c).continuous.comp
      ((F.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    have q_cont : Continuous q := (charInverse c).continuous.comp
      ((G.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    have cblend : Continuous (fun z : localDomain c => char c (mix (SimplexCategory.mk c.1) z.val.1 (p z) (q z))) :=
      (char c).continuous.comp ((continuous_mix (SimplexCategory.mk c.1)).comp
        ((continuous_fst.comp continuous_subtype_val).prodMk (p_cont.prodMk q_cont)))
    have e : (fun z : localDomain c => char c (mix (SimplexCategory.mk c.1) z.val.1 (p z) (q z))) =
        (fun z : localDomain c => H z.val) := by
      funext z
      apply X.regularFlagMass_injective
      funext v
      have E := X.regularFlagMass_affine c.2.val (p z) (q z) z.val.1 v
      change X.regularFlagMass v (char c (mix (SimplexCategory.mk c.1) z.val.1 (p z) (q z))) =
        toNNReal (symm z.val.1)*X.regularFlagMass v (char c (p z)) +
        toNNReal z.val.1*X.regularFlagMass v (char c (q z)) at E
      rw [show char c (p z)=F z.val.2 from charInverse_correct _ _,
        show char c (q z)=G z.val.2 from charInverse_correct _ _] at E
      exact E.trans ((S z.val.2).blend_mass z.val.1 v).symm
    change Continuous (fun z : localDomain c => H z.val)
    rw [←e]
    exact cblend
  have forUnion (V : Finset (Label X)) :
      IsClosed (⋃ c ∈ V, localDomain c) ∧ ContinuousOn H (⋃ c ∈ V, localDomain c) := by
    induction V using Finset.induction_on with
    | empty => simp
    | insert c V h ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(isClosedLocal c).union ih.1,
        (localContinuous c).union_of_isClosed ih.2 (isClosedLocal c) ih.1⟩
  have cont := (forUnion L).2
  rw [cover,continuousOn_univ] at cont
  exact ⟨⟨⟨⟨H,cont⟩,fun x => (S x).blend_zero,fun x => (S x).blend_one⟩,
    fun t x hx => (S x).blend_fixed (fixed x hx) t⟩⟩

end
end RegularFlagCommonCarrier
end SSet
