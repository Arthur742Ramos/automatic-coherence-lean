module

public import Mathlib
public import AutomaticCoherence.RegularFlagCommonCarrierHomotopy

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet.RegularFlagCommonCarrier
open SimplexCategory unitInterval
universe u v
noncomputable section
variable {X : SSet.{u}}
variable {P : Type v} [TopologicalSpace P]

/-- Carrier interpolation on the actual standard realization of a
regular second flag complex. For each point G shares the positive
canonical carrier of F. Compactness extracts finitely many genuine
closed charts; affine coordinates force agreement on their overlaps. -/
theorem relative_blend_of_compact_stock (F G : C(P,Real X)) (A : Set P)
    (stock : Set (Real X)) (compact : IsCompact stock) (contained : Set.range F ⊆ stock)
    (common : ∀ x, Nonempty (Witness X (F x) (G x)))
    (fixed : ∀ x∈A, F x=G x) :
    ∃ H : F.HomotopyRel G A, ∀ t x v,
      X.regularFlagMass v (H (t,x)) =
        toNNReal (symm t)*X.regularFlagMass v (F x) +
          toNNReal t*X.regularFlagMass v (G x) := by
  classical
  let S (x : P) := Classical.choice (common x)
  let H (z : I×P) := (S z.2).blend z.1
  let L := ((RegularSecondFlagNerve X).finite_cell_labels_of_isCompact
    stock compact).toFinset
  have hL (x : P) : (S x).carrier∈L := by
    change (S x).carrier ∈ L
    have hm : (S x).carrier ∈ ((RegularSecondFlagNerve X).cellLabel '' stock) := by
      refine ⟨F x,contained (Set.mem_range_self x),?_⟩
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
    fun t x hx => (S x).blend_fixed (fixed x hx) t⟩,
    fun t x v => (S x).blend_mass t v⟩

end
end SSet.RegularFlagCommonCarrier
