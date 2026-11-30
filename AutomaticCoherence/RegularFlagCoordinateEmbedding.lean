module

public import Mathlib
public import AutomaticCoherence.NerveCoordinateOpenStars
public import AutomaticCoherence.TopologicalSimplexMix

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet
open SimplexCategory unitInterval
universe u
open private nerveIndicator nerveIndicator_apply from NerveCoordinateOpenStars

/-- Genuine global barycentric coordinate indexed by the literal
regular flag vertex. Unlike the sharp carrier label it is continuous
also when a coordinate vanishes. -/
noncomputable def regularFlagMass (X : SSet.{u}) (v : RegularFlagFace X) :
    C(SSet.nnToTop.obj (RegularSecondFlagNerve X),NNReal) :=
  (RegularSecondFlagNerve X).realizationBadMass (nerveIndicator _ v)

theorem regularFlagMass_chart_slot (X : SSet.{u}) {d : Nat}
    (F : (RegularSecondFlagNerve X).nonDegenerate d) (p : (mk d).toTopObj)
    (j : Fin (d+1)) :
    X.regularFlagMass (F.val.obj j)
      ((RegularSecondFlagNerve X).characteristicMapAt (mk d) F.val p) = p.val j := by
  let v := F.val.obj j
  unfold regularFlagMass
  rw [realizationBadMass_chart]
  unfold vertexBadMass weightMass
  change (∑ i : Fin (d+1), p.val i*(if nerveIndicator (RegularFlagFace X) v
    (@originalVertexAt (RegularSecondFlagNerve X) (mk d) F.val i) then 1 else 0))=p.val j
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · have e := (nerveIndicator_apply v F.val j).mpr rfl
    change p.val j*(if nerveIndicator (RegularFlagFace X) v _ then 1 else 0)=p.val j
    simp [e]
  · intro i _ ne
    have e : nerveIndicator (RegularFlagFace X) v
        (@originalVertexAt (RegularSecondFlagNerve X) (mk d) F.val i)=false :=
      Bool.eq_false_of_not_eq_true (fun eq =>
        ne ((X.nondegenerate_regularFlag_order_strict F).injective
          ((nerveIndicator_apply v F.val i).mp eq)))
    change p.val i*(if nerveIndicator (RegularFlagFace X) v _ then 1 else 0)=0
    simp [e]

private theorem regularFlagMass_range (X : SSet.{u}) {d : Nat}
    (F : (RegularSecondFlagNerve X).nonDegenerate d) (p : (mk d).toTopObj)
    (positive : ∀ i, 0<p.val i) (v : RegularFlagFace X) :
    0<X.regularFlagMass v ((RegularSecondFlagNerve X).characteristicMapAt (mk d) F.val p) ↔
      v ∈ Set.range F.val.obj := by
  change (RegularSecondFlagNerve X).characteristicMapAt (mk d) F.val p∈
    nerveCoordinateOpenStar (RegularFlagFace X) v ↔ _
  exact nerveCoordinateOpenStar_positiveChart_iff _ F.val p positive v

/-- All regular second-flag realization points are distinguished by
their original labelled barycentric masses, also across different
degrees and characteristic charts. -/
theorem regularFlagMass_injective (X : SSet.{u}) :
    Function.Injective (fun z : SSet.nnToTop.obj (RegularSecondFlagNerve X) =>
      fun v => X.regularFlagMass v z) := by
  classical
  intro a b e
  let N := RegularSecondFlagNerve X
  obtain ⟨d,F,p,rfl,hp⟩ := N.exists_positive_nondegenerate_characteristic_preimage a
  obtain ⟨n,G,q,rfl,hq⟩ := N.exists_positive_nondegenerate_characteristic_preimage b
  have rangeEq : Set.range F.val.obj=Set.range G.val.obj := by
    ext v
    have eq := congrFun e v
    change X.regularFlagMass v (N.characteristicMapAt (mk d) F.val p)=
      X.regularFlagMass v (N.characteristicMapAt (mk n) G.val q) at eq
    rw [←regularFlagMass_range X F p hp v,←regularFlagMass_range X G q hq v,eq]
  have sets : regularFlagSimplexVertices X F=regularFlagSimplexVertices X G := by
    apply Finset.coe_injective
    simpa only [regularFlagSimplexVertices,Finset.coe_image,Finset.coe_univ,Set.image_univ] using rangeEq
  have dims : d=n := by
    have card {k : Nat} (A : N.nonDegenerate k) :
        (regularFlagSimplexVertices X A).card=k+1 := by
      change ((Finset.univ : Finset (Fin (k+1))).image
        (fun i : Fin (k+1) => A.val.obj i)).card=k+1
      exact (Finset.card_image_of_injective _ (X.nondegenerate_regularFlag_order_strict A).injective).trans (by simp)
    have c := congrArg Finset.card sets
    rw [card F,card G] at c
    omega
  subst n
  have eq : F=G := X.regularFlagSimplexVertices_injective sets
  subst G
  have ep : p=q := by
    apply SimplexCategory.toTopObj.ext
    funext i
    have h := congrFun e (F.val.obj i)
    change X.regularFlagMass (F.val.obj i) (N.characteristicMapAt (mk d) F.val p)=
      X.regularFlagMass (F.val.obj i) (N.characteristicMapAt (mk d) F.val q) at h
    rw [X.regularFlagMass_chart_slot F p i,X.regularFlagMass_chart_slot F q i] at h
    exact h
  rw [ep]

instance regularFlag_realization_t2 (X : SSet.{u}) :
    T2Space (SSet.nnToTop.obj (RegularSecondFlagNerve X)) :=
  T2Space.of_injective_continuous (X.regularFlagMass_injective)
    (continuous_pi fun v => (X.regularFlagMass v).continuous)

theorem regularFlagMass_affine (X : SSet.{u}) {d : Nat}
    (F : (RegularSecondFlagNerve X).obj (op (mk d))) (p q : (mk d).toTopObj)
    (t : I) (v : RegularFlagFace X) :
    X.regularFlagMass v ((RegularSecondFlagNerve X).characteristicMapAt (mk d) F (mix (mk d) t p q)) =
      toNNReal (symm t) * X.regularFlagMass v ((RegularSecondFlagNerve X).characteristicMapAt (mk d) F p) +
        toNNReal t * X.regularFlagMass v ((RegularSecondFlagNerve X).characteristicMapAt (mk d) F q) := by
  unfold regularFlagMass
  rw [realizationBadMass_chart,realizationBadMass_chart,realizationBadMass_chart]
  unfold vertexBadMass weightMass
  simp only [mix]
  simp_rw [add_mul,mul_assoc]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]

end SSet
