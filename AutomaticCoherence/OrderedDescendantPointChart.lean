module

public import Mathlib
public import AutomaticCoherence.DescendantPositiveWeightRecovery
public import AutomaticCoherence.NativeSubdivisionSourcePair

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal
namespace SSet
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
universe u

noncomputable section
variable {n k : Nat} (order : LinearOrder (ActiveVertex n (k+1)))
private abbrev Y (n k : Nat) (order : LinearOrder (ActiveVertex n (k+1))) := orderedDescendantSSet.{u} n k order

abbrev orderedGridCoordinates : C(SSet.nnToTop.obj (Y n k order),(mk n).toTopObj) :=
  (orderedDescendantCoordinates n k order).descend

theorem orderedGridCoordinates_chart {d : Nat} (p : (Y n k order).obj (op (mk d)))
    (w : (mk d).toTopObj) :
    orderedGridCoordinates order ((Y n k order).characteristicMapAt (mk d) p w) =
      affineBlend w (fun j => (p.down.val j).coord) :=
  (orderedDescendantCoordinates n k order).descend_characteristic (mk d) p w

private theorem gridChart_strict {d : Nat}
    (p : (Y n k order).nonDegenerate d) :
    @StrictMono (Fin (d+1)) (ActiveVertex n (k+1)) _ order.toPreorder
      (fun j => p.val.down.val j) := by
  letI := order
  cases d with
  | zero => intro i j h; omega
  | succ d =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply lt_of_le_of_ne (p.val.down.val.monotone i.castSucc_le_succ)
    intro e
    have nd := p.property
    erw [SSet.mem_nonDegenerate_iff_notMem_degenerate,SSet.degenerate_eq_iUnion_range_σ] at nd
    apply nd
    apply Set.mem_iUnion.mpr
    refine ⟨i,(Y n k order).δ i.succ p.val,?_⟩
    apply ULift.ext
    apply Subtype.ext
    apply OrderHom.ext
    funext j
    change p.val.down.val (i.succ.succAbove (i.predAbove j)) = p.val.down.val j
    have h : i.succ.succAbove (i.predAbove j) = if j=i.succ then i.castSucc else j := by
      by_cases jj : j=i.succ
      · subst j
        rw [Fin.predAbove_succ_self,if_pos rfl,
          Fin.succAbove_of_castSucc_lt _ _ i.castSucc_lt_succ]
      · rw [Fin.succ_succAbove_predAbove jj,if_neg jj]
    by_cases jj : j=i.succ
    · rw [h,if_pos jj,jj,e]
    · rw [h,if_neg jj]

private theorem sorted_slots_unique {V : Type*} [LinearOrder V] {d : Nat}
    {x y : Fin d → V} (hx : StrictMono x) (hy : StrictMono y)
    (same : Set.range x = Set.range y) : x=y := by
  classical
  let σ (i : Fin d) := ((Set.ext_iff.mp same (x i)).mp (Set.mem_range_self i)).choose
  have e (i : Fin d) : y (σ i)=x i :=
    ((Set.ext_iff.mp same (x i)).mp (Set.mem_range_self i)).choose_spec
  have m : StrictMono σ := fun i j h => hy.lt_iff_lt.mp ((e i).symm ▸ (e j).symm ▸ hx h)
  have onto : Function.Surjective σ := Finite.surjective_of_injective m.injective
  let E := StrictMono.orderIsoOfSurjective σ m onto
  have eq : E=OrderIso.refl _ := Subsingleton.elim _ _
  funext i
  have k : σ i=i := congrArg (fun R : Fin d ≃o Fin d => R i) eq
  rw [←e i,k]

/-- Injectivity of the concrete affine realization for any global
linear ordering of the physical source vertices. -/
theorem orderedGridCoordinates_injective : Function.Injective (orderedGridCoordinates.{u} order) := by
  classical
  letI := order
  intro x y eq
  obtain ⟨d,P,p,hx,hp⟩ := (Y n k order).exists_positive_nondegenerate_characteristic_preimage x
  obtain ⟨c,Q,q,hy,hq⟩ := (Y n k order).exists_positive_nondegenerate_characteristic_preimage y
  erw [←hx,←hy,orderedGridCoordinates_chart,orderedGridCoordinates_chart] at eq
  let a (i : Fin (d+1)) := (P.val.down.val i).val
  let b (i : Fin (c+1)) := (Q.val.down.val i).val
  have ia : Function.Injective a := fun _ _ h =>
    (gridChart_strict order P).injective (Subtype.ext h)
  have ib : Function.Injective b := fun _ _ h =>
    (gridChart_strict order Q).injective (Subtype.ext h)
  let sa := Finset.univ.image a
  let sb := Finset.univ.image b
  let wa (z : Label (Fin (n+1)) (k+1)) : NNReal :=
    if h : ∃ j, a j=z then p.val h.choose else 0
  let wb (z : Label (Fin (n+1)) (k+1)) : NNReal :=
    if h : ∃ j, b j=z then q.val h.choose else 0
  have ea (j : Fin (d+1)) : wa (a j)=p.val j := by
    unfold wa
    rw [dif_pos ⟨j,rfl⟩]
    exact congrArg p.val (ia (Exists.choose_spec (⟨j,rfl⟩ : ∃ l,a l=a j)))
  have eb (j : Fin (c+1)) : wb (b j)=q.val j := by
    unfold wb
    rw [dif_pos ⟨j,rfl⟩]
    exact congrArg q.val (ib (Exists.choose_spec (⟨j,rfl⟩ : ∃ l,b l=b j)))
  have pA (z) (h : z∈sa) : 0 < wa z := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rw [ea]
    exact hp j
  have pB (z) (h : z∈sb) : 0 < wb z := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rw [eb]
    exact hq j
  have allowedA : ∃ T, Descendant Finset.univ (k+1) T ∧ sa⊆T := by
    obtain ⟨T,hT,sub⟩ := P.val.down.property
    exact ⟨T,hT,fun z hz => by obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz; exact sub j⟩
  have allowedB : ∃ T, Descendant Finset.univ (k+1) T ∧ sb⊆T := by
    obtain ⟨T,hT,sub⟩ := Q.val.down.property
    exact ⟨T,hT,fun z hz => by obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz; exact sub j⟩
  have evalEq : BarycentricChains.evaluation n (k+1) sa wa=BarycentricChains.evaluation n (k+1) sb wb := by
    funext i
    unfold BarycentricChains.evaluation
    change (∑ z ∈ Finset.univ.image a, (wa z : ℝ) * point (e n) (k+1) z i)=
      ∑ z ∈ Finset.univ.image b, (wb z : ℝ) * point (e n) (k+1) z i
    rw [Finset.sum_image ia.injOn,Finset.sum_image ib.injOn]
    simp_rw [ea,eb]
    have h := congrArg (fun r : (mk n).toTopObj => (r.val i : ℝ)) eq
    change ((∑ j, p.val j*(P.val.down.val j).coord.val i : NNReal) : ℝ)=
      ((∑ j, q.val j*(Q.val.down.val j).coord.val i : NNReal) : ℝ) at h
    simpa only [NNReal.coe_sum,NNReal.coe_mul,ActiveVertex.coord_eq,a,b] using h
  obtain ⟨sEq,wEq⟩ := BarycentricChains.recover_descendant_weights n (k+1) sa sb wa wb allowedA allowedB pA pB evalEq
  have cardA : sa.card=d+1 := (Finset.card_image_of_injective _ ia).trans (by simp)
  have cardB : sb.card=c+1 := (Finset.card_image_of_injective _ ib).trans (by simp)
  have dc : d=c := by have h := congrArg Finset.card sEq; omega
  subst c
  have rangeEq : Set.range (fun j => P.val.down.val j) = Set.range (fun j => Q.val.down.val j) := by
    ext v
    have mA : v ∈ Set.range (fun j => P.val.down.val j) ↔ v.val∈sa := by
      constructor
      · rintro ⟨j,rfl⟩
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      · intro h
        obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
        exact ⟨j,Subtype.ext e⟩
    have mB : v ∈ Set.range (fun j => Q.val.down.val j) ↔ v.val∈sb := by
      constructor
      · rintro ⟨j,rfl⟩
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      · intro h
        obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
        exact ⟨j,Subtype.ext e⟩
    rw [mA,mB,sEq]
  have slots := sorted_slots_unique (gridChart_strict order P) (gridChart_strict order Q) rangeEq
  have simplex : P.val=Q.val := by
    apply ULift.ext
    apply Subtype.ext
    apply OrderHom.ext
    exact slots
  have values : p=q := by
    apply toTopObj.ext
    funext j
    have sb : a j=b j := congrArg Subtype.val (congrFun slots j)
    rw [←ea j,←eb j,←sb]
    exact wEq _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  rw [←hx,←hy,simplex,values]

end
end SSet
