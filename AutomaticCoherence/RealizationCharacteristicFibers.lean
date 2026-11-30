module

public import AutomaticCoherence.RealizationWeakTopology
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SimplexCategory

private noncomputable def ofStdSimplex (a : SimplexCategory) (x : stdSimplex ℝ (Fin (a.len+1))) :
    a.toTopObj :=
  ⟨fun i => Real.toNNReal (x.val i), by
    have e : ∑ i : Fin (a.len+1), x.val i = 1 := x.property.2
    apply NNReal.eq
    push_cast
    simpa only [Real.coe_toNNReal _ (x.property.1 _)] using e⟩

theorem toTopObj_compact (a : SimplexCategory) : CompactSpace a.toTopObj := by
  have h : Continuous (ofStdSimplex a) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_real_toNNReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have he : Function.Surjective (ofStdSimplex a) := by
    intro x
    refine ⟨⟨(fun i => (x.val i : ℝ)),⟨fun i => (x.val i).property,?_⟩⟩,?_⟩
    · have eq : ∑ i : Fin (a.len+1), x.val i = 1 := x.property
      change (∑ i : Fin (a.len+1), (x.val i : ℝ)) = 1
      exact_mod_cast eq
    · apply toTopObj.ext
      funext i
      change Real.toNNReal (x.val i : ℝ) = x.val i
      simp
  exact ⟨he.range_eq ▸ isCompact_range h⟩

end SimplexCategory

namespace SSet
open SimplexCategory

private instance finite_ord_hom (a b : SimplexCategory) : Finite (a⟶b) :=
  Finite.of_injective (fun f : a⟶b => f.toOrderHom.toFun)
    (fun _ _ h => Hom.ext _ _ (OrderHom.ext _ _ h))

private def FiberIndex (a b : SimplexCategory) :=
  Σ k : Fin (a.len+1), (mk k.val ⟶ a) × (mk k.val ⟶ b)

private noncomputable def fiberPiece (X : SSet.{u}) {a : SimplexCategory}
    (x : X.obj (op a)) {m : Nat} (w : X.nonDegenerate m) (v : (mk m).toTopObj)
    (i : FiberIndex a (mk m)) : Set a.toTopObj := by
  classical
  exact if X.map i.2.1.op x = X.map i.2.2.op w.val then
    toTopMap i.2.1 '' {p | toTopMap i.2.2 p = v} else ∅

private theorem fiberPiece_closed (X : SSet.{u}) {a : SimplexCategory}
    (x : X.obj (op a)) {m : Nat} (w : X.nonDegenerate m) (v : (mk m).toTopObj)
    (i : FiberIndex a (mk m)) : IsClosed (fiberPiece X x w v i) := by
  letI : CompactSpace (mk i.1.val).toTopObj := toTopObj_compact _
  unfold fiberPiece
  split_ifs
  · exact (continuous_toTopMap i.2.1).isClosedMap _
      (isClosed_eq (continuous_toTopMap i.2.2) continuous_const)
  · exact isClosed_empty

private theorem positiveCell_coords_eq {X : SSet.{u}} {m : Nat} {w w' : X.nonDegenerate m}
    {v v' : (mk m).toTopObj} {pv : ∀ i : Fin (m+1), 0<v.val i}
    {pv' : ∀ i : Fin (m+1), 0<v'.val i}
    (e : (⟨m,w,⟨v,pv⟩⟩ : InteriorCellPoint X) = ⟨m,w',⟨v',pv'⟩⟩) :
    w=w' ∧ v=v' := by
  have hh := eq_of_heq (Sigma.ext_iff.mp e).2
  exact ⟨congrArg Prod.fst hh, congrArg (fun e => e.2.val) hh⟩

private theorem characteristic_fiber (X : SSet.{u}) {a : SimplexCategory}
    (x : X.obj (op a)) {m : Nat} (w : X.nonDegenerate m) (v : (mk m).toTopObj)
    (pv : ∀ i : Fin (m+1), 0<v.val i) :
    X.characteristicMapAt a x ⁻¹' {X.characteristicMapAt (mk m) w.val v} =
       ⋃ i : FiberIndex a (mk m), fiberPiece X x w v i := by
  classical
  ext t
  simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨k,f,fm,p,hp,pp,_⟩ := barycentricPositiveFace t
    letI : Mono f := fm
    obtain ⟨d,g,eg,z,hz⟩ := X.exists_nonDegenerate (X.map f.op x)
    letI : Epi g := eg
    have eval : X.characteristicMapAt (mk d) z.val (toTopMap g p) =
        X.characteristicMapAt (mk m) w.val v := by
      rw [←X.characteristicMapAt_naturality g,←hz,
        X.characteristicMapAt_naturality f,hp,h]
    have e := (X.interiorCellEquiv).injective
      (show X.interiorCellEquiv ⟨d,z,⟨toTopMap g p,fun i => toTopMap_positive_of_epi g p pp i⟩⟩ =
        X.interiorCellEquiv ⟨m,w,⟨v,pv⟩⟩ from eval)
    have em : d=m := congrArg Sigma.fst e
    subst d
    obtain ⟨ez,ep⟩ := positiveCell_coords_eq e
    subst z
    let idx : FiberIndex a (mk m) := ⟨⟨k, by have := len_le_of_mono f; simp at this; omega⟩,f,g⟩
    refine ⟨idx,?_⟩
    unfold fiberPiece
    change t ∈ (if X.map f.op x = X.map g.op w.val then
      toTopMap f '' {p | toTopMap g p = v} else ∅)
    rw [if_pos hz]
    exact ⟨p,ep,hp⟩
  · rintro ⟨i,hi⟩
    unfold fiberPiece at hi
    split_ifs at hi with he
    · obtain ⟨p,hp,rfl⟩ := hi
      change toTopMap i.2.2 p=v at hp
      rw [←X.characteristicMapAt_naturality i.2.1,he,X.characteristicMapAt_naturality i.2.2,hp]
    · exact False.elim hi

/-- Fibers of single points are closed in every realized characteristic
simplex; this uses only finitely many affine face/degeneracy factorizations. -/
theorem isClosed_characteristic_fiber (X : SSet.{u}) (a : SimplexCategory)
    (x : X.obj (op a)) (t : SSet.nnToTop.obj X) :
    IsClosed (X.characteristicMapAt a x ⁻¹' {t}) := by
  haveI (a b : SimplexCategory) : Finite (FiberIndex a b) := by
    unfold FiberIndex
    classical
    letI (k : Fin (a.len+1)) : Fintype ((mk k.val ⟶ a) × (mk k.val ⟶ b)) := Fintype.ofFinite _
    exact Finite.of_fintype _
  obtain ⟨m,w,v,e,pv⟩ := X.exists_positive_nondegenerate_characteristic_preimage t
  rw [←e,X.characteristic_fiber x w v pv]
  exact isClosed_iUnion_of_finite (fun i => fiberPiece_closed X x w v i)

end SSet
