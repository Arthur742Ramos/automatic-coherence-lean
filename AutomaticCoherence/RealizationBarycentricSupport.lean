module

public import AutomaticCoherence.RealizationSimplexSupport
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
namespace SimplexCategory

/-- The exact nonzero support of a geometric simplex point. -/
noncomputable def barycentricSupport {n : SimplexCategory} (x : n.toTopObj) :
    Finset (Fin (n.len+1)) := Finset.univ.filter (fun j => 0<x.val j)

theorem mem_barycentricSupport {n : SimplexCategory} (x : n.toTopObj) (i : Fin (n.len+1)) :
    i ∈ barycentricSupport x ↔ 0<x.val i := by simp [barycentricSupport]

theorem barycentricSupport_nonempty {n : SimplexCategory} (x : n.toTopObj) :
    (barycentricSupport x).Nonempty := by
  by_contra h
  have hz (i : Fin (n.len+1)) : x.val i=0 := by
    have hni : i ∉ barycentricSupport x := fun hi => h ⟨i,hi⟩
    have hn := mt (mem_barycentricSupport x i).mpr hni
    exact le_antisymm (le_of_not_gt hn) (zero_le)
  have hsum : ∑ i : Fin (n.len+1), x.val i=1 := x.property
  simp [hz] at hsum

/-- Pushing barycentric coordinates along a simplex map sends the positive
support to its ordinary set image; no cancellation can erase a point. -/
theorem barycentricSupport_toTopMap {a b : SimplexCategory} (f : a ⟶ b) (x : a.toTopObj) :
    barycentricSupport (toTopMap f x) = (barycentricSupport x).image f.toOrderHom := by
  classical
  ext i
  rw [mem_barycentricSupport, Finset.mem_image]
  change (0 < ∑ j ∈ Finset.univ.filter (fun j => f.toOrderHom j=i), x.val j) ↔ _
  constructor
  · intro h
    by_contra hc
    have hz (j : Fin (a.len+1)) (hj : j∈Finset.univ.filter (fun j => f.toOrderHom j=i)) :
        x.val j=0 := by
      have hji := (Finset.mem_filter.mp hj).2
      have he : j ∉ barycentricSupport x := fun hp => hc ⟨j,hp,hji⟩
      exact le_antisymm (le_of_not_gt (mt (mem_barycentricSupport x j).mpr he)) (zero_le)
    have he : ∑ j ∈ Finset.univ.filter (fun j => f.toOrderHom j=i), x.val j=0 :=
      Finset.sum_eq_zero hz
    rw [he] at h
    exact (lt_irrefl 0 h)
  · rintro ⟨j,hj,rfl⟩
    have h := (mem_barycentricSupport x j).mp hj
    have hh : j ∈ Finset.univ.filter (fun k => f.toOrderHom k=f.toOrderHom j) := by simp
    exact h.trans_le (Finset.single_le_sum (fun _ _ => zero_le) hh)

/-- Exact face factorization of every barycentric point: enumerate its
nonzero support in order, restrict coordinates to it, then push the
positive vector along the resulting monotone injection. -/
theorem barycentricPositiveFace {n : SimplexCategory} (x : n.toTopObj) :
    ∃ (m : Nat) (f : mk m ⟶ n) (_ : Mono f) (t : (mk m).toTopObj),
      toTopMap f t=x ∧ (∀ j : Fin (m+1), 0<t.val j) ∧
      Set.range f.toOrderHom = barycentricSupport x := by
  classical
  let s := barycentricSupport x
  let m := s.card-1
  have hs : s.card=m+1 := by
    have h := Finset.card_pos.mpr (barycentricSupport_nonempty x)
    change s.card = s.card-1+1
    exact (Nat.sub_add_cancel h).symm
  let fe := s.orderEmbOfFin hs
  let f : mk m ⟶ n := Hom.mk fe.toOrderHom
  have hf : Mono f := mono_iff_injective.2 fe.injective
  have hx (j) (hj : j∉s) : x.val j=0 :=
    le_antisymm (le_of_not_gt (mt (mem_barycentricSupport x j).mpr hj)) (zero_le)
  let t : (mk m).toTopObj := ⟨fun j => x.val (fe j),by
    change ∑ j : Fin (m+1), x.val (fe j)=1
    have hsum : (∑ j ∈ Finset.univ.map fe.toEmbedding, x.val j) =
        ∑ j : Fin (m+1), x.val (fe j) :=
      Finset.sum_map Finset.univ fe.toEmbedding (fun j => x.val j)
    rw [←hsum]
    change (∑ j ∈ Finset.univ.map (s.orderEmbOfFin hs).toEmbedding, x.val j) = 1
    rw [Finset.map_orderEmbOfFin_univ s hs]
    exact (Finset.sum_subset (Finset.subset_univ s) (fun j _ hz => hx j hz)).trans x.property⟩
  refine ⟨m,f,hf,t,?_,?_,Finset.range_orderEmbOfFin s hs⟩
  · apply toTopObj.ext
    funext i
    change ∑ k ∈ Finset.univ.filter (fun k => fe k=i), x.val (fe k)=x.val i
    by_cases h : i∈s
    · have he : ∃ k, fe k=i := by
        change i∈Set.range fe
        rw [Finset.range_orderEmbOfFin s hs]
        exact h
      obtain ⟨k,rfl⟩ := he
      have eq : Finset.univ.filter (fun l => fe l=fe k) = {k} := by
        ext l
        simp [fe.injective.eq_iff]
      rw [eq,Finset.sum_singleton]
    · rw [hx i h]
      apply Finset.sum_eq_zero
      intro j hj
      have eq := (Finset.mem_filter.mp hj).2
      rw [eq,hx i h]
  · intro j
    exact (mem_barycentricSupport x (fe j)).mp (Finset.orderEmbOfFin_mem s hs j)

end SimplexCategory
