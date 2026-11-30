module

public import Mathlib
public import AutomaticCoherence.OrderedPrismGraphMass

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory unitInterval OrdinaryKanMappingPath NativeOrdinaryPrism
universe u

private def graph {n : ℕ} (s : Fin (n+1) →o Fin 2) : Finset (Fin (n+1) × Fin 2) :=
  Finset.univ.image fun i => (i,s i)

private theorem mem_graph {n : ℕ} (s : Fin (n+1) →o Fin 2) (p : Fin (n+1) × Fin 2) :
    p∈graph s ↔ p.2=s p.1 := by
  rcases p with ⟨i,t⟩
  simp [graph,Prod.ext_iff,eq_comm]

private theorem graph_chain {n : ℕ} (s : Fin (n+1) →o Fin 2) : IsChain (graph s) := by
  intro p hp q hq
  obtain ⟨i,rfl⟩ : ∃ i, p=(i,s i) := ⟨p.1,Prod.ext rfl (mem_graph s _ |>.mp hp)⟩
  obtain ⟨j,rfl⟩ : ∃ j, q=(j,s j) := ⟨q.1,Prod.ext rfl (mem_graph s _ |>.mp hq)⟩
  exact (le_total i j).imp (fun h => ⟨h,s.monotone h⟩) (fun h => ⟨h,s.monotone h⟩)

private theorem graph_ne {n : ℕ} (s : Fin (n+1) →o Fin 2) : (graph s).Nonempty :=
  ⟨(0,s 0),(mem_graph s _).mpr rfl⟩

private def identGraph {n : ℕ} (s : Fin (n+1) →o Fin 2) : ↥(graph s) ≃o Fin (n+1) where
  toFun p := p.val.1
  invFun i := ⟨(i,s i),(mem_graph s _).mpr rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((mem_graph s _).mp p.property).symm)
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change a.val.1 ≤ b.val.1 ↔ a.val.1 ≤ b.val.1 ∧ a.val.2 ≤ b.val.2
    rw [(mem_graph s _).mp a.property,(mem_graph s _).mp b.property]
    exact ⟨fun h => ⟨h,s.monotone h⟩,And.left⟩

theorem standardPrism_graph {n : ℕ} (s : Fin (n+1) →o Fin 2) (x : (mk n).toTopObj) :
    standardPrism.{u} n (intervalRead (toTopMap (Hom.mk s : mk n ⟶ mk 1) x),x) =
      (Prism.{u} (mk n)).characteristicMapAt (mk n) (prismPoint (mk n) s) x := by
  classical
  let z := (intervalRead (toTopMap (Hom.mk s : mk n ⟶ mk 1) x),x)
  obtain ⟨j,hj⟩ := chamber_cover z
  let T := graph s ∩ positions j
  have zg (p : Fin (n+1)×Fin 2) (hp : p∉graph s) : mass z p=0 := by
    rw [graphMass,if_neg]
    exact fun h => hp ((mem_graph s _).mpr h)
  have zj (p : Fin (n+1)×Fin 2) (hp : p∉positions j) : mass z p=0 :=
    mass_supported ⟨z,hj⟩ p hp
  have zt (p : Fin (n+1)×Fin 2) (hp : p∉T) : mass z p=0 := by
    by_cases h : p∈graph s
    · exact zj p (fun k => hp (Finset.mem_inter.mpr ⟨h,k⟩))
    · exact zg p h
  let sum := full_sum_of_support z zt
  let sumG := full_sum_of_support z zg
  let G := graph_chain s
  let gn := graph_ne s
  let e := (massIso G gn).trans (identGraph s)
  let f : mk (massDim (graph s)) ⟶ mk n := Hom.mk e.toOrderEmbedding.toOrderHom
  let N := (Prism.{u} (mk n))
  have la : N.map f.op (prismPoint (mk n) s)=finMassLabel G gn := by
    apply ULift.ext; apply OrderHom.ext; funext i
    change (e i,s (e i))=(massIso G gn i).val
    refine Prod.ext ?_ ?_
    · rfl
    ·
      exact ((mem_graph s _).mp (massIso G gn i).property).symm
  have pt : toTopMap f (finMassPoint G gn (mass z) sumG)=x := by
    apply toTopObj.ext; funext i
    change (∑ a ∈ Finset.univ.filter (fun a => e a=i), mass z (massIso G gn a).val)=x.val i
    rw [Finset.sum_filter,Finset.sum_eq_single (e.symm i)]
    · rw [if_pos (e.apply_symm_apply i), graphMass,if_pos]
      · exact congrArg (fun j => x.val j) (e.apply_symm_apply i)
      · exact (mem_graph s _).mp (massIso G gn (e.symm i)).property
    · intro b _ hb
      rw [if_neg (fun h => hb (e.injective (h.trans (e.apply_symm_apply i).symm)))]
    · simp
  let ch : IsChain T := fun p hp q hq => G p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1
  let ne := nonempty_of_supported_sum sum
  have left := realizedFinMass_subset.{u} ch ne G gn Finset.inter_subset_left (mass z) sum sumG
    (fun p _ => zt p)
  have right := realizedFinMass_subset.{u} ch ne (positions_chain j) (positions_nonempty j)
    Finset.inter_subset_right (mass z) sum (full_sum_of_support z zj) (fun p _ => zt p)
  erw [standardPrism_chart j ⟨z,hj⟩,chamber_realizes_mass]
  refine right.symm.trans (left.trans ?_)
  change N.characteristicMapAt _ (finMassLabel G gn) (finMassPoint G gn (mass z) sumG)=_
  erw [←la,N.characteristicMapAt_naturality,pt]

/-- Arbitrary monotone charts, including degenerate and repeated vertices,
round-trip literally through the ordered geometric prism. -/
theorem standardPrism_coordinates {n d : ℕ} (p : (Prism.{u} (mk n)).obj (op (mk d)))
    (x : (mk d).toTopObj) :
    standardPrism.{u} n (geometricPrismCoordinate p x) =
      (Prism.{u} (mk n)).characteristicMapAt (mk d) p x := by
  let s := time (a:=mk d) (b:=mk n) p
  let f := projection (a:=mk d) (b:=mk n) p
  change standardPrism.{u} n (intervalRead (toTopMap (Hom.mk s : mk d ⟶ mk 1) x),
    toTopMap (Hom.mk f.toOrderHom : mk d ⟶ mk n) x)=_
  have E := standardPrism_natural.{u} (n:=d) (m:=n) f.toOrderHom
    (intervalRead (toTopMap (Hom.mk s : mk d ⟶ mk 1) x),x)
  change SSet.nnToTop.map (orderedNerveMap.{u} (ordinalProduct f.toOrderHom))
    (standardPrism.{u} d (intervalRead (toTopMap (Hom.mk s : mk d ⟶ mk 1) x),x)) = _ at E
  erw [←E,standardPrism_graph,characteristicMapAt_map]
  rfl

end SSet.OrderedPrismMass
