module

public import Mathlib
public import AutomaticCoherence.RelativeOrderedCarrier
public import AutomaticCoherence.RealizationSubcomplexEmbedding

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SimplexCategory
open scoped NNReal

/-- A named barycentric vertex as a literal geometric simplex map. -/
noncomputable def geometricVertex (a : SimplexCategory) (i : Fin (a.len+1)) : a.toTopObj :=
  toTopMap (const (mk 0) a i) (default : (mk 0).toTopObj)

theorem toTopMap_geometricVertex {a b : SimplexCategory} (f : a ⟶ b)
    (i : Fin (a.len+1)) :
    toTopMap f (geometricVertex a i) = geometricVertex b (f.toOrderHom i) := by
  unfold geometricVertex
  rw [←toTopMap_comp_point,const_comp]

theorem geometricVertex_injective (a : SimplexCategory) :
    Function.Injective (geometricVertex a) := by
  intro i j e
  have one : (default : (mk 0).toTopObj).val 0 = 1 := by
    simp
  classical
  have form (i j : Fin (a.len + 1)) :
      (geometricVertex a i).val j = if i=j then 1 else 0 := by
    change (∑ k ∈ Finset.univ.filter (fun k : Fin 1 => i=j),
      (default : (mk 0).toTopObj).val k) = _
    by_cases h : i=j <;> simp [h,one]
  by_contra h
  have h' := congrArg (fun x : a.toTopObj => x.val i) e
  change (geometricVertex a i).val i = (geometricVertex a j).val i at h'
  rw [form,form,if_pos rfl,if_neg (fun k => h k.symm)] at h'
  exact one_ne_zero h'

end SimplexCategory

namespace SSet
open SimplexCategory
open scoped NNReal

private noncomputable def inside (a : SimplexCategory) : a.toTopObj :=
  ⟨fun _ => (a.len+1 : NNReal)⁻¹, by
    change (∑ _j : Fin (a.len+1), (a.len+1 : NNReal)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)⟩

/-- A full geometric boundary in an actual embedded simplex carrier
lifts to a simplex with the literal original boundary. Only the
carrier's realized vertices need be distinct. No chosen filler is
assumed to map back through the realization unit. -/
theorem exists_ordered_filler_of_geometric_boundary_in_carrier
    (X : SSet.{u}) {n m : ℕ} (hn : 1 ≤ n) (x : X.obj (op (mk m)))
    (hx : Function.Injective (fun i : Fin (m+1) =>
      X.characteristicMapAt (mk m) x (geometricVertex (mk m) i)))
    (Y : Fin (n+2) → X.obj (op (mk n)))
    (F : C((mk (n+1)).toTopObj,SSet.nnToTop.obj X))
    (boundary : ∀ i t, F (toTopMap (δ i) t) = X.characteristicMapAt (mk n) (Y i) t)
    (carrier : ∀ t, F t ∈ Set.range (X.characteristicMapAt (mk m) x)) :
    ∃ T : X.obj (op (mk (n+1))), ∀ i : Fin (n+2), X.map (δ i).op T = Y i := by
  let A := SSet.Subcomplex.ofSimplex x
  have hc : Set.range (X.characteristicMapAt (mk m) x) ⊆
      Set.range (SSet.nnToTop.map A.ι) := by
    rintro y ⟨t,rfl⟩
    exact ⟨A.toSSet.characteristicMapAt (mk m) ⟨x,SSet.Subcomplex.mem_ofSimplex_obj x⟩ t,
      characteristicMapAt_map A.ι _ _ _⟩
  have lifts (i : Fin (n+2)) :
      ∃ G : mk n ⟶ mk m, X.map G.op x = Y i := by
    apply (SSet.Subcomplex.mem_ofSimplex_obj_iff x (Y i)).mp
    apply A.mem_of_characteristic_positive_in_range (mk n) (Y i) (inside (mk n))
    · intro j
      change 0 < (n+1 : NNReal)⁻¹
      positivity
    · rw [←boundary]
      exact hc (carrier _)
  choose G hG using lifts
  have hg (i : Fin (n+2)) (t : Fin (n+1)) :
      F (geometricVertex (mk (n+1)) (i.succAbove t)) =
        X.characteristicMapAt (mk m) x (geometricVertex (mk m) ((G i).toOrderHom t)) := by
    have e := boundary i (geometricVertex (mk n) t)
    rw [toTopMap_geometricVertex,←hG,X.characteristicMapAt_naturality,toTopMap_geometricVertex] at e
    exact e
  have compat (i j : Fin (n+2)) (s t : Fin (n+1))
      (he : i.succAbove s = j.succAbove t) :
      (G i).toOrderHom s = (G j).toOrderHom t := by
    apply hx
    dsimp only
    rw [←hg,←hg,he]
  obtain ⟨H,hH,_⟩ := exists_unique_ordered_carrier_filler hn G compat
  refine ⟨X.map H.op x,fun i => ?_⟩
  have hM := congrArg (fun f => X.map f.op x) (hH i)
  simpa only [op_comp,Functor.map_comp,types_comp_apply,hG] using hM

end SSet
