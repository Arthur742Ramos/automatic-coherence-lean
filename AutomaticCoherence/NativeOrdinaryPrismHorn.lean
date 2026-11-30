module

public import Mathlib
public import AutomaticCoherence.NativeOrdinaryPrismLayer

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeOrdinaryPrism
universe u

theorem pivotProjUnique {n : Nat} (k : Fin (n+1)) {j i : Fin (n+2)}
    (jl : j≠lowerPivot k) (ju : j≠upperPivot k)
    (e : (pivotSlot k i).1=(pivotSlot k j).1) : i=j := by
  have jl' : j.val≠k.val := fun e => jl (Fin.ext e)
  have ju' : j.val≠k.val+1 := fun e => ju (Fin.ext e)
  apply Fin.ext
  unfold pivotSlot at e
  split at e <;> split at e <;>
    have h := congrArg Fin.val e <;> simp only at h <;> omega

theorem pivotTopAbove {n : Nat} {k : Fin (n+1)} {j : Fin (n+2)} :
    ((pivotSlot k j).2=1 → k.val+1≤(pivotSlot k j).1.val) ↔ j≠upperPivot k := by
  constructor
  · rintro h rfl
    rw [pivotSlot_upper] at h
    exact Nat.not_succ_le_self _ (h rfl)
  · intro ne
    have hne : j.val≠k.val+1 := fun e => ne (Fin.ext e)
    unfold pivotSlot
    split
    · intro h
      exact False.elim ((show (0 : Fin 2)≠1 by decide) h)
    · intro _
      change _ ≤ j.val-1
      omega

theorem pivot_exact_horn {n : Nat} (k : Fin (n+1)) (a : SimplexCategoryᵒᵖ)
    (q : (Δ[n+1] : SSet.{u}).obj a) :
    (pivotChart k).app a q∈(layer n (k.val+1)).obj a ↔
      q∈(SSet.horn (n+1) (lowerPivot k)).obj a := by
  rw [OrderedCylinderCertificate.hornSlots]
  let f := (stdSimplex.objEquiv q).toOrderHom
  change ((∃ j : Fin (n+1), ∀ i, (pivotSlot k (f i)).1≠j) ∨
       ∀ i, (pivotSlot k (f i)).2=1 → k.val+1≤(pivotSlot k (f i)).1.val) ↔
    ∃ j : Fin (n+2), j≠lowerPivot k ∧ ∀ i, f i≠j
  have lu : upperPivot k≠lowerPivot k := by
    intro e
    have h := congrArg Fin.val e
    change k.val+1=k.val at h
    omega
  constructor
  · rintro (missing | threshold)
    · obtain ⟨j,miss⟩ := missing
      by_cases eq : j=k
      · exact ⟨upperPivot k,lu,fun i e => miss i (by rw [e,pivotSlot_upper,eq])⟩
      · have existsSlot : ∃ l, pivotSlot k l=(j,if j ≤ k then 0 else 1) := by
          apply pivotSlot_lookup
          by_cases le : j ≤ k
          · simp [le,show (0 : Fin 2)≠1 by decide]
          · have ge := le_of_not_ge le
            simp [le,ge,show (1 : Fin 2)≠0 by decide]
        obtain ⟨l,r⟩ := existsSlot
        refine ⟨l,fun e => eq ?_,fun i e => miss i (by rw [e,r])⟩
        rw [e,pivotSlot_lower] at r
        exact (congrArg Prod.fst r).symm
    · exact ⟨upperPivot k,lu,fun i => pivotTopAbove.mp (threshold i)⟩
  · rintro ⟨j,jl,omitted⟩
    by_cases ju : j=upperPivot k
    · exact Or.inr (fun i => pivotTopAbove.mpr (ju ▸ omitted i))
    · exact Or.inl ⟨(pivotSlot k j).1,fun i e => omitted i (pivotProjUnique k jl ju e)⟩

theorem finitePrism_filtration (n : Nat) :
    NativeHornFiltration (layer.{u} n (n+1))
      (⊤ : (orderedNerve.{u} (P n)).Subcomplex) := by
  have down (d : Nat) (hd : d ≤ n+1) :
      NativeHornFiltration (layer.{u} n (n+1)) (layer n (n+1-d)) := by
    induction d with
    | zero => simpa using NativeHornFiltration.refl (layer.{u} n (n+1))
    | succ d ih =>
      let k : Fin (n+1) := ⟨n+1-(d+1),by omega⟩
      have e : n+1-d=k.val+1 := by dsimp [k]; omega
      have start := ih (by omega)
      rw [e] at start
      change NativeHornFiltration _ (layer n k.val)
      rw [layer_attach k]
      exact .extend start (lowerPivot k) (pivotChart k) (pivotChart_inj k) (pivot_exact_horn k)
  simpa [layer_zero] using down (n+1) le_rfl

end SSet.NativeOrdinaryPrism
