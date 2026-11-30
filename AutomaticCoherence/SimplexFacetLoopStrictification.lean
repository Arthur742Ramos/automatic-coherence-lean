module

public import Mathlib
public import AutomaticCoherence.BoundaryNDRProductUnion
public import AutomaticCoherence.TopologicalSimplexMix

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval
universe u

namespace FacetLoopStrictification

abbrev P (n : Nat) := (mk n).toTopObj
abbrev A (n : Nat) := simplexCoordinateBoundary n

variable {n : Nat}
variable (L : C(I × A n,P n))
variable (facets : ∀ t (x : A n) i, x.val.val i=0 → (L (t,x)).val i=0)

private theorem blend_zero_coordinate (s : I) (a b : P n) (i : Fin (n+1))
    (ha : a.val i=0) (hb : b.val i=0) : (mix (mk n) s a b).val i=0 := by
  change toNNReal (symm s)*a.val i+toNNReal s*b.val i=0
  simp [ha,hb]

include facets
private theorem mixed_mem (s t : I) (x : A n) :
    mix (mk n) s (L (t,x)) x.val ∈ A n := by
  obtain ⟨i,hi⟩ := x.property
  exact ⟨i,blend_zero_coordinate _ _ _ i (facets t x i hi) hi⟩

/-- Contract a loop of coordinate motions to the fixed geometric point
through each marked facet simultaneously, rather than choosing a facet. -/
noncomputable def contract : C(I × (I × A n),A n) := by
  let raw : C(I × (I × A n),P n) := ⟨fun z => mix (mk n) z.1 (L z.2) z.2.2.val,
    (continuous_mix (mk n)).comp (continuous_fst.prodMk
      ((L.continuous.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))⟩
  have h (z : I × (I × A n)) : raw z ∈ A n := mixed_mem L facets z.1 z.2.1 z.2.2
  exact ⟨fun z => ⟨raw z,h z⟩,raw.continuous.subtype_mk h⟩

theorem contract_at_start (s : I) (x : A n) (h : L (0,x)=x.val) :
    contract L facets (s,(0,x))=x := by
  apply Subtype.ext
  change mix (mk n) s (L (0,x)) x.val=x.val
  rw [h,mix_self]

theorem contract_at_finish (s : I) (x : A n) (h : L (1,x)=x.val) :
    contract L facets (s,(1,x))=x := by
  apply Subtype.ext
  change mix (mk n) s (L (1,x)) x.val=x.val
  rw [h,mix_self]

theorem contract_finish (t : I) (x : A n) : contract L facets (1,(t,x))=x :=
  Subtype.ext (mix_one _ _ _)

abbrev PrismBoundary (n : Nat) : Set (I × P n) :=
  {p | (p.1=0 ∨ p.1=1) ∨ p.2∈A n}

variable {Y : Type u} [TopologicalSpace Y] {f g : C(P n,Y)}

noncomputable section

/-- Alter a homotopy on its entire side while fixing both end maps.
The side loop lifts into the actual original standard shell and has
two equal coordinate endpoints; the lifted loop is contracted
inside every true facet, then extended via product-union HEP. -/
theorem strictify (H : f.Homotopy g) (orig : C(A n,Y))
    (initial : ∀ x : A n, L (0,x)=x.val)
    (final : ∀ x : A n, L (1,x)=x.val)
    (along : ∀ t (x : A n), H (t,x.val)=orig ⟨L (t,x),by
      obtain ⟨i,hi⟩ := x.property
      exact ⟨i,facets t x i hi⟩⟩) :
    Nonempty (f.HomotopyRel g (A n)) := by
  classical
  let E := BoundaryNDR.productUnion BoundaryNDR.intervalEnds (FatCompatibleNDR.thinPair n)
  let side : Set (I × PrismBoundary n) := {p | p.2.val.2∈A n}
  let ends : Set (I × PrismBoundary n) := {p | p.2.val.1=0 ∨ p.2.val.1=1}
  let data (z : I × PrismBoundary n) : Y :=
    if h : z.2.val.2∈A n then orig (contract L facets (z.1,(z.2.val.1,⟨z.2.val.2,h⟩)))
    else H z.2.val
  have cside : IsClosed side :=
    (FatCompatibleNDR.thinPair n).isClosed.preimage
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have cends : IsClosed ends :=
    ((BoundaryNDR.intervalEnds).isClosed).preimage
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have cover : side ∪ ends=Set.univ := by
    ext z
    exact iff_true_intro (z.2.property.elim Or.inr Or.inl)
  have c₁ : ContinuousOn data side := by
    rw [continuousOn_iff_continuous_restrict]
    let args (z : side) : I × (I × A n) :=
      (z.val.1,(z.val.2.val.1,⟨z.val.2.val.2,z.property⟩))
    have cv : Continuous (fun z : side => z.val.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have ca : Continuous args :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp cv).prodMk ((continuous_snd.comp cv).subtype_mk _))
    convert orig.continuous.comp ((contract L facets).continuous.comp ca) using 1
    funext z
    change (if h : z.val.2.val.2∈A n then
      orig (contract L facets (z.val.1,(z.val.2.val.1,⟨z.val.2.val.2,h⟩))) else H z.val.2.val)=_
    rw [dif_pos (show z.val.2.val.2∈A n from z.property)]
    rfl
  have c₂ : ContinuousOn data ends := by
    apply (H.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.congr
    intro z hz
    have endz : z.2.val.1=0 ∨ z.2.val.1=1 := hz
    change (if h : z.2.val.2∈A n then _ else _) = H z.2.val
    by_cases h : z.2.val.2∈A n
    · rw [dif_pos h]
      let x : A n := ⟨z.2.val.2,h⟩
      rcases endz with z0|z1
      · change orig (contract L facets (z.1,(z.2.val.1,x)))=H (z.2.val.1,x.val)
        rw [z0,contract_at_start L facets z.1 x (initial x),along 0 x]
        exact congrArg orig (Subtype.ext (initial x).symm)
      · change orig (contract L facets (z.1,(z.2.val.1,x)))=H (z.2.val.1,x.val)
        rw [z1,contract_at_finish L facets z.1 x (final x),along 1 x]
        exact congrArg orig (Subtype.ext (final x).symm)
    · rw [dif_neg h]
  have cdata : Continuous data := by
    have c := c₁.union_of_isClosed c₂ cside cends
    rwa [cover,continuousOn_univ] at c
  have base : ∀ z : PrismBoundary n, data (0,z)=H z.val := by
    intro z
    change (if h : z.val.2∈A n then _ else _) = H z.val
    by_cases h : z.val.2∈A n
    · rw [dif_pos h]
      let x : A n := ⟨z.val.2,h⟩
      change orig (contract L facets (0,(z.val.1,x)))=H (z.val.1,x.val)
      rw [along z.val.1 x]
      apply congrArg orig
      exact Subtype.ext (mix_zero _ _ _)
    · rw [dif_neg h]
  let H' := E.extendHomotopy H.toContinuousMap ⟨data,cdata⟩ base
  let K : C(I × P n,Y) := H'.comp ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩
  have calc_end (t : I) (x : P n) (h : t=0 ∨ t=1) : K (t,x)=H (t,x) := by
    let z : PrismBoundary n := ⟨(t,x),Or.inl h⟩
    change H' (1,z.val)=H z.val
    rw [E.extendHomotopy_side]
    change data (1,z)=H z.val
    by_cases e : x∈A n
    · change (if hx : z.val.2∈A n then _ else _) = _
      rw [dif_pos (show z.val.2∈A n from e)]
      let y : A n := ⟨x,e⟩
      change orig (contract L facets (1,(t,y)))=H (t,y.val)
      rw [contract_finish L facets,along t y]
      rcases h with rfl|rfl
      · exact congrArg orig (Subtype.ext (initial y).symm)
      · exact congrArg orig (Subtype.ext (final y).symm)
    · change (if hx : z.val.2∈A n then _ else _) = _
      rw [dif_neg (show z.val.2∉A n from e)]
  refine ⟨⟨⟨K,fun x => (calc_end 0 x (Or.inl rfl)).trans (H.apply_zero x),
    fun x => (calc_end 1 x (Or.inr rfl)).trans (H.apply_one x)⟩,?_⟩⟩
  intro t x hx
  let z : PrismBoundary n := ⟨(t,x),Or.inr hx⟩
  change H' (1,z.val)=f x
  rw [E.extendHomotopy_side]
  change data (1,z)=f x
  change (if e : z.val.2∈A n then _ else _) = _
  rw [dif_pos (show z.val.2∈A n from hx)]
  let y : A n := ⟨x,hx⟩
  change orig (contract L facets (1,(t,y)))=f y.val
  rw [contract_finish L facets,←H.apply_zero y.val,along 0 y]
  exact congrArg orig (Subtype.ext (initial y).symm)

end
end FacetLoopStrictification
end SSet
