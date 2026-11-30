module

public import Mathlib
public import AutomaticCoherence.TopologicalStrictSideSquare

@[expose] public section

open scoped unitInterval
namespace SSet.BoundaryNDR
open unitInterval
universe v w
variable {T : Type v} {Y : Type w} [TopologicalSpace T] [TopologicalSpace Y] {A : Set T}

/-- Given literal relative approximation on the disk after a backwards
side lift, perform approximation while preserving the entire prescribed
nonconstant side and the original ending cap. -/
theorem strict_side_of_relative_approximation
    (E : SSet.BoundaryNDR T A) (target : C(T,Y)) (H : C(I×A,Y))
    (end_agrees : ∀ x : A, H (1,x)=target x.val)
    (P : C(T,Y) → Prop)
    (approx : ∀ S : C(T,Y), (∀ x : A, S x.val=H (0,x)) →
      ∃ N : C(T,Y), P N ∧ Nonempty (S.HomotopyRel N A)) :
    ∃ N : C(T,Y), P N ∧ ∃ V : C(I×T,Y),
      (∀ x, V (0,x)=N x) ∧ (∀ x, V (1,x)=target x) ∧
      (∀ (s : I) (x : A), V (s,x.val)=H (s,x)) := by
  let flip (U : Type v) [TopologicalSpace U] : C(I×U,I×U) :=
    ⟨fun p => (symm p.1,p.2),(continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  let K := H.comp (flip ↥A)
  have start (x : A) : K (0,x)=target x.val := by
    change H (symm 0,x)=target x.val
    rw [symm_zero]
    exact end_agrees x
  let B := E.extendHomotopy target K start
  let W := B.comp (flip T)
  let S : C(T,Y) := W.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  have side (s : I) (x : A) : W (s,x.val)=H (s,x) := by
    change B (symm s,x.val)=H (s,x)
    rw [E.extendHomotopy_side target K start]
    change H (symm (symm s),x)=_
    rw [symm_symm]
  obtain ⟨N,hN,⟨R⟩⟩ := approx S (side 0)
  obtain ⟨V,e₀,e₁,eA⟩ := correct_start_preserving_side E W R.toHomotopy.toContinuousMap
    R.apply_zero (fun r x hx => R.prop' r x hx)
  refine ⟨N,hN,V,fun x => (e₀ x).trans (R.apply_one x),?_,fun s x =>
    (eA s x.val x.property).trans (side s x)⟩
  intro x
  rw [e₁]
  change B (symm 1,x)=target x
  rw [symm_one]
  exact E.extendHomotopy_bottom target K start x

end SSet.BoundaryNDR
