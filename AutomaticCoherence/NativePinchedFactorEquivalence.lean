module

public import Mathlib
public import AutomaticCoherence.NativePinchedEndpointFixed
public import AutomaticCoherence.OrdinaryMappingProjectionsBoundary

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory SSet.OrdinaryKanMappingPath
namespace NativeSimplicialMap
variable {S T M : SimplicialSet}

/-- A genuine endpoint comparison assembled from two maps with native
boundary lifting. No Kan hypothesis on the pinched target is needed: the
inverse laws are individual ordinary homotopies, not a zigzag. -/
theorem pinched_homotopy_equivalence_of_factor (f : NativeSimplicialMap S T)
    (i : NativeSimplicialMap S M) (q₀' : NativeSimplicialMap M S) (q₁' : NativeSimplicialMap M T)
    (q₀i : q₀'.comp i=id S) (q₁i : q₁'.comp i=f)
    (L₀ : NativeBoundary.Lifts q₀') (L₁ : NativeBoundary.Lifts q₁')
    (a b : S.Obj) : ordinaryHomotopyEquivalence (f.pinched a b).ordinary := by
  let c := i.simplex 0 a
  let d := i.simplex 0 b
  let e := f.simplex 0 a
  let g := f.simplex 0 b
  have eq₀ (v) : q₀'.simplex 0 (i.simplex 0 v)=v :=
    congrArg (fun p : NativeSimplicialMap S S => p.simplex 0 v) q₀i
  have eq₁ (v) : q₁'.simplex 0 (i.simplex 0 v)=f.simplex 0 v :=
    congrArg (fun p : NativeSimplicialMap S T => p.simplex 0 v) q₁i
  let s := i.pinched a b
  let p₀ := q₀'.pinchedFixed c d a b (eq₀ a) (eq₀ b)
  let p₁ := q₁'.pinchedFixed c d e g (eq₁ a) (eq₁ b)
  have native₀ : p₀.comp s=id _ := by
    apply extDegree
    intro n t
    apply Subtype.ext
    change (p₀.simplex n (s.simplex n t)).val=t.val
    rw [show (p₀.simplex n (s.simplex n t)).val=q₀'.simplex (n+1) (s.simplex n t).val from
      q₀'.pinchedFixed_val c d a b (eq₀ a) (eq₀ b) n (s.simplex n t)]
    exact congrArg (fun p : NativeSimplicialMap S S => p.simplex (n+1) t.val) q₀i
  have native₁ : p₁.comp s=f.pinched a b := by
    apply extDegree
    intro n t
    apply Subtype.ext
    change (p₁.simplex n (s.simplex n t)).val=(f.pinched a b |>.simplex n t).val
    rw [show (p₁.simplex n (s.simplex n t)).val=q₁'.simplex (n+1) (s.simplex n t).val from
      q₁'.pinchedFixed_val c d e g (eq₁ a) (eq₁ b) n (s.simplex n t)]
    exact congrArg (fun p : NativeSimplicialMap S T => p.simplex (n+1) t.val) q₁i
  have s₀ : s.ordinary≫p₀.ordinary=𝟙 _ := by
    rw [←ordinary_comp, native₀,ordinary_id]
  have s₁ : s.ordinary≫p₁.ordinary=(f.pinched a b).ordinary := by
    rw [←ordinary_comp,native₁]
  have B₀ := p₀.ordinary_rlp_of_boundaryLifts (q₀'.pinchedFixed_lifts L₀ c d a b (eq₀ a) (eq₀ b))
  have B₁ := p₁.ordinary_rlp_of_boundaryLifts (q₁'.pinchedFixed_lifts L₁ c d e g (eq₁ a) (eq₁ b))
  obtain ⟨r,hr⟩ := section_of_boundary_rlp p₁.ordinary B₁
  have H₀ := section_homotopy_of_boundary_rlp p₀.ordinary B₀ s.ordinary s₀
  have H₁ := section_homotopy_of_boundary_rlp p₁.ordinary B₁ r hr
  refine ⟨r≫p₀.ordinary,?_,?_⟩
  · have h := (H₁.pre s.ordinary).post p₀.ordinary
    rw [Category.comp_id,s₀] at h
    rw [←s₁]
    simpa only [Category.assoc] using h
  · have h := (H₀.pre r).post p₁.ordinary
    rw [Category.comp_id,hr] at h
    rw [←s₁]
    simpa only [Category.assoc] using h

end NativeSimplicialMap
end HigherLambdaModel.Lambda.ExtensionalKan
