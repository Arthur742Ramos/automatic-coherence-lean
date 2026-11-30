module

public import Mathlib
public import AutomaticCoherence.NativeSingularRelativeTracks
public import AutomaticCoherence.NativeBigroupoid

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan
variable {X : Type} [TopologicalSpace X]

/-- The canonical singular representative induces an exact equivalence of
local two-cell sets. The native side is the genuine bicategory's vertical
quotient. This constructs no inverse of the original realization unit. -/
noncomputable def nativeSingularTrackClassEquiv {a b : X} (p q : Path a b) :
    GeometricTrackClasses.Track p q ≃
      VerticalClasses.Hom (nativeSingularKan X) (singularPathOfTop p) (singularPathOfTop q) :=
  Equiv.ofBijective
    (fun H => Quotient.liftOn H
      (fun F => VerticalClasses.ofPath2 (nativeSingularKan X) (singularPath2OfTrack F))
      (fun F G h => (VerticalClasses.equal_iff_path3 _ _ _).mpr
        ((singular_path3_iff_relative F G).mpr h))) (by
    constructor
    · intro F G
      refine Quotient.inductionOn₂ F G ?_
      intro F' G' h
      apply (GeometricTrackClasses.equal_iff_relative F' G').mpr
      exact (singular_path3_iff_relative F' G').mp
        ((VerticalClasses.equal_iff_path3 _ _ _).mp h)
    · intro α
      refine Quotient.inductionOn α ?_
      intro η
      obtain ⟨F,e⟩ := (nativeSingularTrackEquiv p q).surjective η
      exact ⟨GeometricTrackClasses.ofSquare F,
        congrArg (VerticalClasses.ofPath2 (nativeSingularKan X)) e⟩)

@[simp] theorem nativeSingularTrackClassEquiv_representative
    {a b : X} {p q : Path a b} (F : p.Homotopy q) :
    nativeSingularTrackClassEquiv p q (GeometricTrackClasses.ofSquare F) =
      VerticalClasses.ofPath2 (nativeSingularKan X) (singularPath2OfTrack F) := rfl

end HigherLambdaModel.Lambda.ExtensionalKan
