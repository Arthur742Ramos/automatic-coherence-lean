module

public import NativeMixedShells
public import NativePentagonShells

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Mixed front (FS1): the literal chosen-filler front loop contracts to
the reflexive 2-cell, in every native Kan complex. -/
theorem fixedFillerMixedFront (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    Nonempty (K.Path3 (K.whiskerLeftWhiskerRightMidRightFrontPath2 α η δ)
      (K.reflPath2 (K.reflPath d))) := by
  exact ⟨K.frontSeedFS1_native α η δ⟩

/-- Pentagon front (FS2): the literal chosen-filler front loop contracts
to the reflexive 2-cell on the indicated composite. -/
theorem fixedFillerPentagonFront (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) := by
  exact ⟨K.frontSeedFS2_native p q r s⟩

end HigherLambdaModel.Lambda.ExtensionalKan
