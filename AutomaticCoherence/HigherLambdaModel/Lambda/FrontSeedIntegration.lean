module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanHigher2

@[expose] public section

/-!
# The source-level integration step

The pentagon-to-front adapter is checked at the bare Kan interface. The model
section below is conditional on exact witnesses for the already-selected
mixed-whiskering and full pentagon boundaries. The geometric construction of
those witnesses is a separate obligation, not a coherence hypothesis hidden
in the adapter's type.
-/

namespace HigherLambdaModel.Lambda.ExtensionalKan.FixedRecipe

/-- The short and long pentagon routes for the existing selected operations. -/
def PentagonWitness (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : Type :=
  K.Path3
    (K.transPath2
      (K.associatorPath2 (K.compPath p q) r s)
      (K.associatorPath2 p q (K.compPath r s)))
    (K.transPath2
      (K.transPath2
        (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
        (K.associatorPath2 p (K.compPath q r) s))
      (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))

/-- The mixed-whiskering comparison with the paper's parenthesization. -/
def MixedWitness (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) {q q' : K.PathSpace b c}
    (η : K.Path2 q q') (r : K.PathSpace c d) : Type :=
  K.Path3
    (K.whiskerRightPath2 (K.whiskerLeftPath2 p η) r)
    (K.transPath2
      (K.associatorPath2 p q r)
      (K.transPath2
        (K.whiskerLeftPath2 p (K.whiskerRightPath2 η r))
        (K.symmPath2 (K.associatorPath2 p q' r))))

/-- FS2 from an exact full pentagon at the bare Kan interface, without FS1,
FS2, extensionality, or a coherent-model class in the signature. -/
noncomputable def frontOfPentagon (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (pentagon : PentagonWitness K p q r s) :
    K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s))) :=
  K.pentagonInnerRightFrontReflPath3OfPentagonPath3 p q r s pentagon

/-- Input obligations for the source integration step. This does not identify
the types with the geometric interpretation; it states the exact witnesses
that a geometric reflection proof must deliver. -/
structure ReflectsFrontSeedRoutes (K : KanComplex) : Prop where
  mixed : ∀ {a b c d : K.Obj} (p : K.PathSpace a b)
    {q q' : K.PathSpace b c} (η : K.Path2 q q') (r : K.PathSpace c d),
    Nonempty (MixedWitness K p η r)
  pentagon : ∀ {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e),
    Nonempty (PentagonWitness K p q r s)

/-- Append the witnessed seeds without replacing any existing model data. -/
noncomputable def lift (K : ExtensionalKanComplex)
    (h : ReflectsFrontSeedRoutes K.toReflexiveKanComplex.toKanComplex) :
    FrontSeedCoherentExtensionalKanComplex where
  toExtensionalKanComplex := K
  pentagonInnerRightFrontReflPath3 := fun p q r s =>
    frontOfPentagon K.toReflexiveKanComplex.toKanComplex p q r s
      (Classical.choice (h.pentagon p q r s))
  wlwrPath3 := fun {_ _ _ _} p {_ _} η r => Classical.choice (h.mixed p η r)

@[simp] theorem lift_forget (K : ExtensionalKanComplex)
    (h : ReflectsFrontSeedRoutes K.toReflexiveKanComplex.toKanComplex) :
    (lift K h).toExtensionalKanComplex = K :=
  rfl

end HigherLambdaModel.Lambda.ExtensionalKan.FixedRecipe
