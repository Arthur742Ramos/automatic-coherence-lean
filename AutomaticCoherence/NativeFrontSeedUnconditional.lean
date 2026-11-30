module

public import Mathlib
public import AutomaticCoherence.NativePentagonShells
public import AutomaticCoherence.NativeMixedShells

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Both exact source constructor-boundary obligations of Proposition
10.1 follow from the chosen horn fillers of the bare input. -/
theorem KanComplex.fixedRecipe_nativeWitnesses (K : KanComplex) :
    FixedRecipe.ReflectsFrontSeedRoutes K where
  mixed := fun {_ _ _ _} p {_ _} η r => ⟨K.mixedWitness_native p η r⟩
  pentagon p q r s := ⟨K.pentagonWitness_native p q r s⟩

/-- The genuine, assumption-free front-seed adapter on the original
native model, preserving all underlying simplicial and lambda data. -/
noncomputable def ExtensionalKanComplex.toFrontSeedCoherentNative (M : ExtensionalKanComplex) :
    FrontSeedCoherentExtensionalKanComplex :=
  FixedRecipe.lift M M.toReflexiveKanComplex.toKanComplex.fixedRecipe_nativeWitnesses

@[simp] theorem ExtensionalKanComplex.toFrontSeedCoherentNative_forget (M : ExtensionalKanComplex) :
    M.toFrontSeedCoherentNative.toExtensionalKanComplex = M := rfl

/-- Likewise the original full coherent model interface now gets its
selected witnesses from bare Kan data, without assuming strict fillers
or a preexisting coherent model. -/
noncomputable def ExtensionalKanComplex.toCoherentNative (M : ExtensionalKanComplex) :
    CoherentExtensionalKanComplex where
  toExtensionalKanComplex := M
  pentagonPath3 p q r s := M.toReflexiveKanComplex.toKanComplex.pentagonWitness_native p q r s
  wlwrPath3 := fun {_ _ _ _} p {_ _} η r =>
    M.toReflexiveKanComplex.toKanComplex.mixedWitness_native p η r

@[simp] theorem ExtensionalKanComplex.toCoherentNative_forget (M : ExtensionalKanComplex) :
    M.toCoherentNative.toExtensionalKanComplex = M := rfl

end HigherLambdaModel.Lambda.ExtensionalKan
