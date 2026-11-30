module

public import AutomaticCoherence.NativeFundamentalRealizationFunctor
public import AutomaticCoherence.NativeSingularIntervalClassFullness
public import AutomaticCoherence.NativeSingularTriangleClassFullness
public import Mathlib

@[expose] public section

open CategoryTheory

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Actual geometric 1-cell, chosen inverse and both invertibility
tracks, without substituting quotient equalities for the tracks. -/
structure RealizedVertexEquivalence (K : KanComplex) (z : K.toSimplicialSet.realization) where
  originalVertex : K.Obj
  fromOriginal : Path (K.toSimplicialSet.realizedVertex originalVertex) z
  toOriginal : Path z (K.toSimplicialSet.realizedVertex originalVertex)
  originalCancellation : Path.Homotopy (fromOriginal.trans toOriginal)
    (Path.refl (K.toSimplicialSet.realizedVertex originalVertex))
  pointCancellation : Path.Homotopy (toOriginal.trans fromOriginal) (Path.refl z)

/-- Essential object coverage of the geometric path comparison by
actual continuous paths (and fixed-endpoint inverse tracks). -/
theorem KanComplex.exists_realizedVertexEquivalence (K : KanComplex)
    (z : K.toSimplicialSet.realization) : Nonempty (RealizedVertexEquivalence K z) := by
  obtain ⟨a,⟨p⟩⟩ := K.exists_realizedVertex_path z
  exact ⟨⟨a,p,p.symm,(Path.Homotopy.reflTransSymm p).symm,(Path.Homotopy.reflSymmTrans p).symm⟩⟩

/-- The original actual realization functor on pi₁ is fully faithful.
Surjectivity uses interval-class fullness, and injectivity uses exact
original triangle fullness for the two given realized native edges. -/
noncomputable def KanComplex.fundamentalRealizationFullyFaithful (K : KanComplex) :
    K.fundamentalRealizationFunctor.FullyFaithful := by
  let F := K.fundamentalRealizationFunctor
  have surj {a b : NativeFundamentalGroupoid K} :
      Function.Surjective (fun p : a ⟶ b => F.map p) := by
    intro h
    refine Quotient.inductionOn h ?_
    intro P
    obtain ⟨p,⟨H⟩⟩ := K.realizedEdge_class_full P
    refine ⟨NativePathClasses.ofPath K p,?_⟩
    exact Quotient.sound ⟨H.symm⟩
  have inj {a b : NativeFundamentalGroupoid K} :
      Function.Injective (fun p : a ⟶ b => F.map p) := by
    intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro u v h
    have eq : Path.Homotopic (K.realizedEdge u) (K.realizedEdge v) := Quotient.exact h
    obtain ⟨H⟩ := eq
    obtain ⟨η,_⟩ := K.realizedPath2_class_full H
    exact Quotient.sound ⟨η⟩
  refine ⟨fun h => (surj h).choose,fun h => (surj h).choose_spec,?_⟩
  intro a b g
  exact inj ((surj (F.map g)).choose_spec)

/-- Actual equivalence of native and topological ordinary fundamental
groupoids. This is an ordinary categorical equivalence, not by itself
a geometric bicategorical comparison. -/
noncomputable def KanComplex.fundamentalRealizationEquivalence (K : KanComplex) :
    NativeFundamentalGroupoid K ≌ FundamentalGroupoid K.toSimplicialSet.realization := by
  let F := K.fundamentalRealizationFunctor
  letI : F.IsEquivalence := ⟨(K.fundamentalRealizationFullyFaithful).faithful,
    (K.fundamentalRealizationFullyFaithful).full,K.fundamentalRealizationFunctor_essSurj⟩
  exact F.asEquivalence

@[simp] theorem KanComplex.fundamentalRealizationEquivalence_functor (K : KanComplex) :
    K.fundamentalRealizationEquivalence.functor = K.fundamentalRealizationFunctor := rfl

end HigherLambdaModel.Lambda.ExtensionalKan
