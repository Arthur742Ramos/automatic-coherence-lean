module

public import Mathlib
public import AutomaticCoherence.NativeGeometricPseudofunctor
public import AutomaticCoherence.NativeGeometricObjectComparison
public import AutomaticCoherence.NativeGeometricLocalEquivalence

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrackClasses

noncomputable section
local instance instNativeGeometricBiequivalenceLocalB1 (K : KanComplex) : Bicategory (NativeBigroupoidObj K) := K.nativeBicategory
local instance instNativeGeometricBiequivalenceLocalC1 {X : Type*} [TopologicalSpace X] : Bicategory (GeometricPathVertex X) := pathBicategory X

/-- Every geometric 1-cell in the independent ambient path
bicategory is an adjoint equivalence, via its actual reverse path. -/
def GeometricTrackClasses.pathAdjointEquivalence {X : Type*} [TopologicalSpace X]
    {a b : GeometricPathVertex X} (p : a ⟶ b) :
    Bicategory.Equivalence a b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (geomIso (classOf (Path.Homotopy.reflTransSymm p.as)))
    (geomIso (classOf (Path.Homotopy.reflSymmTrans p.as).symm))

@[simp] theorem GeometricTrackClasses.pathAdjointEquivalence_hom {X : Type*} [TopologicalSpace X]
    {a b : GeometricPathVertex X} (p : a ⟶ b) :
    (pathAdjointEquivalence p).hom = p := rfl

variable (K : KanComplex)

/-- The geometric pseudofunctor's actual hom functor agrees
definitionally with the previously checked class comparison. -/
theorem KanComplex.geometricPseudofunctor_mapFunctor (a b : NativeBigroupoidObj K) :
    (K.geometricPseudofunctor.toPrelaxFunctor.mapFunctor a b) =
      K.geometricLocalFunctor a.vertex b.vertex := rfl

/-- Essential surjectivity on genuine point objects by a bundled
Mathlib adjoint equivalence in the actual target bicategory. -/
theorem KanComplex.geometricPseudofunctor_essential_objects (z : GeometricPathVertex K.realization) :
    ∃ a : NativeBigroupoidObj K, Nonempty (Bicategory.Equivalence (K.geometricPseudofunctor.obj a) z) := by
  obtain ⟨data⟩ := K.exists_realizedVertexEquivalence z.point
  refine ⟨⟨data.originalVertex⟩,⟨?_⟩⟩
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (f := PObj data.fromOriginal) (g := PObj data.toOriginal)
    (geomIso (classOf data.originalCancellation.symm)) (geomIso (classOf data.pointCancellation))

/-- Biequivalence criterion used in the paper: an actual Mathlib
pseudofunctor inducing equivalences on every hom category and
essentially surjective on objects up to actual adjoint equivalence. -/
structure GeometricBiequivalence where
  comparison : Pseudofunctor (NativeBigroupoidObj K) (GeometricPathVertex K.realization)
  localEquivalence : ∀ a b,
    (a ⟶ b) ≌ (comparison.obj a ⟶ comparison.obj b)
  local_agrees : ∀ a b,
    (localEquivalence a b).functor = comparison.toPrelaxFunctor.mapFunctor a b
  essential_objects : ∀ z, ∃ a, Nonempty (Bicategory.Equivalence (comparison.obj a) z)

/-- Actual native fixed-filler fundamental bigroupoid versus the
independent geometric fundamental path bigroupoid on the realization. -/
def KanComplex.geometricBiequivalence : GeometricBiequivalence K where
  comparison := K.geometricPseudofunctor
  localEquivalence a b := K.geometricLocalEquivalence a.vertex b.vertex
  local_agrees a b := by
    rw [K.geometricPseudofunctor_mapFunctor,K.geometricLocalEquivalence_functor]
  essential_objects := K.geometricPseudofunctor_essential_objects

end
end HigherLambdaModel.Lambda.ExtensionalKan
