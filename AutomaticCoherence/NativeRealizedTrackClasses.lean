module

public import Mathlib
public import AutomaticCoherence.NativeRealizedPath3
public import AutomaticCoherence.HigherLambdaModel.Lambda.VerticalClasses

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
namespace GeometricTrackClasses

variable {X : Type*} [TopologicalSpace X] {a b : X}

def relation {p q : Path a b} (η θ : Path.Homotopy p q) : Prop :=
  Nonempty (η.toContinuousMap.HomotopyRel θ.toContinuousMap trackBoundary)

def setoid (p q : Path a b) : Setoid (Path.Homotopy p q) where
  r := relation
  iseqv := {
    refl := fun h => ⟨ContinuousMap.HomotopyRel.refl h.toContinuousMap trackBoundary⟩
    symm := fun ⟨h⟩ => ⟨h.symm⟩
    trans := fun ⟨h⟩ ⟨j⟩ => ⟨h.trans j⟩
  }

def Track (p q : Path a b) := Quotient (setoid p q)

def ofSquare {p q : Path a b} (η : Path.Homotopy p q) : Track p q := Quotient.mk _ η

theorem equal_iff_relative {p q : Path a b} (η θ : Path.Homotopy p q) :
    ofSquare η = ofSquare θ ↔ relation η θ :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (setoid p q) η θ h⟩

end GeometricTrackClasses

/-- The actual geometric realization map is well-defined on original
native Path2 classes modulo one exact Path3. No injectivity, fullness or
naturality of this map on arbitrary two-dimensional composition is assumed. -/
noncomputable def KanComplex.realizedTrackClass (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (h : VerticalClasses.Hom K p q) :
    GeometricTrackClasses.Track (K.realizedEdge p) (K.realizedEdge q) :=
  Quotient.liftOn h (fun η => GeometricTrackClasses.ofSquare (K.realizedPath2 η))
    (fun _ _ ⟨ξ⟩ => (GeometricTrackClasses.equal_iff_relative _ _).mpr ⟨K.realizedPath3 ξ⟩)

@[simp] theorem KanComplex.realizedTrackClass_representative (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (η : K.Path2 p q) :
    K.realizedTrackClass (VerticalClasses.ofPath2 K η) =
      GeometricTrackClasses.ofSquare (K.realizedPath2 η) :=
  rfl

end HigherLambdaModel.Lambda.ExtensionalKan
