module

public import Mathlib
public import AutomaticCoherence.NativeGeometricVerticalTransport
public import AutomaticCoherence.NativeSingularTriangleClassFullness
public import AutomaticCoherence.NativeBigroupoid

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open unitInterval

namespace GeometricTrackClasses
variable {X : Type*} [TopologicalSpace X] {a b : X} {p q r : Path a b}

abbrev PObj (p : Path a b) : FundamentalGroupoid (Path a b) := ⟨p⟩

noncomputable def classOf (H : p.Homotopy q) : PObj p ⟶ PObj q :=
  @Quotient.mk (Path p q) (Path.Homotopic.setoid p q) (asPath H)

theorem classOf_eq_iff (H J : p.Homotopy q) : classOf H=classOf J ↔ relation H J :=
  ⟨fun h => (relative_iff_path_homotopic H J).mpr
      (@Quotient.exact _ (Path.Homotopic.setoid p q) _ _ h),
   fun h => @Quotient.sound _ (Path.Homotopic.setoid p q) _ _
      ((relative_iff_path_homotopic H J).mp h)⟩

@[simp] theorem classOf_refl (p : Path a b) : classOf (Path.Homotopy.refl p)=𝟙 (PObj p) := by
  unfold classOf
  rw [asPath_refl]
  rfl

@[simp] theorem classOf_trans (H : p.Homotopy q) (J : q.Homotopy r) :
    classOf (H.trans J)=classOf H ≫ classOf J := by
  unfold classOf
  rw [asPath_trans]
  rfl

@[simp] theorem classOf_symm (H : p.Homotopy q) :
    classOf H.symm=Groupoid.inv (classOf H) := by
  unfold classOf
  rw [asPath_symm]
  rfl

end GeometricTrackClasses

variable (K : KanComplex)
open GeometricTrackClasses

noncomputable def KanComplex.geometricLocalImage {a b : K.Obj} {p q : K.PathSpace a b}
    (x : VerticalClasses.Hom K p q) :
    PObj (K.realizedEdge p) ⟶ PObj (K.realizedEdge q) :=
  fundamentalHomEquiv (K.realizedTrackClass x)

@[simp] theorem KanComplex.geometricLocalImage_repr {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) :
    K.geometricLocalImage (VerticalClasses.ofPath2 K η)=classOf (K.realizedPath2 η) := rfl

@[simp] theorem KanComplex.geometricLocalImage_identity {a b : K.Obj} (p : K.PathSpace a b) :
    K.geometricLocalImage (VerticalClasses.identity K p)=𝟙 (PObj (K.realizedEdge p)) := by
  rw [VerticalClasses.identity,K.geometricLocalImage_repr,K.realized_identity_transport,classOf_refl]

@[simp] theorem KanComplex.geometricLocalImage_comp {a b : K.Obj} {p q r : K.PathSpace a b}
    (η : VerticalClasses.Hom K p q) (θ : VerticalClasses.Hom K q r) :
    K.geometricLocalImage (VerticalClasses.compose K η θ)=
      K.geometricLocalImage η ≫ K.geometricLocalImage θ := by
  refine Quotient.inductionOn₂ η θ ?_
  intro α β
  change K.geometricLocalImage (VerticalClasses.compose K (VerticalClasses.ofPath2 K α) (VerticalClasses.ofPath2 K β)) =
    K.geometricLocalImage (VerticalClasses.ofPath2 K α) ≫ K.geometricLocalImage (VerticalClasses.ofPath2 K β)
  rw [VerticalClasses.compose_representatives,K.geometricLocalImage_repr,
    K.geometricLocalImage_repr,K.geometricLocalImage_repr,←classOf_trans]
  exact (classOf_eq_iff _ _).mpr (by
    obtain ⟨H⟩ := K.realized_vertical_transport α β
    exact ⟨H.symm⟩)

/-- Inverse transport follows by actual groupoid cancellation of
the proved selected vertical and identity formulas. -/
theorem KanComplex.geometricLocalImage_inverse {a b : K.Obj} {p q : K.PathSpace a b}
    (η : VerticalClasses.Hom K p q) :
    K.geometricLocalImage (VerticalClasses.inverse K η)=Groupoid.inv (K.geometricLocalImage η) := by
  apply (cancel_epi (K.geometricLocalImage η)).mp
  rw [Groupoid.comp_inv,←K.geometricLocalImage_comp,VerticalClasses.comp_inverse,
    K.geometricLocalImage_identity]

/-- The actual geometric comparison on one fixed local groupoid. -/
noncomputable def KanComplex.geometricLocalFunctor (a b : K.Obj) :
    @CategoryTheory.Functor (K.PathSpace a b) (localGroupoid K a b).toCategory
      (FundamentalGroupoid (Path (K.toSimplicialSet.realizedVertex a) (K.toSimplicialSet.realizedVertex b))) _ := by
  letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
  exact {
    obj := fun p => PObj (K.realizedEdge p)
    map := K.geometricLocalImage
    map_id := K.geometricLocalImage_identity
    map_comp := fun _ _ => K.geometricLocalImage_comp _ _
  }

/-- Fullness and faithfulness here are on the literal original local
edges. Essential surjectivity on arbitrary topological path objects
requires an additional edge comparison. -/
noncomputable def KanComplex.geometricLocalFunctor_fullyFaithful (a b : K.Obj) :
    @CategoryTheory.Functor.FullyFaithful _
      (localGroupoid K a b).toCategory _ inferInstance (K.geometricLocalFunctor a b) := by
  letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
  refine ⟨fun f => K.realizedTrackClassEquiv.symm (fundamentalHomEquiv.symm f),?_,?_⟩
  · intro p q x
    change fundamentalHomEquiv (K.realizedTrackClass
      (K.realizedTrackClassEquiv.symm (fundamentalHomEquiv.symm x)))=x
    change fundamentalHomEquiv (K.realizedTrackClassEquiv
      (K.realizedTrackClassEquiv.symm (fundamentalHomEquiv.symm x)))=x
    erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · intro p q x
    change K.realizedTrackClassEquiv.symm (fundamentalHomEquiv.symm (fundamentalHomEquiv
      (K.realizedTrackClassEquiv x)))=x
    erw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end HigherLambdaModel.Lambda.ExtensionalKan
