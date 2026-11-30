module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.OrdinaryNativeView
public import AutomaticCoherence.NativeBoundaryRLPReverse

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory

local instance instOrdinaryNativeIsoLocalC1 : SimplexCategoryGenRel.toSimplexCategory.IsEquivalence :=
  SimplexCategoryGenRel.canonical_isEquivalence

theorem nativeDegree_natural (X : SSet.{0}) {c d : SimplexCategory} (f : c⟶d)
    (x : (ordinaryNative X).ordinary.obj (op d)) :
    (ordinaryNative X).ordinaryDegree c.len ((ordinaryNative X).ordinary.map f.op x)=
      X.map f.op ((ordinaryNative X).ordinaryDegree d.len x) := by
  induction c using SimplexCategory.rec
  induction d using SimplexCategory.rec
  let F := SimplexCategoryGenRel.toSimplexCategory
  let v : SimplexCategoryGenRel.mk _ ⟶ SimplexCategoryGenRel.mk _ := F.preimage f
  have eq : F.map v=f := F.map_preimage f
  rw [←eq]
  revert x
  let P : MorphismProperty SimplexCategoryGenRel := fun c d w =>
    ∀ x : (ordinaryNative X).ordinary.obj (op (F.obj d)),
      (ordinaryNative X).ordinaryDegree (F.obj c).len ((ordinaryNative X).ordinary.map (F.map w).op x)=
        X.map (F.map w).op ((ordinaryNative X).ordinaryDegree (F.obj d).len x)
  have idp {k : ℕ} : P (𝟙 (SimplexCategoryGenRel.mk k)) := by
    intro x; simp; rfl
  have mul {c d e : SimplexCategoryGenRel} (r : c⟶d) (s : d⟶e) (hr : P r) (hs : P s) : P (r≫s) := by
    intro x
    simp only [Functor.map_comp,op_comp,FunctorToTypes.map_comp_apply,ConcreteCategory.comp_apply]
    rw [hr,hs]
    rfl
  have facep {k : ℕ} (i : Fin (k+2)) : P (SimplexCategoryGenRel.δ i) := by
    intro x
    exact ((ordinaryNative X).ordinary_face k i x).trans (ordinaryNative_face X k i _)
  have degenp {k : ℕ} (i : Fin (k+1)) : P (SimplexCategoryGenRel.σ i) := by
    intro x
    exact ((ordinaryNative X).ordinary_degen k i x).trans (ordinaryNative_degen X k i _)
  exact SimplexCategoryGenRel.hom_induction P idp
    (fun r i ih => mul r _ ih (facep i)) (fun r i ih => mul r _ ih (degenp i)) v

/-- Actual natural roundtrip of the original simplicial set, not only
a family of degree equivalences. -/
noncomputable def ordinaryNativeIso (X : SSet.{0}) : (ordinaryNative X).ordinary≅X :=
  NatIso.ofComponents (fun a => Equiv.toIso ((ordinaryNative X).ordinaryDegree a.unop.len))
    (fun f => by ext x; exact nativeDegree_natural X f.unop x)

theorem ordinaryNativeIso_map {X Y : SSet.{0}} (f : X⟶Y) :
    (ordinaryNativeMap f).ordinary≫(ordinaryNativeIso Y).hom=(ordinaryNativeIso X).hom≫f := by
  apply NatTrans.ext; funext a; ext x
  exact (ordinaryNativeMap f).ordinary_degree a.unop.len x

/-- Original ordinary RLP supplies the actual fixed native facet
problems on the exact native view, without changing any ordinals. -/
theorem ordinaryNative_boundary_lifts {X Y : SSet.{0}} (p : X⟶Y)
    (h : ∀ n, HasLiftingProperty (SSet.boundary n).ι p) :
    NativeBoundary.Lifts (ordinaryNativeMap p) where
  vertex y := by
    letI := h 0
    exact SSet.vertex_surj_of_boundary_zero p y
  simplex n B y align := by
    let C : SSet.OrdinaryBoundaryData X n :=
      { facet := B.facet
        compatible := by
          cases n with
          | zero => exact True.intro
          | succ m =>
            intro i j ij i' j' h1 h2
            erw [←ordinaryNative_face X m i',←ordinaryNative_face X m j',h1,h2]
            exact B.compatible i j ij }
    letI := h (n+1)
    have align' (i : Fin (n+2)) : p.app _ (C.facet i)=Y.map (δ i).op y := by
      erw [←ordinaryNative_face Y n i]
      exact align i
    obtain ⟨x,hover,faces⟩ := SSet.OrdinaryBoundaryData.face_lift p C y align'
    refine ⟨x,fun i => ?_,hover⟩
    rw [ordinaryNative_face X n i]
    exact faces i

end HigherLambdaModel.Lambda.ExtensionalKan
