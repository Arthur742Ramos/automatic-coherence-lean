module

public import Mathlib
public import AutomaticCoherence.FatSkeletalProjectedStep

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace SSet
universe u
open SimplexCategory unitInterval

/-- Class-preserving compact relative fat lift. Projecting the returned
fat lift is homotopic to the original ordinary map, with every marked
point fixed at every time, not only with matching endpoints. -/
theorem compact_relative_fat_track_lift (X : SSet.{u}) {P : Type*}
    [TopologicalSpace P] [CompactSpace P] {A : Set P} (B : BoundaryNDR P A)
    (f : C(P,SSet.nnToTop.obj X)) (a : C(A,X.fatRealization))
    (agrees : ∀ x : A, X.fatToOrdinary (a x)=f x.val) :
    ∃ g : C(P,X.fatRealization), (∀ x : A, g x.val=a x) ∧
      Nonempty (f.HomotopyRel (X.fatToOrdinary.comp g) A) := by
  obtain ⟨N,Fs,hFs⟩ := X.compact_continuous_factors_nativeSkeleton f
  let S := X.nativeSkeleton N
  let i := fatRealizationMap S.ι
  let j := SSet.nnToTop.map S.ι
  let D := FatSkeletalProjectionTrack.stages X N
  have ex (x : A) : a x ∈ Set.range i := by
    apply (S.fatRealization_range_iff (a x)).mpr
    exact ⟨Fs x.val,(hFs x.val).trans (agrees x).symm⟩
  let b : A→X.FatStage N := fun x => (ex x).choose
  have hb (x : A) : i (b x)=a x := (ex x).choose_spec
  have bc : Continuous b := by
    apply S.fatRealization_closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr
    have e : i ∘ b = a := funext hb
    rw [e]
    exact a.continuous
  have pb (x : A) : X.stageProjection N (b x)=Fs x.val := by
    apply S.realization_injective
    calc
      j (X.stageProjection N (b x)) = X.fatToOrdinary (i (b x)) := (fatToOrdinary_map S.ι (b x)).symm
      _ = f x.val := (congrArg X.fatToOrdinary (hb x)).trans (agrees x)
      _ = j (Fs x.val) := (hFs x.val).symm
  let startLift : C(P,X.fatRealization) := i.comp (D.left.retract.comp Fs)
  let lastThin : C(I×P,SSet.nnToTop.obj X) := j.hom.comp (D.thin.comp
    ⟨fun v => (v.1,Fs v.2),continuous_fst.prodMk (Fs.continuous.comp continuous_snd)⟩)
  let sideFat : C(I×A,X.fatRealization) :=
    i.comp (D.left.track.comp ⟨fun v => (symm v.1,b v.2),
      (continuous_symm.comp continuous_fst).prodMk (bc.comp continuous_snd)⟩)
  have start (x : P) : lastThin (0,x)=f x := by
    change j (D.thin (0,Fs x))=f x
    rw [D.thin_start]
    exact hFs x
  have finish (x : P) : lastThin (1,x)=X.fatToOrdinary (startLift x) := by
    change j (D.thin (1,Fs x))=X.fatToOrdinary (i (D.left.retract (Fs x)))
    rw [D.thin_finish]
    exact (fatToOrdinary_map S.ι _).symm
  have side0 (x : A) : sideFat (0,x)=startLift x.val := by
    change i (D.left.track (symm 0,b x))=i (D.left.retract (Fs x.val))
    rw [symm_zero,D.left.finish,pb]
  have sideProject (t : I) (x : A) : X.fatToOrdinary (sideFat (t,x))=lastThin (symm t,x.val) := by
    change X.fatToOrdinary (i (D.left.track (symm t,b x)))=j (D.thin (symm t,Fs x.val))
    rw [show i=fatRealizationMap S.ι from rfl,fatToOrdinary_map]
    change j (X.stageProjection N (D.left.track (symm t,b x)))=_
    rw [D.tracks,pb]
  obtain ⟨g,hg,relative⟩ := B.correct_lift_with_projected_rel X.fatToOrdinary f startLift lastThin
    start finish sideFat side0 sideProject
  refine ⟨g,?_,relative⟩
  intro x
  rw [hg]
  change i (D.left.track (symm 1,b x))=a x
  rw [symm_one,D.left.start,hb]

theorem standard_relative_fat_track_lift (X : SSet.{u}) (m : Nat)
    (f : C((mk m).toTopObj,SSet.nnToTop.obj X)) (a : C(simplexCoordinateBoundary m,X.fatRealization))
    (agrees : ∀ x : simplexCoordinateBoundary m, X.fatToOrdinary (a x)=f x.val) :
    ∃ g : C((mk m).toTopObj,X.fatRealization),
      (∀ x : simplexCoordinateBoundary m, g x.val=a x) ∧
      Nonempty (f.HomotopyRel (X.fatToOrdinary.comp g) (simplexCoordinateBoundary m)) := by
  letI := toTopObj_compact (mk m)
  exact X.compact_relative_fat_track_lift (standardThinBoundaryNDR m) f a agrees

end SSet
