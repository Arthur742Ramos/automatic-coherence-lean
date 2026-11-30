module

public import Mathlib
public import AutomaticCoherence.CompactOrdinarySkeletalFactor

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace SSet
universe u
open SimplexCategory

/-- The ordinary standard boundary also has actual NDR data: use the
exact standard section and projection of the verified fat pair. -/
noncomputable def standardThinBoundaryNDR (m : Nat) :
    BoundaryNDR (mk m).toTopObj (simplexCoordinateBoundary m) := by
  let B := standardFatBoundaryNDR.{0} m
  let P := standardFatProjection.{0} m
  let s := standardFatSection.{0} m
  let H : C(unitInterval × (mk m).toTopObj,(mk m).toTopObj) :=
    P.comp (B.move.comp ⟨fun v => (v.1,s v.2),continuous_fst.prodMk (s.continuous.comp continuous_snd)⟩)
  have mem (q : (mk m).toTopObj) : s q ∈ P ⁻¹' simplexCoordinateBoundary m ↔ q ∈ simplexCoordinateBoundary m := by
    change P (s q) ∈ simplexCoordinateBoundary m ↔ _
    rw [standardFatProjection_section]
  refine ⟨B.height.comp s,H,?_,?_,?_,?_⟩
  · intro q
    exact (B.zero_iff (s q)).trans (mem q)
  · intro q
    change P (B.move (0,s q))=q
    rw [B.start,standardFatProjection_section]
  · intro t q h
    change P (B.move (t,s q))=q
    rw [B.fixed _ _ ((mem q).mpr h),standardFatProjection_section]
  · intro q h
    exact B.end_in (s q) h

/-- Compact relative filling through the actual fat realization of an
arbitrary simplicial set. The returned map agrees with the prescribed
fat boundary at every point. The map need not project pointwise to
the original thin filling. -/
theorem compact_relative_fat_filling (X : SSet.{u}) {P : Type*}
    [TopologicalSpace P] [CompactSpace P] {A : Set P} (B : BoundaryNDR P A)
    (f : C(P,SSet.nnToTop.obj X)) (a : C(A,X.fatRealization))
    (agrees : ∀ x : A, X.fatToOrdinary (a x)=f x.val) :
    ∃ g : C(P,X.fatRealization), ∀ x : A, g x.val=a x := by
  obtain ⟨N,Fs,hFs⟩ := X.compact_continuous_factors_nativeSkeleton f
  let S := X.nativeSkeleton N
  let i := fatRealizationMap S.ι
  let j := SSet.nnToTop.map S.ι
  let D := X.fatSkeletalLeft N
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
  let J : C(P,X.FatStage N) := D.retract.comp Fs
  let L : C(unitInterval × A,X.FatStage N) :=
    D.track.comp ⟨fun v => (unitInterval.symm v.1,b v.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk (bc.comp continuous_snd)⟩
  have eq (x : A) : L (0,x)=J x.val := by
    change D.track (unitInterval.symm 0,b x)=D.retract (Fs x.val)
    rw [unitInterval.symm_zero,D.finish,pb]
  let H := B.extendHomotopy J L eq
  let G : C(P,X.FatStage N) := H.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  refine ⟨i.comp G,?_⟩
  intro x
  change i (H (1,x.val))=a x
  rw [B.extendHomotopy_side J L eq 1 x]
  change i (D.track (unitInterval.symm 1,b x))=a x
  rw [unitInterval.symm_one,D.start,hb]

/-- In particular a literal standard tetrahedron (indeed any standard
simplex) admits exact fat filling of a prescribed whole boundary if
the ordinary realization admits that filling. -/
theorem standard_relative_fat_filling (X : SSet.{u}) (m : Nat)
    (f : C((mk m).toTopObj,SSet.nnToTop.obj X)) (a : C(simplexCoordinateBoundary m,X.fatRealization))
    (agrees : ∀ x : simplexCoordinateBoundary m, X.fatToOrdinary (a x)=f x.val) :
    ∃ g : C((mk m).toTopObj,X.fatRealization), ∀ x : simplexCoordinateBoundary m, g x.val=a x := by
  letI := toTopObj_compact (mk m)
  exact X.compact_relative_fat_filling (standardThinBoundaryNDR m) f a agrees

end SSet
