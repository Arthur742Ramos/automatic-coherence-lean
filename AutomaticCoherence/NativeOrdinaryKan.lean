module

public import AutomaticCoherence.OrdinarySimplicialAction
public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial
namespace HigherLambdaModel.Lambda.ExtensionalKan

private theorem hornFaceCompatibility {n : Nat} (k : Fin (n+3))
    (i j : Fin (n+2)) (h : i≤j) (hi : i.castSucc≠k) (hj : j.succ≠k) :
    let H : SSet := (SSet.horn (n+2) k : SSet)
    H.map (SimplexCategory.δ i).op (SSet.horn.face k j.succ hj) =
      H.map (SimplexCategory.δ j).op (SSet.horn.face k i.castSucc hi) := by
  dsimp only
  apply Subtype.ext
  change ULift.up (SimplexCategory.δ i ≫ SimplexCategory.δ j.succ) =
    ULift.up (SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc)
  exact congrArg ULift.up (SimplexCategory.δ_comp_δ h)

/-- Read every in-range nonmissing facet of an ordinary horn map as a
native simplex. Arbitrary extra values in the native total facet field
are filled with one present facet and never used in the equations. -/
private noncomputable def readFacet (S : SimplicialSet) {n : Nat} (k : Fin (n+2))
    (φ : (SSet.horn (n+1) k : SSet) ⟶ S.ordinary) (i : Nat) (hi : i≠k.val) : S.Simplex n :=
  if h : i≤n+1 then
    S.ordinaryDegree n (φ.app _ (SSet.horn.face k ⟨i,by omega⟩ (by intro eq; exact hi (congrArg Fin.val eq))))
  else
    S.ordinaryDegree n (φ.app _ (SSet.horn.face k (k.succAbove 0) (Fin.succAbove_ne _ _)))

private theorem readFacet_present (S : SimplicialSet) {n : Nat} (k i : Fin (n+2))
    (φ : (SSet.horn (n+1) k : SSet) ⟶ S.ordinary) (hi : i≠k) :
    readFacet S k φ i.val (fun h => hi (Fin.ext h)) =
      S.ordinaryDegree n (φ.app _ (SSet.horn.face k i hi)) := by
  unfold readFacet
  rw [dif_pos (by have := i.isLt; omega)]

private noncomputable def readHorn (S : SimplicialSet) {n : Nat} (k : Fin (n+2))
    (φ : (SSet.horn (n+1) k : SSet) ⟶ S.ordinary) : Horn S n k.val where
  missing_le := by have := k.isLt; omega
  facet := readFacet S k φ
  compatibility := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j hi hj nik njk hij
      let u : Fin (n+2) := ⟨i,by omega⟩
      let v : Fin (n+2) := ⟨j-1,by omega⟩
      have hu : i=u.castSucc.val := rfl
      have hv : j=v.succ.val := by dsimp [v]; omega
      have hu' : u.castSucc≠k := by intro e; exact nik (hu.trans (congrArg Fin.val e))
      have hv' : v.succ≠k := by intro e; exact njk (hv.trans (congrArg Fin.val e))
      have hL : readFacet S k φ j njk =
          S.ordinaryDegree (n+1) (φ.app _ (SSet.horn.face k v.succ hv')) := by
        convert readFacet_present S k v.succ φ hv' using 1
        congr 1
      have hR : readFacet S k φ i nik =
          S.ordinaryDegree (n+1) (φ.app _ (SSet.horn.face k u.castSucc hu')) := by
        convert readFacet_present S k u.castSucc φ hu' using 1
        rfl
      change S.face n u.val (readFacet S k φ j njk) =
        S.face n v.val (readFacet S k φ i nik)
      rw [hL, hR, ←S.ordinary_face, ←S.ordinary_face]
      apply congrArg (S.ordinaryDegree n)
      rw [←FunctorToTypes.naturality _ _ φ, ←FunctorToTypes.naturality _ _ φ]
      apply congrArg (φ.app _)
      exact hornFaceCompatibility k u v (by change i ≤ j-1; omega) hu' hv'

/-- An ordinary Mathlib horn map fills using the original native chosen
filler of the face data read from that map. -/
theorem KanComplex.ordinary_hornFilling (K : KanComplex) {n : Nat} (k : Fin (n+2))
    (φ : (SSet.horn (n+1) k : SSet) ⟶ K.toSimplicialSet.ordinary) :
    ∃ ψ : Δ[n+1] ⟶ K.toSimplicialSet.ordinary, φ = (SSet.horn (n+1) k).ι ≫ ψ := by
  let S := K.toSimplicialSet
  let Λ := readHorn S k φ
  let x := (S.ordinaryDegree (n+1)).symm (K.fill Λ)
  refine ⟨SSet.yonedaEquiv.symm x, ?_⟩
  apply SSet.horn.hom_ext
  intro j hj
  have hfill : K.face n j.val (K.fill Λ) =
      S.ordinaryDegree n (φ.app _ (SSet.horn.face k j hj)) := by
    calc
      _ = Λ.facet j.val (fun e => hj (Fin.ext e)) := K.fill_spec Λ (by have := j.isLt; omega) _
      _ = _ := readFacet_present S k j φ hj
  have hmap : S.ordinary.map (SimplexCategory.δ j).op x =
      φ.app _ (SSet.horn.face k j hj) := by
    apply (S.ordinaryDegree n).injective
    rw [S.ordinary_face]
    change S.face n j.val ((S.ordinaryDegree (n+1)) ((S.ordinaryDegree (n+1)).symm (K.fill Λ))) = _
    rw [Equiv.apply_symm_apply]
    exact hfill
  rw [←hmap, NatTrans.comp_app]
  rfl

open SSet.modelCategoryQuillen in
/-- The exact ordinary simplicial set of any native chosen Kan complex
is fibrant for the pinned Mathlib's horn lifting property. -/
theorem KanComplex.ordinary_kan (K : KanComplex) : SSet.KanComplex K.toSimplicialSet.ordinary := by
  change HomotopicalAlgebra.Fibration (Limits.terminal.from K.toSimplicialSet.ordinary)
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B h hh
  unfold SSet.modelCategoryQuillen.J at hh
  simp only [MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨k⟩⟩ := hh
  constructor
  intro f g sq
  obtain ⟨ψ,hψ⟩ := K.ordinary_hornFilling k f
  exact ⟨⟨ψ,hψ.symm,Limits.terminal.hom_ext _ _⟩⟩

end HigherLambdaModel.Lambda.ExtensionalKan
