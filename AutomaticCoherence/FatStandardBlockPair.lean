module

public import AutomaticCoherence.FatVariableBlockHomotopy
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
universe u
open SimplexCategory

abbrev StdBlockSimplex (m : Nat) := SSet.stdSimplex.{u}.obj (mk m)

def stdBlockLabel {n m : Nat} (f : mk n ⟶ mk m) :
    (StdBlockSimplex.{u} m).obj (op (mk n)) := stdSimplex.objEquiv.symm f

private theorem stdBlockLabel_comp {k n m : Nat} (g : mk k ⟶ mk n) (f : mk n ⟶ mk m) :
    (StdBlockSimplex.{u} m).map g.op (stdBlockLabel.{u} f) = stdBlockLabel.{u} (g≫f) := rfl

/-- Over a standard coarse simplex, send every actual fine block tile
to its pushforward point, preserving exact points under face gluing. -/
noncomputable def standardFatProjection (m : Nat) :
    C((StdBlockSimplex.{u} m).fatRealization,(mk m).toTopObj) := by
  let X := StdBlockSimplex.{u} m
  let f : FatPrepoint X → (mk m).toTopObj :=
    fun z => toTopMap (stdSimplex.objEquiv z.1.2) z.2
  have rel (a b : FatPrepoint X) (h : FatRel X a b) : f a=f b := by
    cases h with
    | @glue k n g hm x q =>
      exact toTopMap_comp_point g (stdSimplex.objEquiv x) q
  have cont : Continuous f := by
    apply continuous_sigma
    rintro ⟨n,x⟩
    exact continuous_toTopMap (stdSimplex.objEquiv x)
  exact ⟨Quot.lift f rel,continuous_quot_lift rel cont⟩

noncomputable def standardFatSection (m : Nat) :
    C((mk m).toTopObj,(StdBlockSimplex.{u} m).fatRealization) :=
  (StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel (𝟙 (mk m)))

theorem standardFatProjection_chart {n m : Nat} (f : mk n ⟶ mk m) (p : (mk n).toTopObj) :
    standardFatProjection.{u} m ((StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p) =
      toTopMap f p := rfl

theorem standardFatProjection_section (m : Nat) (p : (mk m).toTopObj) :
    standardFatProjection.{u} m (standardFatSection.{u} m p) = p :=
  toTopMap_id_point _ _

private noncomputable def standardBlockTrackPre (m : Nat) :
    FatPrepoint (StdBlockSimplex.{u} m) → C(unitInterval,(StdBlockSimplex.{u} m).fatRealization) :=
  fun z =>
    let T := (StdBlockSimplex.{u} m).fatVariableBlockHomotopy (stdSimplex.objEquiv z.1.2)
      (stdBlockLabel (𝟙 (mk m)))
    ((T.comp ⟨Prod.swap,continuous_swap⟩).curry) z.2

private theorem standardBlockTrackPre_apply {n m : Nat} (f : mk n ⟶ mk m)
    (p : (mk n).toTopObj) (t : unitInterval) :
    standardBlockTrackPre.{u} m ⟨⟨n,stdBlockLabel f⟩,p⟩ t =
      (StdBlockSimplex.{u} m).fatVariableBlockHomotopy f (stdBlockLabel (𝟙 (mk m))) (t,p) := rfl

private theorem standardBlockTrackPre_rel (m : Nat) (a b : FatPrepoint (StdBlockSimplex.{u} m))
    (h : FatRel (StdBlockSimplex.{u} m) a b) :
    standardBlockTrackPre.{u} m a=standardBlockTrackPre.{u} m b := by
  cases h with
  | @glue k n g hg x p =>
    letI : Mono g := hg
    let f := stdSimplex.objEquiv x
    have xlab : x = stdBlockLabel f := rfl
    rw [xlab,stdBlockLabel_comp]
    ext t
    rw [standardBlockTrackPre_apply,standardBlockTrackPre_apply,
      fatVariableBlockHomotopy_naturality_fine]

private theorem standardBlockTrackPre_continuous (m : Nat) :
    Continuous (standardBlockTrackPre.{u} m) := by
  apply continuous_sigma
  rintro ⟨n,x⟩
  let T := (StdBlockSimplex.{u} m).fatVariableBlockHomotopy (stdSimplex.objEquiv x)
    (stdBlockLabel (𝟙 (mk m)))
  exact ((T.comp ⟨Prod.swap,continuous_swap⟩).curry).continuous

/-- The entire standard fat simplex, including infinitely many
degenerate original simplices, continuously contracts along its varying
base to the identity-labelled simplex; the projection is unchanged. -/
noncomputable def standardFatBlockTrack (m : Nat) :
    C(unitInterval × (StdBlockSimplex.{u} m).fatRealization,(StdBlockSimplex.{u} m).fatRealization) :=
  let C : C((StdBlockSimplex.{u} m).fatRealization,C(unitInterval,(StdBlockSimplex.{u} m).fatRealization)) :=
    ⟨Quot.lift (standardBlockTrackPre m) (standardBlockTrackPre_rel m),
      continuous_quot_lift (standardBlockTrackPre_rel m) (standardBlockTrackPre_continuous m)⟩
  C.uncurry.comp ⟨Prod.swap,continuous_swap⟩

theorem standardFatBlockTrack_chart {n m : Nat} (f : mk n ⟶ mk m)
    (p : (mk n).toTopObj) (t : unitInterval) :
    standardFatBlockTrack.{u} m (t,(StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p) =
      (StdBlockSimplex.{u} m).fatVariableBlockHomotopy f (stdBlockLabel (𝟙 (mk m))) (t,p) := rfl

theorem standardFatBlockTrack_zero (m : Nat) (q : (StdBlockSimplex.{u} m).fatRealization) :
    standardFatBlockTrack.{u} m (0,q)=q := by
  refine Quot.inductionOn q ?_
  rintro ⟨⟨n,x⟩,p⟩
  let f := stdSimplex.objEquiv x
  change standardFatBlockTrack.{u} m (0,(StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p) =
    (StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p
  rw [standardFatBlockTrack_chart,fatVariableBlockHomotopy_zero,stdBlockLabel_comp,Category.comp_id]

theorem standardFatBlockTrack_one (m : Nat) (q : (StdBlockSimplex.{u} m).fatRealization) :
    standardFatBlockTrack.{u} m (1,q)=standardFatSection.{u} m (standardFatProjection.{u} m q) := by
  refine Quot.inductionOn q ?_
  rintro ⟨⟨n,x⟩,p⟩
  let f := stdSimplex.objEquiv x
  change standardFatBlockTrack.{u} m (1,(StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p) =
    standardFatSection.{u} m (standardFatProjection.{u} m
      ((StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p))
  rw [standardFatBlockTrack_chart,fatVariableBlockHomotopy_one,standardFatProjection_chart]
  rfl

theorem standardFatBlockTrack_stays (m : Nat) (t : unitInterval)
    (q : (StdBlockSimplex.{u} m).fatRealization) :
    standardFatProjection.{u} m (standardFatBlockTrack.{u} m (t,q))=standardFatProjection.{u} m q := by
  refine Quot.inductionOn q ?_
  rintro ⟨⟨n,x⟩,p⟩
  let f := stdSimplex.objEquiv x
  change standardFatProjection.{u} m (standardFatBlockTrack.{u} m
    (t,(StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p)) =
      standardFatProjection.{u} m ((StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel f) p)
  rw [standardFatBlockTrack_chart,standardFatProjection_chart,fatVariableBlockHomotopy_eq]
  change standardFatProjection.{u} m ((StdBlockSimplex.{u} m).fatCharacteristic
    ((StdBlockSimplex.{u} m).map (blockProject f).op (stdBlockLabel (𝟙 (mk m))))
    (mix _ t (toTopMap (blockInsertOld f) p) (toTopMap (blockInsertFresh f) (toTopMap f p)))) = _
  rw [stdBlockLabel_comp,Category.comp_id,standardFatProjection_chart,toTopMap_mix,
    ←toTopMap_comp_point,←toTopMap_comp_point,blockInsertOld_project,blockInsertFresh_project,
    toTopMap_id_point,mix_self]

/-- Since the homotopy stays over the point of the base, it preserves
the inverse image of every subset: in particular the actual boundary. -/
theorem standardFatBlockTrack_preserves_preimage (m : Nat) (A : Set (mk m).toTopObj)
    (t : unitInterval) (q : (StdBlockSimplex.{u} m).fatRealization) :
    standardFatBlockTrack.{u} m (t,q) ∈ (standardFatProjection.{u} m) ⁻¹' A ↔
      q ∈ (standardFatProjection.{u} m) ⁻¹' A := by
  change standardFatProjection.{u} m (standardFatBlockTrack.{u} m (t,q)) ∈ A ↔ _
  rw [standardFatBlockTrack_stays]
  rfl


/-- The exact standard block comparison is a homotopy equivalence on
the inverse image of any specified subset of the coarse simplex.
In particular this applies to its full boundary and every union of
its boundary faces, with one common boundary-preserving homotopy. -/
noncomputable def standardFatBlockRestrictionEquiv (m : Nat) (A : Set (mk m).toTopObj) :
    ContinuousMap.HomotopyEquiv
      ((standardFatProjection.{u} m) ⁻¹' A : Set (StdBlockSimplex.{u} m).fatRealization) A := by
  let P := standardFatProjection.{u} m
  let S := standardFatSection.{u} m
  let F : C((P ⁻¹' A : Set (StdBlockSimplex.{u} m).fatRealization), A) :=
    ⟨fun q => ⟨P q.val,q.property⟩,
      (P.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have gMem (p : A) : S p.val ∈ P ⁻¹' A := by
    change P (S p.val) ∈ A
    rw [standardFatProjection_section]
    exact p.property
  let G : C(A,(P ⁻¹' A : Set (StdBlockSimplex.{u} m).fatRealization)) :=
    ⟨fun p => ⟨S p.val,gMem p⟩,
      (S.continuous.comp continuous_subtype_val).subtype_mk gMem⟩
  refine ⟨F,G,?_,?_⟩
  · let H := standardFatBlockTrack.{u} m
    let K : C(unitInterval × ((P ⁻¹' A : Set (StdBlockSimplex.{u} m).fatRealization)),
         (P ⁻¹' A : Set (StdBlockSimplex.{u} m).fatRealization)) :=
      ⟨fun z => ⟨H (z.1,z.2.val),
        (standardFatBlockTrack_preserves_preimage m A z.1 z.2.val).mpr z.2.property⟩,
        (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    have hs : (ContinuousMap.id _).Homotopy (G.comp F) := by
      refine ⟨K,?_,?_⟩
      · intro q
        exact Subtype.ext (standardFatBlockTrack_zero m q.val)
      · intro q
        exact Subtype.ext (standardFatBlockTrack_one m q.val)
    exact ⟨hs.symm⟩
  · have he : F.comp G=ContinuousMap.id A := by
      apply ContinuousMap.ext
      intro p
      apply Subtype.ext
      exact standardFatProjection_section m p.val
    rw [he]

end SSet
