import NaturalCoherence.AppendixATracks

/-!
# Appendix A: left unitor word compatibility, and the ambient pentagon from word transport

`AppendixATracks.lean` proves `JF = id` (`innerRightFront_refl`) through the back-track algebra
`backTracks_agree` in the geometric path bicategory `pathBicategory`, whose `pentagon` field is the
repository's `ambientPentagon_classes`. This file closes the two gaps recorded there.

1. **Left unitor word compatibility** (`reflTrans_eq_transport`). Mathlib's left unitor
   `Path.Homotopy.reflTrans p` (defined through `symm₂` of the right unitor of `p.symm`) is the
   split-duration transport of the word `refl · p` from the warp `reflTransWarp = refl · id` to the
   identity warp. Pointwise, `reflTrans p z = p (reflTrans id z)` (`reflTrans_warp`).
2. **The ambient pentagon from the normalized defect cocycle** (`pentagon_classes_of_wordTransport`).
   Each of the five pentagon faces (the two whiskered associators and the three bare associators)
   is a warp track of the single balanced path `W = (p · q) · (r · s)`: its class is the
   transport of `W` between the warps of the two bracketings (`face₁₂`, …, `face₅₄`, each proved
   pointwise with the universal quarter-interval paths). For any five warps, the pentagon loop of
   transports is the product of the fan defects `ξ(1,2,3) ξ(1,3,4) ξ(1,4,5)`
   (`pentagonLoop_eq_defects`); the four-face cocycle law `defect_cocycle` on the `3`-simplex
   `(1,3,4,5)` rewrites it as `ξ(1,2,3) ξ(1,3,5) (ξ(2,3,4)-conjugate)`, and each normalized defect
   vanishes (`defect_eq_id`). Hence the loop is trivial (`pentagonLoop_eq_id`) and any five
   word-compatible faces satisfy the pentagon (`pentagon_of_faces`). The proof does not use
   `ambientPentagon` or `ambientPentagon_classes` (checked in `Tests.lean` with `#uses`, with a
   positive control).
3. **Back-track cancellation with the derived pentagon**. `wordPathBicategory X` has the same
   data and the same proofs as `pathBicategory X` except that `pentagon` is
   `pentagon_classes_of_wordTransport`. Re-running `backTracks_agree` and the cancellation in it
   gives `realized_innerBack_eq_rightBack_word`, `realized_front_class_eq_id_word`,
   `innerRightFront_refl_word`, `backComparison_refl_word`, `pentagon_path3_word`, whose constant
   closures do not contain `ambientPentagon_classes`.

What is not claimed: the vanishing of the normalized defect is still the convexity of the space of
warps (`warpClass_unique`, through `compareInterval`), the same topological input as
`ambientPentagon`; the derivation differs in how the faces are compared (one transport groupoid of a
single path, cocycle bookkeeping), not in that input. The manuscript is not in the repository;
names are this file's own.
-/

open CategoryTheory Bicategory
open scoped unitInterval

namespace NaturalCoherence.AppendixA

open HigherLambdaModel.Lambda.ExtensionalKan GeometricTrack GeometricTrackClasses

namespace SplitDuration

open unitInterval

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-! ### 1. Left unitor word compatibility -/

/-- The warp of the word `refl · p`: rest for the first half, then run. -/
noncomputable abbrev reflTransWarp : Path (0 : I) 1 := (Path.refl (0 : I)).trans idWarp

theorem along_reflTransWarp (p : Path x y) : along p reflTransWarp = (Path.refl x).trans p := by
  apply Path.ext
  funext t
  exact path_trans_eval p.toContinuousMap (Path.refl (0 : I)) idWarp (Path.refl x) p
    (fun _ => p.source) (fun _ => rfl) t

/-- Mathlib's left unitor of `p` is `p` composed with Mathlib's left unitor of the identity warp. -/
theorem reflTrans_warp (p : Path x y) (z : I × I) :
    Path.Homotopy.reflTrans p z = p (Path.Homotopy.reflTrans idWarp z) := rfl

/-- **Word compatibility of the Mathlib left unitor**: it is the split-duration transport of the
word `refl · p` from `reflTransWarp` to the identity warp. -/
theorem reflTrans_eq_transport (p : Path x y) :
    classOf (Path.Homotopy.reflTrans p) =
      eqToHom (congrArg PObj (along_reflTransWarp p).symm) ≫
        transport p reflTransWarp idWarp ≫ eqToHom (congrArg PObj (along_idWarp _)) :=
  warpTrack_eq_transport' p (along_reflTransWarp p) (along_idWarp _)
    (Path.Homotopy.reflTrans idWarp) _ (reflTrans_warp p)

/-! ### 2. The pentagon loop of transports, through the defect cocycle -/

theorem transport_cancel_assoc (Γ : Path x y) (w w' : Path (0 : I) 1) {Z : FundamentalGroupoid (Path x y)}
    (f : PObj (along Γ w) ⟶ Z) :
    transport Γ w w' ≫ transport Γ w' w ≫ f = f := by
  rw [← Category.assoc, transport_trans, transport_self, Category.id_comp]

theorem transport_cancel (Γ : Path x y) (w w' : Path (0 : I) 1) :
    transport Γ w w' ≫ transport Γ w' w = 𝟙 _ := by
  rw [transport_trans, transport_self]

/-- The pentagon loop of transports is the product of the three fan defects. Pure transport
algebra (no vanishing used). -/
theorem pentagonLoop_eq_defects (Γ : Path x y) (w₁ w₂ w₃ w₄ w₅ : Path (0 : I) 1) :
    transport Γ w₁ w₂ ≫ transport Γ w₂ w₃ ≫ transport Γ w₃ w₄ ≫ transport Γ w₄ w₅ ≫
        transport Γ w₅ w₁ =
      defect Γ w₁ w₂ w₃ ≫ defect Γ w₁ w₃ w₄ ≫ defect Γ w₁ w₄ w₅ := by
  simp only [defect, Category.assoc, transport_cancel_assoc]

/-- The pentagon loop of transports is trivial: the fan decomposition, the four-face cocycle law
on `(1,3,4,5)`, and the vanishing of the normalized defect. -/
theorem pentagonLoop_eq_id (Γ : Path x y) (w₁ w₂ w₃ w₄ w₅ : Path (0 : I) 1) :
    transport Γ w₁ w₂ ≫ transport Γ w₂ w₃ ≫ transport Γ w₃ w₄ ≫ transport Γ w₄ w₅ ≫
        transport Γ w₅ w₁ = 𝟙 _ := by
  rw [pentagonLoop_eq_defects, defect_cocycle Γ w₁ w₃ w₄ w₅, defect_eq_id, defect_eq_id,
    defect_eq_id, Category.id_comp, Category.id_comp, Category.id_comp, transport_trans,
    transport_self]

/-- **Five word-compatible faces satisfy the pentagon.** If each of five tracks between the
reparametrizations `αᵢ = Γ ∘ wᵢ` is the transport of `Γ` between the corresponding warps, then the
long side equals the short side. -/
theorem pentagon_of_faces (Γ : Path x y) (w₁ w₂ w₃ w₄ w₅ : Path (0 : I) 1)
    {α₁ α₂ α₃ α₄ α₅ : Path x y}
    (h₁ : along Γ w₁ = α₁) (h₂ : along Γ w₂ = α₂) (h₃ : along Γ w₃ = α₃)
    (h₄ : along Γ w₄ = α₄) (h₅ : along Γ w₅ = α₅)
    (A₁₂ : PObj α₁ ⟶ PObj α₂) (A₂₃ : PObj α₂ ⟶ PObj α₃) (A₃₄ : PObj α₃ ⟶ PObj α₄)
    (A₁₅ : PObj α₁ ⟶ PObj α₅) (A₅₄ : PObj α₅ ⟶ PObj α₄)
    (e₁₂ : A₁₂ = eqToHom (congrArg PObj h₁.symm) ≫ transport Γ w₁ w₂ ≫
      eqToHom (congrArg PObj h₂))
    (e₂₃ : A₂₃ = eqToHom (congrArg PObj h₂.symm) ≫ transport Γ w₂ w₃ ≫
      eqToHom (congrArg PObj h₃))
    (e₃₄ : A₃₄ = eqToHom (congrArg PObj h₃.symm) ≫ transport Γ w₃ w₄ ≫
      eqToHom (congrArg PObj h₄))
    (e₁₅ : A₁₅ = eqToHom (congrArg PObj h₁.symm) ≫ transport Γ w₁ w₅ ≫
      eqToHom (congrArg PObj h₅))
    (e₅₄ : A₅₄ = eqToHom (congrArg PObj h₅.symm) ≫ transport Γ w₅ w₄ ≫
      eqToHom (congrArg PObj h₄)) :
    A₁₂ ≫ A₂₃ ≫ A₃₄ = A₁₅ ≫ A₅₄ := by
  subst h₁ h₂ h₃ h₄ h₅ e₁₂ e₂₃ e₃₄ e₁₅ e₅₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  calc transport Γ w₁ w₂ ≫ transport Γ w₂ w₃ ≫ transport Γ w₃ w₄
      = (transport Γ w₁ w₂ ≫ transport Γ w₂ w₃ ≫ transport Γ w₃ w₄ ≫ transport Γ w₄ w₅ ≫
          transport Γ w₅ w₁) ≫ transport Γ w₁ w₅ ≫ transport Γ w₅ w₄ := by
        simp only [Category.assoc, transport_cancel_assoc, transport_cancel, Category.comp_id]
    _ = transport Γ w₁ w₅ ≫ transport Γ w₅ w₄ := by
        rw [pentagonLoop_eq_id, Category.id_comp]

end SplitDuration

/-! ### The five pentagon faces are word-compatible transports of `(p · q) · (r · s)` -/

namespace WordPentagon

open unitInterval SplitDuration

variable {X : Type*} [TopologicalSpace X] {a b c d e : X}

/-- The four universal quarter-interval paths. -/
noncomputable abbrev u₀ : Path (0 : I) quarter := segment 0 quarter
noncomputable abbrev u₁ : Path quarter half := segment quarter half
noncomputable abbrev u₂ : Path half threeQuarter := segment half threeQuarter
noncomputable abbrev u₃ : Path threeQuarter (1 : I) := segment threeQuarter 1

/-- The five bracketings of `u₀ u₁ u₂ u₃`, as warps. -/
noncomputable abbrev ω₁ : Path (0 : I) 1 := ((u₀.trans u₁).trans u₂).trans u₃
noncomputable abbrev ω₂ : Path (0 : I) 1 := (u₀.trans (u₁.trans u₂)).trans u₃
noncomputable abbrev ω₃ : Path (0 : I) 1 := u₀.trans ((u₁.trans u₂).trans u₃)
noncomputable abbrev ω₄ : Path (0 : I) 1 := u₀.trans (u₁.trans (u₂.trans u₃))
noncomputable abbrev ω₅ : Path (0 : I) 1 := (u₀.trans u₁).trans (u₂.trans u₃)

variable (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e)

/-- The balanced word `(p · q) · (r · s)`. -/
noncomputable abbrev W : Path a e := (p.trans q).trans (r.trans s)

theorem W₀ (t : I) : W p q r s (u₀ t) = p t := by
  change ((p.trans q).trans (r.trans s)) (segment 0 quarter t) = _
  rw [quarter₀, firstHalf_eval, firstHalf_eval]
theorem W₁ (t : I) : W p q r s (u₁ t) = q t := by
  change ((p.trans q).trans (r.trans s)) (segment quarter half t) = _
  rw [quarter₁, firstHalf_eval, secondHalf_eval]
theorem W₂ (t : I) : W p q r s (u₂ t) = r t := by
  change ((p.trans q).trans (r.trans s)) (segment half threeQuarter t) = _
  rw [quarter₂, secondHalf_eval, firstHalf_eval]
theorem W₃ (t : I) : W p q r s (u₃ t) = s t := by
  change ((p.trans q).trans (r.trans s)) (segment threeQuarter 1 t) = _
  rw [quarter₃, secondHalf_eval, secondHalf_eval]

/-- `W` as a continuous map. -/
noncomputable abbrev Fm : C(I, X) := (W p q r s).toContinuousMap

theorem along₁ : along (W p q r s) ω₁ = ((p.trans q).trans r).trans s := by
  apply Path.ext; funext t
  exact path_trans_eval (Fm p q r s) _ _ _ _ (path_trans_eval (Fm p q r s) _ _ _ _
    (path_trans_eval (Fm p q r s) _ _ _ _ (W₀ p q r s) (W₁ p q r s)) (W₂ p q r s)) (W₃ p q r s) t
theorem along₂ : along (W p q r s) ω₂ = (p.trans (q.trans r)).trans s := by
  apply Path.ext; funext t
  exact path_trans_eval (Fm p q r s) _ _ _ _ (path_trans_eval (Fm p q r s) _ _ _ _ (W₀ p q r s)
    (path_trans_eval (Fm p q r s) _ _ _ _ (W₁ p q r s) (W₂ p q r s))) (W₃ p q r s) t
theorem along₃ : along (W p q r s) ω₃ = p.trans ((q.trans r).trans s) := by
  apply Path.ext; funext t
  exact path_trans_eval (Fm p q r s) _ _ _ _ (W₀ p q r s) (path_trans_eval (Fm p q r s) _ _ _ _
    (path_trans_eval (Fm p q r s) _ _ _ _ (W₁ p q r s) (W₂ p q r s)) (W₃ p q r s)) t
theorem along₄ : along (W p q r s) ω₄ = p.trans (q.trans (r.trans s)) := by
  apply Path.ext; funext t
  exact path_trans_eval (Fm p q r s) _ _ _ _ (W₀ p q r s) (path_trans_eval (Fm p q r s) _ _ _ _ (W₁ p q r s)
    (path_trans_eval (Fm p q r s) _ _ _ _ (W₂ p q r s) (W₃ p q r s))) t
theorem along₅ : along (W p q r s) ω₅ = (p.trans q).trans (r.trans s) := by
  apply Path.ext; funext t
  exact path_trans_eval (Fm p q r s) _ _ _ _ (path_trans_eval (Fm p q r s) _ _ _ _ (W₀ p q r s) (W₁ p q r s))
    (path_trans_eval (Fm p q r s) _ _ _ _ (W₂ p q r s) (W₃ p q r s)) t

/-- Face `1 → 2`: the whiskered associator `α(p,q,r) ▷ s`. -/
theorem face₁₂ :
    classOf ((Path.Homotopy.transAssoc p q r).hcomp (Path.Homotopy.refl s)) =
      eqToHom (congrArg PObj (along₁ p q r s).symm) ≫ transport (W p q r s) ω₁ ω₂ ≫
        eqToHom (congrArg PObj (along₂ p q r s)) :=
  warpTrack_eq_transport' _ (along₁ p q r s) (along₂ p q r s) ((Path.Homotopy.transAssoc u₀ u₁ u₂).hcomp
    (Path.Homotopy.refl u₃)) _ fun z => (hcomp_eval (Fm p q r s) _ _ _ _
      (associator_eval (Fm p q r s) _ _ _ _ _ _ (W₀ p q r s) (W₁ p q r s) (W₂ p q r s))
      (fun z => W₃ p q r s z.2) z).symm

/-- Face `2 → 3`: the associator `α(p, q·r, s)`. -/
theorem face₂₃ :
    classOf (Path.Homotopy.transAssoc p (q.trans r) s) =
      eqToHom (congrArg PObj (along₂ p q r s).symm) ≫ transport (W p q r s) ω₂ ω₃ ≫
        eqToHom (congrArg PObj (along₃ p q r s)) :=
  warpTrack_eq_transport' _ (along₂ p q r s) (along₃ p q r s) (Path.Homotopy.transAssoc u₀ (u₁.trans u₂) u₃) _ fun z =>
    (associator_eval (Fm p q r s) _ _ _ _ _ _ (W₀ p q r s)
      (path_trans_eval (Fm p q r s) _ _ _ _ (W₁ p q r s) (W₂ p q r s)) (W₃ p q r s) z).symm

/-- Face `3 → 4`: the whiskered associator `p ◁ α(q,r,s)`. -/
theorem face₃₄ :
    classOf ((Path.Homotopy.refl p).hcomp (Path.Homotopy.transAssoc q r s)) =
      eqToHom (congrArg PObj (along₃ p q r s).symm) ≫ transport (W p q r s) ω₃ ω₄ ≫
        eqToHom (congrArg PObj (along₄ p q r s)) :=
  warpTrack_eq_transport' _ (along₃ p q r s) (along₄ p q r s) ((Path.Homotopy.refl u₀).hcomp
    (Path.Homotopy.transAssoc u₁ u₂ u₃)) _ fun z => (hcomp_eval (Fm p q r s) _ _ _ _
      (fun z => W₀ p q r s z.2)
      (associator_eval (Fm p q r s) _ _ _ _ _ _ (W₁ p q r s) (W₂ p q r s) (W₃ p q r s)) z).symm

/-- Face `1 → 5`: the associator `α(p·q, r, s)`. -/
theorem face₁₅ :
    classOf (Path.Homotopy.transAssoc (p.trans q) r s) =
      eqToHom (congrArg PObj (along₁ p q r s).symm) ≫ transport (W p q r s) ω₁ ω₅ ≫
        eqToHom (congrArg PObj (along₅ p q r s)) :=
  warpTrack_eq_transport' _ (along₁ p q r s) (along₅ p q r s) (Path.Homotopy.transAssoc (u₀.trans u₁) u₂ u₃) _ fun z =>
    (associator_eval (Fm p q r s) _ _ _ _ _ _ (path_trans_eval (Fm p q r s) _ _ _ _ (W₀ p q r s) (W₁ p q r s))
      (W₂ p q r s) (W₃ p q r s) z).symm

/-- Face `5 → 4`: the associator `α(p, q, r·s)`. -/
theorem face₅₄ :
    classOf (Path.Homotopy.transAssoc p q (r.trans s)) =
      eqToHom (congrArg PObj (along₅ p q r s).symm) ≫ transport (W p q r s) ω₅ ω₄ ≫
        eqToHom (congrArg PObj (along₄ p q r s)) :=
  warpTrack_eq_transport' _ (along₅ p q r s) (along₄ p q r s) (Path.Homotopy.transAssoc u₀ u₁ (u₂.trans u₃)) _ fun z =>
    (associator_eval (Fm p q r s) _ _ _ _ _ _ (W₀ p q r s) (W₁ p q r s)
      (path_trans_eval (Fm p q r s) _ _ _ _ (W₂ p q r s) (W₃ p q r s)) z).symm

/-- **The ambient pentagon, derived from word transport and the defect cocycle**, in the exact
form of `ambientPentagon_classes` (Mathlib's bicategory pentagon order), without using it. -/
theorem pentagon_classes_of_wordTransport :
    horizontal (classOf (Path.Homotopy.transAssoc p q r)) (𝟙 (PObj s)) ≫
      classOf (Path.Homotopy.transAssoc p (q.trans r) s) ≫
        horizontal (𝟙 (PObj p)) (classOf (Path.Homotopy.transAssoc q r s)) =
    classOf (Path.Homotopy.transAssoc (p.trans q) r s) ≫
      classOf (Path.Homotopy.transAssoc p q (r.trans s)) := by
  have h := pentagon_of_faces (W p q r s) ω₁ ω₂ ω₃ ω₄ ω₅ (along₁ p q r s) (along₂ p q r s)
    (along₃ p q r s) (along₄ p q r s) (along₅ p q r s) _ _ _ _ _
    (face₁₂ p q r s) (face₂₃ p q r s) (face₃₄ p q r s) (face₁₅ p q r s) (face₅₄ p q r s)
  simpa only [classOf_hcomp, classOf_refl] using h

end WordPentagon

/-! ### 3. The path bicategory with the derived pentagon, and the back-track cancellation -/

section WordBicategory

universe u

set_option warn.classDefReducibility false in
/-- The geometric path bicategory, with every field as in `pathBicategory` except `pentagon`, which
is `pentagon_classes_of_wordTransport`. -/
noncomputable def wordPathBicategory (X : Type u) [TopologicalSpace X] :
    Bicategory (GeometricPathVertex X) where
  Hom a b := FundamentalGroupoid (Path a.point b.point)
  id a := PObj (Path.refl a.point)
  comp p q := PObj (p.as.trans q.as)
  homCategory _ _ := inferInstance
  whiskerLeft := fun {_ _ _} p {_ _} η => horizontal (𝟙 p) η
  whiskerRight := fun {_ _ _} {_ _} η q => horizontal η (𝟙 q)
  associator p q r := geomIso (classOf (Path.Homotopy.transAssoc p.as q.as r.as))
  leftUnitor p := geomIso (classOf (Path.Homotopy.reflTrans p.as))
  rightUnitor p := geomIso (classOf (Path.Homotopy.transRefl p.as))
  whiskerLeft_id p q := horizontal_id p.as q.as
  whiskerLeft_comp := by
    intro a b c p q q' q'' η θ
    simpa only [Category.id_comp] using horizontal_comp (𝟙 p) (𝟙 p) η θ
  id_whiskerLeft := by
    intro a b f g h
    obtain ⟨H, e⟩ := morphism_has_track h
    subst h
    exact cancel_right_before _ _ _ _ (ambient_left_natural H)
  comp_whiskerLeft := by
    intro a b c d f g h j η
    obtain ⟨H, e⟩ := morphism_has_track η
    subst η
    apply cancel_right_before
    have h := ambient_associator_natural (Path.Homotopy.refl f.as) (Path.Homotopy.refl g.as) H
    simp only [classOf_refl, horizontal_id] at h ⊢; exact h
  id_whiskerRight p q := horizontal_id p.as q.as
  comp_whiskerRight := by
    intro a b c p q r η θ j
    simpa only [Category.id_comp] using horizontal_comp η θ (𝟙 j) (𝟙 j)
  whiskerRight_id := by
    intro a b p q η
    obtain ⟨H, e⟩ := morphism_has_track η
    subst η
    apply cancel_right_before
    have h := (classOf_eq_iff _ _).mpr (ambientRightNaturality H)
    simp only [classOf_trans, classOf_hcomp, classOf_refl] at h ⊢; exact h
  whiskerRight_comp := by
    intro a b c d f g η q r
    obtain ⟨H, e⟩ := morphism_has_track η
    subst η
    apply cancel_left_before
    have h := ambient_associator_natural H (Path.Homotopy.refl q.as) (Path.Homotopy.refl r.as)
    simp only [classOf_refl, horizontal_id] at h ⊢; exact h
  whisker_assoc := by
    intro a b c d p q q' η r
    obtain ⟨H, e⟩ := morphism_has_track η
    subst η
    apply cancel_right_before
    have h := ambient_associator_natural (Path.Homotopy.refl p.as) H (Path.Homotopy.refl r.as)
    simp only [classOf_refl] at h ⊢; exact h
  whisker_exchange := by
    intro a b c p p' q q' η θ
    calc
      _ = horizontal η θ := by
        simpa only [Category.comp_id, Category.id_comp] using
          (horizontal_comp (𝟙 p) η θ (𝟙 q')).symm
      _ = _ := by
        simpa only [Category.comp_id, Category.id_comp] using horizontal_comp η (𝟙 p') (𝟙 q) θ
  pentagon p q r s := WordPentagon.pentagon_classes_of_wordTransport p.as q.as r.as s.as
  triangle p q := by
    have e := (classOf_eq_iff _ _).mpr (ambientTriangle p.as q.as)
    simp only [classOf_hcomp, classOf_trans, classOf_refl] at e ⊢; exact e

end WordBicategory

section WordBackTracks

noncomputable local instance instWordPathBicategory {X : Type*} [TopologicalSpace X] :
    Bicategory (GeometricPathVertex X) := wordPathBicategory X

/-- Faithful whiskering by a geometric path, in `wordPathBicategory`. -/
theorem horizontal_left_injective_word {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) {q r : Path b c} {f g : PObj q ⟶ PObj r}
    (e : horizontal (𝟙 (PObj p)) f = horizontal (𝟙 (PObj p)) g) : f = g :=
  whiskerLeft_injective_of_reversal (B := GeometricPathVertex X)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (PObj p) (PObj p.symm)
    (geomIso (classOf (Path.Homotopy.reflSymmTrans p).symm)) (h := PObj q) (k := PObj r) e

variable (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
  (r : K.PathSpace c d) (s : K.PathSpace d e)

/-- The two back tracks agree, with the pentagon of `backTracks_agree` supplied by
`pentagon_classes_of_wordTransport`. -/
theorem realized_innerBack_eq_rightBack_word :
    tri K (K.pentagonInnerBackTriangle p q r s) = tri K (K.pentagonRightBackTriangle p q r s) := by
  let X := K.toSimplicialSet.realization
  let V := fun x : K.Obj => (⟨K.toSimplicialSet.realizedVertex x⟩ : GeometricPathVertex X)
  let E := fun {x y : K.Obj} (u : K.PathSpace x y) => (PObj (K.realizedEdge u) : V x ⟶ V y)
  exact backTracks_agree (B := GeometricPathVertex X)
    (a := V a) (b := V b) (c := V c) (d := V d) (e := V e)
    (P := E p) (Q := E q) (R := E r) (S := E s) (PQ := E (K.compPath p q))
    (QR := E (K.compPath q r)) (RS := E (K.compPath r s))
    (PQ_R := E (K.compPath (K.compPath p q) r)) (P_QR := E (K.compPath p (K.compPath q r)))
    (Q_RS := E (K.compPath q (K.compPath r s)))
    (PQR_S := E (K.compPath (K.compPath (K.compPath p q) r) s))
    (geomIso (comp K p q)) (geomIso (comp K q r)) (geomIso (comp K r s))
    (geomIso (comp K (K.compPath p q) r)) (geomIso (comp K p (K.compPath q r)))
    (geomIso (comp K q (K.compPath r s))) (geomIso (comp K (K.compPath (K.compPath p q) r) s))
    (tri K (K.assocTriangle p q r)) (tri K (K.assocTriangle (K.compPath p q) r s))
    (tri K (K.whiskerLeftCompTriangle q r s)) (classOf (K.realizedPath2 (K.associatorPath2 p q r)))
    (tri K (K.whiskerRightTriangle (K.associatorPath2 p q r) s))
    (tri K (K.pentagonRightBackTriangle p q r s)) (tri K (K.pentagonInnerBackTriangle p q r s))
    (tri_isIso K (K.whiskerLeftCompTriangle q r s))
    (assocTriangle_class K p q r) (assocTriangle_class K (K.compPath p q) r s)
    (rightBack_class K p q r s) (whiskerLeftCompTriangle_class K q r s)
    (by
      change tri K (K.assocTriangle p q r) ≫
        classOf (K.realizedPath2 (K.trianglePath2 _ _)) = comp K p (K.compPath q r)
      rw [K.realized_triangle_comparison_transport, ← Category.assoc, Groupoid.comp_inv,
        Category.id_comp])
    (whiskerRightTriangle_class K (K.associatorPath2 p q r) s)
    (innerBack_class K p q r s)

/-- `JF = id` from the derived pentagon and the existing cancellation
(`realized_innerBack_eq_whisker_front`). -/
theorem realized_front_class_eq_id_word :
    classOf (K.realizedPath2 (K.pentagonInnerRightFrontPath2 p q r s)) = 𝟙 _ := by
  apply horizontal_left_injective_word (K.realizedEdge p)
  rw [horizontal_id]
  have h1 := realized_innerBack_eq_whisker_front K p q r s
  rw [realized_innerBack_eq_rightBack_word K p q r s] at h1
  exact (cancel_mono _).1 (h1.symm.trans (Category.id_comp _).symm)

theorem innerRightFront_refl_word :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  rw [realized_front_class_eq_id_word, K.realized_identity_transport, classOf_refl]

theorem backComparison_refl_word :
    Nonempty (K.Path3
      (K.trianglePath2 (K.pentagonInnerBackTriangle p q r s)
        (K.pentagonRightBackTriangle p q r s))
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))) :=
  (innerRightFront_refl_word K p q r s).map
    (K.pentagonBackComparisonReflPath3OfFrontPath3 p q r s)

theorem pentagon_path3_word :
    Nonempty (K.Path3
      (K.transPath2 (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s)))
      (K.transPath2
        (K.transPath2 (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))) :=
  (innerRightFront_refl_word K p q r s).map
    (K.pentagonPath3OfInnerRightFrontReflPath3 p q r s)

end WordBackTracks

end NaturalCoherence.AppendixA
