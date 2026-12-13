import NaturalCoherence.Recipes

/-!
# Representing shapes for the fixed-recipe boundaries

`Recipes.lean` gives strictly natural recipe tetrahedra for data living in `U F A`. Here the data
become arbitrary data of every chosen Kan complex.

* `MixedData X`: an edge `α`, a `2`-simplex `η` with degenerate `d₀` at `c`, an edge `δ` out of
  `c`, with `α` ending at vertex `0` of `η`. `MixedData.shape` (a `2`-simplex with its edge `12`
  collapsed, with two edges glued on, as iterated pushouts) represents it:
  `MixedData.equiv : (shape ⟶ X) ≃ MixedData X`.
* `PathData X`: four composable edges. `PathData.shape` (edges glued end to end, the spine of
  `Δ[4]`) represents it: `PathData.equiv`.
* `MixedData.ofNative` / `nα, nβ, nγ, nη, nδ` and `PathData.ofNative` / `np, nq, nr, ns` translate
  between native recipe data in `K.toNKan` and these Mathlib-level data.
* `NKan.Hom.mixedTetOf`, `NKan.Hom.pentagonPath3Of`: transport onto any target data whose simplices
  are the images.
* `MixedData.filler α η δ`: for **every** `K` and **all** native data `α, η : β ⇒ γ, δ` of `K`, a
  `Tetrahedron` of `K` with faces `reflPath2 (reflPath d)`, `symmPath2 (associatorPath2 α γ δ)`,
  `whiskerRightPath2 (whiskerLeftPath2 α η) δ`, `whiskerLeftWhiskerRightMidPath2 α η δ` (in order
  `d₀..d₃`). `MixedData.filler_strict`: a strict map `g` sends it to the filler on the transported
  data. It is the strictly natural filler of `mixedBoundary` over `shape`, evaluated at the
  classifying map of the data.
* `PathData.filler p q r s`, `PathData.filler_strict`: the same for the inner-right pentagon
  `Path3` from `pentagonInnerRightFrontPath2 p q r s` to `reflPath2 (compPath q (compPath r s))`.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence

open HigherLambdaModel.Lambda

/-! ### Transport onto arbitrary target data -/

namespace NKan.Hom

open ExtensionalKan

variable {K L : NKan} (F : Hom K L)

/-- `mixedTet` with arbitrary target data whose simplices are the images of the source data. -/
def mixedTetOf {a b c d : K.Obj} (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d)
    {a' b' c' d' : L.Obj} (α' : L.PathSpace a' b') {β' γ' : L.PathSpace b' c'}
    (η' : L.Path2 β' γ') (δ' : L.PathSpace c' d')
    (hc : c' = F.map 0 c) (hd : d' = F.map 0 d)
    (hα : α'.simplex = F.map 1 α.simplex) (hβ : β'.simplex = F.map 1 β.simplex)
    (hγ : γ'.simplex = F.map 1 γ.simplex) (hη : η'.simplex = F.map 2 η.simplex)
    (hδ : δ'.simplex = F.map 1 δ.simplex)
    (T : K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
      (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle) :
    L.Tetrahedron (L.reflPath2 (L.reflPath d')).toTriangle
      (L.symmPath2 (L.associatorPath2 α' γ' δ')).toTriangle
      (L.whiskerRightPath2 (L.whiskerLeftPath2 α' η') δ').toTriangle
      (L.whiskerLeftWhiskerRightMidPath2 α' η' δ').toTriangle where
  simplex := F.map 3 T.simplex
  face0 := by
    rw [← F.map_face 2 0 _ (by omega), T.face0]
    exact (F.reflPath2_map _ _ (F.reflPath_map _ _ hd)).symm
  face1 := by
    rw [← F.map_face 2 1 _ (by omega), T.face1]
    exact (F.symmPath2_map _ _ hd
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ hα hγ) hδ)
      (F.associatorPath2_map _ _ _ _ _ _ hα hγ hδ)).symm
  face2 := by
    rw [← F.map_face 2 2 _ (by omega), T.face2]
    exact (F.whiskerRightPath2_map _ _ _ _ hc (F.compPath_map _ _ _ _ hα hβ)
      (F.compPath_map _ _ _ _ hα hγ) (F.whiskerLeftPath2_map _ _ _ _ hα hβ hγ hη) hδ).symm
  face3 := by
    rw [← F.map_face 2 3 _ (by omega), T.face3]
    exact (F.whiskerLeftWhiskerRightMidPath2_map _ _ _ _ _ _ hc hα hβ hγ hη hδ).symm

/-- `pentagonPath3` with arbitrary target data whose simplices are the images of the source
data. -/
def pentagonPath3Of {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    {a' b' c' d' e' : L.Obj} (p' : L.PathSpace a' b') (q' : L.PathSpace b' c')
    (r' : L.PathSpace c' d') (s' : L.PathSpace d' e')
    (hd : d' = F.map 0 d) (he : e' = F.map 0 e)
    (hp : p'.simplex = F.map 1 p.simplex) (hq : q'.simplex = F.map 1 q.simplex)
    (hr : r'.simplex = F.map 1 r.simplex) (hs : s'.simplex = F.map 1 s.simplex)
    (T : K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) :
    L.Path3 (L.pentagonInnerRightFrontPath2 p' q' r' s')
      (L.reflPath2 (L.compPath q' (L.compPath r' s'))) where
  simplex := F.map 3 T.simplex
  face0 := by
    rw [← F.map_face 2 0 _ (by omega), T.face0]
    exact (F.reflPath2_map _ _ (F.reflPath_map _ _ he)).symm
  face1 := by
    rw [← F.map_face 2 1 _ (by omega), T.face1]
    exact (F.reflPath2_map _ _ (F.compPath_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs))).symm
  face2 := by
    rw [← F.map_face 2 2 _ (by omega), T.face2]
    exact (F.pentagonInnerRightFrontPath2_map p q r s _ _ _ _ hp hq hr hs hd).symm
  face3 := by
    rw [← F.map_face 2 3 _ (by omega), T.face3]
    exact (F.reflPath2_map _ _ (F.compPath_map _ _ _ _ hq (F.compPath_map _ _ _ _ hr hs))).symm

end NKan.Hom

/-! ### Mixed-whiskering data and its representing shape -/

/-- Mixed-whiskering data in a simplicial set: an edge `α`, a `2`-simplex `η` whose face `d₀` is
the degenerate edge at the vertex `c`, and an edge `δ` out of `c`; the edge `α` ends at vertex `0`
of `η`. -/
structure MixedData (X : SSet.{0}) where
  α : X _⦋1⦌
  η : X _⦋2⦌
  δ : X _⦋1⦌
  c : X _⦋0⦌
  hα : X.δ 0 α = X.δ 1 (X.δ 2 η)
  hη : X.δ 0 η = X.σ 0 c
  hδ : X.δ 1 δ = c

lemma app_δ {X Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    f.app _ (X.δ i x) = Y.δ i (f.app _ x) :=
  NatTrans.naturality_apply f _ x

lemma app_σ {X Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    f.app _ (X.σ i x) = Y.σ i (f.app _ x) :=
  NatTrans.naturality_apply f _ x

namespace MixedData

variable {X Y Z : SSet.{0}}

@[ext]
lemma ext' {D D' : MixedData X} (h1 : D.α = D'.α) (h2 : D.η = D'.η) (h3 : D.δ = D'.δ)
    (h4 : D.c = D'.c) : D = D' := by
  cases D; cases D'; cases h1; cases h2; cases h3; cases h4; rfl

/-- Transport along a map of simplicial sets. -/
def map (D : MixedData X) (f : X ⟶ Y) : MixedData Y where
  α := f.app _ D.α
  η := f.app _ D.η
  δ := f.app _ D.δ
  c := f.app _ D.c
  hα := by rw [← app_δ, D.hα, app_δ, app_δ]
  hη := by rw [← app_δ, D.hη, app_σ]
  hδ := by rw [← app_δ, D.hδ]

lemma map_comp (D : MixedData X) (f : X ⟶ Y) (g : Y ⟶ Z) : D.map (f ≫ g) = (D.map f).map g :=
  rfl

/-- The `2`-simplex with its edge `12` collapsed to a point. -/
noncomputable abbrev H : SSet.{0} := pushout (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) (stdSimplex.σ 0 : Δ[1] ⟶ Δ[0])

noncomputable def ηH : H _⦋2⦌ := yonedaEquiv (pushout.inl _ _)
noncomputable def cH : H _⦋0⦌ := yonedaEquiv (pushout.inr _ _)

lemma δ_ηH : H.δ 0 ηH = H.σ 0 cH := by
  rw [ηH, cH, ← stdSimplex.yonedaEquiv_δ_comp, pushout.condition, stdSimplex.yonedaEquiv_σ_comp]

/-- Glue `α` (by its target) to vertex `0` of `H`. -/
noncomputable abbrev A₁ : SSet.{0} :=
  pushout (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) (yonedaEquiv.symm (H.δ 1 (H.δ 2 ηH)))

/-- **The representing shape of mixed-whiskering data**: then glue `δ` (by its source) to the
collapsed vertex. -/
noncomputable abbrev shape : SSet.{0} :=
  pushout (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1])
    (yonedaEquiv.symm ((pushout.inr _ _ : H ⟶ A₁).app _ cH))

noncomputable def iH : H ⟶ shape := pushout.inr _ _ ≫ pushout.inr _ _

/-- The universal mixed data. -/
noncomputable def univ : MixedData shape where
  α := yonedaEquiv (pushout.inl _ _ ≫ pushout.inr _ _)
  η := iH.app _ ηH
  δ := yonedaEquiv (pushout.inl _ _)
  c := iH.app _ cH
  hα := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, pushout.condition, Category.assoc,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, app_δ, app_δ]
    rfl
  hη := by rw [← app_δ, δ_ηH, app_σ]
  hδ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, pushout.condition, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl

/-- The classifying map of mixed data. -/
noncomputable def descH (D : MixedData X) : H ⟶ X :=
  pushout.desc (yonedaEquiv.symm D.η) (yonedaEquiv.symm D.c) (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.σ_comp_yonedaEquiv_symm, D.hη])

lemma descH_η (D : MixedData X) : (descH D).app _ ηH = D.η := by
  rw [ηH, ← SSet.yonedaEquiv_comp, descH, pushout.inl_desc, Equiv.apply_symm_apply]

lemma descH_c (D : MixedData X) : (descH D).app _ cH = D.c := by
  rw [cH, ← SSet.yonedaEquiv_comp, descH, pushout.inr_desc, Equiv.apply_symm_apply]

noncomputable def desc₁ (D : MixedData X) : A₁ ⟶ X :=
  pushout.desc (yonedaEquiv.symm D.α) (descH D) (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, app_δ, app_δ, descH_η,
      D.hα])

noncomputable def desc (D : MixedData X) : shape ⟶ X :=
  pushout.desc (yonedaEquiv.symm D.δ) (desc₁ D) (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, D.hδ]
    congr 1
    change D.c = (pushout.inr _ _ ≫ desc₁ D).app _ cH
    rw [desc₁, pushout.inr_desc, descH_c])

lemma univ_map_desc (D : MixedData X) : univ.map (desc D) = D := by
  ext
  · show (desc D).app _ (yonedaEquiv (pushout.inl _ _ ≫ pushout.inr _ _)) = D.α
    rw [← SSet.yonedaEquiv_comp, Category.assoc, desc, pushout.inr_desc, desc₁, pushout.inl_desc,
      Equiv.apply_symm_apply]
  · show (desc D).app _ (iH.app _ ηH) = D.η
    rw [← NatTrans.comp_app_apply, iH, Category.assoc, desc, pushout.inr_desc, desc₁,
      pushout.inr_desc, descH_η]
  · show (desc D).app _ (yonedaEquiv (pushout.inl _ _)) = D.δ
    rw [← SSet.yonedaEquiv_comp, desc, pushout.inl_desc, Equiv.apply_symm_apply]
  · show (desc D).app _ (iH.app _ cH) = D.c
    rw [← NatTrans.comp_app_apply, iH, Category.assoc, desc, pushout.inr_desc, desc₁,
      pushout.inr_desc, descH_c]

lemma hom_ext {f g : shape ⟶ X} (h : univ.map f = univ.map g) : f = g := by
  have hα := congrArg MixedData.α h
  have hη := congrArg MixedData.η h
  have hδ := congrArg MixedData.δ h
  have hc := congrArg MixedData.c h
  apply pushout.hom_ext
  · exact yonedaEquiv.injective hδ
  · apply pushout.hom_ext
    · exact yonedaEquiv.injective hα
    · apply pushout.hom_ext
      · apply yonedaEquiv.injective
        change (iH ≫ f).app _ ηH = (iH ≫ g).app _ ηH
        exact hη
      · apply yonedaEquiv.injective
        change (iH ≫ f).app _ cH = (iH ≫ g).app _ cH
        exact hc

lemma desc_comp (D : MixedData X) (f : X ⟶ Y) : desc D ≫ f = desc (D.map f) :=
  hom_ext (by rw [map_comp, univ_map_desc, univ_map_desc])

/-- **`shape` represents mixed data.** -/
noncomputable def equiv (X : SSet.{0}) : (shape ⟶ X) ≃ MixedData X where
  toFun f := univ.map f
  invFun := desc
  left_inv _ := hom_ext (univ_map_desc _)
  right_inv := univ_map_desc

/-! #### Native mixed data -/

section Native

variable {K : ChosenKan.{0}} (D : MixedData K.X)

lemma nface_one (σ : K.X _⦋1⦌) (i : ℕ) (h : i ≤ 1) :
    K.toNKan.face 0 i σ = K.X.δ ⟨i, by omega⟩ σ := K.nface_eq h σ

lemma nface_two (σ : K.X _⦋2⦌) (i : ℕ) (h : i ≤ 2) :
    K.toNKan.face 1 i σ = K.X.δ ⟨i, by omega⟩ σ := K.nface_eq h σ

/-- The native edge `α`. -/
def nα : K.toNKan.PathSpace (K.X.δ 1 D.α) (K.X.δ 0 D.α) where
  simplex := D.α
  source := nface_one _ 1 (by omega)
  target := nface_one _ 0 (by omega)

lemma δ0_δ2 : K.X.δ 0 (K.X.δ 2 D.η) = D.c := by
  have h := ChosenKan.δδ (K := K) (n := 0) (i := 0) (j := 1) (by decide) D.η
  refine h.trans ?_
  change K.X.δ 1 (K.X.δ 0 D.η) = D.c
  rw [D.hη]
  exact ChosenKan.δσ_succ (K := K) (i := 0) D.c

/-- The native edge `β = d₂ η`. -/
def nβ : K.toNKan.PathSpace (K.X.δ 0 D.α) D.c where
  simplex := K.X.δ 2 D.η
  source := (nface_one _ 1 (by omega)).trans D.hα.symm
  target := (nface_one _ 0 (by omega)).trans (δ0_δ2 D)

/-- The native edge `γ = d₁ η`. -/
def nγ : K.toNKan.PathSpace (K.X.δ 0 D.α) D.c where
  simplex := K.X.δ 1 D.η
  source := by
    refine (nface_one _ 1 (by omega)).trans ?_
    rw [D.hα]
    exact (ChosenKan.δδ (K := K) (n := 0) (i := 1) (j := 1) le_rfl D.η).symm
  target := by
    refine (nface_one _ 0 (by omega)).trans ?_
    have h := ChosenKan.δδ (K := K) (n := 0) (i := 0) (j := 0) le_rfl D.η
    refine h.trans ?_
    change K.X.δ 0 (K.X.δ 0 D.η) = D.c
    rw [D.hη]
    exact ChosenKan.δσ_self (K := K) (i := 0) D.c

/-- The native `2`-cell `η : β ⇒ γ`. -/
def nη : K.toNKan.Path2 (nβ D) (nγ D) where
  simplex := D.η
  face0 := (nface_two _ 0 (by omega)).trans (D.hη.trans (K.ndegen_eq (by omega) D.c).symm)
  face1 := nface_two _ 1 (by omega)
  face2 := nface_two _ 2 (by omega)

/-- The native edge `δ`. -/
def nδ : K.toNKan.PathSpace D.c (K.X.δ 0 D.δ) where
  simplex := D.δ
  source := (nface_one _ 1 (by omega)).trans D.hδ
  target := nface_one _ 0 (by omega)

variable {a b c d : K.toNKan.Obj}

/-- Mixed data from native data. -/
def ofNative (α : K.toNKan.PathSpace a b) {β γ : K.toNKan.PathSpace b c}
    (η : K.toNKan.Path2 β γ) (δ : K.toNKan.PathSpace c d) : MixedData K.X where
  α := α.simplex
  η := η.simplex
  δ := δ.simplex
  c := c
  hα := ((nface_one α.simplex 0 (by omega)).symm.trans α.target).trans
    (((nface_one β.simplex 1 (by omega)).symm.trans β.source).symm.trans
      (congrArg (fun x => K.X.δ 1 x) (η.face2.symm.trans (nface_two η.simplex 2 (by omega)))))
  hη := (nface_two η.simplex 0 (by omega)).symm.trans (η.face0.trans (K.ndegen_eq (by omega) c))
  hδ := (nface_one δ.simplex 1 (by omega)).symm.trans δ.source

end Native

/-! #### Natural mixed tetrahedra on arbitrary data -/

/-- The universal mixed data in `U F shape`. -/
noncomputable abbrev D₀ : MixedData (free shape).X := univ.map (unit shape)

/-- The universal tetrahedron: the repository's native mixed tetrahedron in `U F shape`. -/
noncomputable def T₀ :=
  (free shape).toNKan.mixedNormalizedBoundary_native (nα D₀) (nη D₀) (nδ D₀)

lemma D₀_map_lift {K : ChosenKan.{0}} (D : MixedData K.X) :
    D₀.map (lift K (desc D)).hom = D := by
  rw [← map_comp, unit_lift, univ_map_desc]

variable {K : ChosenKan.{0}} {a b c d : K.toNKan.Obj}

/-- **The natural mixed-whiskering tetrahedron on arbitrary data.** For every chosen Kan complex
`K` and all native data `α, η : β ⇒ γ, δ` of `K`, a tetrahedron of `K` whose faces, in the order
`d₀, d₁, d₂, d₃`, are `reflPath2 (reflPath d)`, `symmPath2 (associatorPath2 α γ δ)`,
`whiskerRightPath2 (whiskerLeftPath2 α η) δ` and `whiskerLeftWhiskerRightMidPath2 α η δ`. -/
noncomputable def filler (α : K.toNKan.PathSpace a b) {β γ : K.toNKan.PathSpace b c}
    (η : K.toNKan.Path2 β γ) (δ : K.toNKan.PathSpace c d) :
    K.toNKan.Tetrahedron (K.toNKan.reflPath2 (K.toNKan.reflPath d)).toTriangle
      (K.toNKan.symmPath2 (K.toNKan.associatorPath2 α γ δ)).toTriangle
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 α η) δ).toTriangle
      (K.toNKan.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle :=
  have h := D₀_map_lift (ofNative α η δ)
  (ChosenKan.liftN K (desc (ofNative α η δ))).mixedTetOf (nα D₀) (nη D₀) (nδ D₀) α η δ
    (congrArg MixedData.c h).symm
    (by
      change d = (lift K _).hom.app _ ((free shape).X.δ 0 D₀.δ)
      rw [app_δ]
      change d = K.X.δ 0 (D₀.map (lift K _).hom).δ
      rw [h]
      exact δ.target.symm.trans (nface_one _ 0 (by omega)))
    (congrArg MixedData.α h).symm
    (by
      change β.simplex = (lift K _).hom.app _ ((free shape).X.δ 2 D₀.η)
      rw [app_δ]
      change β.simplex = K.X.δ 2 (D₀.map (lift K _).hom).η
      rw [h]
      exact η.face2.symm.trans (nface_two _ 2 (by omega)))
    (by
      change γ.simplex = (lift K _).hom.app _ ((free shape).X.δ 1 D₀.η)
      rw [app_δ]
      change γ.simplex = K.X.δ 1 (D₀.map (lift K _).hom).η
      rw [h]
      exact η.face1.symm.trans (nface_two _ 1 (by omega)))
    (congrArg MixedData.η h).symm
    (congrArg MixedData.δ h).symm
    T₀

lemma filler_simplex (α : K.toNKan.PathSpace a b) {β γ : K.toNKan.PathSpace b c}
    (η : K.toNKan.Path2 β γ) (δ : K.toNKan.PathSpace c d) :
    (filler α η δ).simplex = (lift K (desc (ofNative α η δ))).hom.app _ T₀.simplex := rfl

/-- **Strict naturality in the data.** A strict map `g : K ⟶ L` carries the filler on `α, η, δ`
to the filler on the transported data `g α, g η, g δ`. -/
theorem filler_strict {L : ChosenKan.{0}} (g : K ⟶ L) (α : K.toNKan.PathSpace a b)
    {β γ : K.toNKan.PathSpace b c} (η : K.toNKan.Path2 β γ) (δ : K.toNKan.PathSpace c d) :
    g.hom.app _ (filler α η δ).simplex =
      (filler ((ChosenKan.Hom.toN g).path α) ((ChosenKan.Hom.toN g).path2 η)
        ((ChosenKan.Hom.toN g).path δ)).simplex := by
  rw [filler_simplex, filler_simplex]
  have : ofNative ((ChosenKan.Hom.toN g).path α) ((ChosenKan.Hom.toN g).path2 η)
      ((ChosenKan.Hom.toN g).path δ) = (ofNative α η δ).map g.hom := rfl
  rw [this, ← desc_comp, ← lift_comp_strict]
  rfl

end MixedData


/-! ### Composable paths of length four and their representing shape -/

/-- Glue a new edge onto `X`, its source identified with the vertex `v`. -/
noncomputable abbrev glue (X : SSet.{0}) (v : X _⦋0⦌) : SSet.{0} :=
  pushout (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]) (yonedaEquiv.symm v)

namespace glue

variable {X Y : SSet.{0}} {v : X _⦋0⦌}

/-- The new edge. -/
noncomputable def edge : (glue X v) _⦋1⦌ := yonedaEquiv (pushout.inl _ _)

/-- The inclusion of `X`. -/
noncomputable def incl : X ⟶ glue X v := pushout.inr _ _

lemma δ_edge : (glue X v).δ 1 edge = (incl (v := v)).app _ v := by
  rw [edge, ← stdSimplex.yonedaEquiv_δ_comp, pushout.condition, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

noncomputable def desc (f : X ⟶ Y) (e : Y _⦋1⦌) (h : Y.δ 1 e = f.app _ v) : glue X v ⟶ Y :=
  pushout.desc (yonedaEquiv.symm e) f (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, h])

lemma desc_edge (f : X ⟶ Y) (e : Y _⦋1⦌) (h : Y.δ 1 e = f.app _ v) :
    (desc f e h).app _ edge = e := by
  rw [edge, ← SSet.yonedaEquiv_comp, desc, pushout.inl_desc, Equiv.apply_symm_apply]

lemma incl_desc (f : X ⟶ Y) (e : Y _⦋1⦌) (h : Y.δ 1 e = f.app _ v) :
    incl ≫ desc f e h = f := pushout.inr_desc _ _ _

lemma hom_ext {f g : glue X v ⟶ Y} (h₁ : f.app _ edge = g.app _ edge)
    (h₂ : incl ≫ f = incl ≫ g) : f = g := by
  apply pushout.hom_ext
  · apply yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact h₁
  · exact h₂

end glue

/-- Four composable edges in a simplicial set. -/
structure PathData (X : SSet.{0}) where
  p : X _⦋1⦌
  q : X _⦋1⦌
  r : X _⦋1⦌
  s : X _⦋1⦌
  hpq : X.δ 1 q = X.δ 0 p
  hqr : X.δ 1 r = X.δ 0 q
  hrs : X.δ 1 s = X.δ 0 r

namespace PathData

variable {X Y Z : SSet.{0}}

@[ext]
lemma ext' {D D' : PathData X} (h1 : D.p = D'.p) (h2 : D.q = D'.q) (h3 : D.r = D'.r)
    (h4 : D.s = D'.s) : D = D' := by
  cases D; cases D'; cases h1; cases h2; cases h3; cases h4; rfl

def map (D : PathData X) (f : X ⟶ Y) : PathData Y where
  p := f.app _ D.p
  q := f.app _ D.q
  r := f.app _ D.r
  s := f.app _ D.s
  hpq := by rw [← app_δ, D.hpq, app_δ]
  hqr := by rw [← app_δ, D.hqr, app_δ]
  hrs := by rw [← app_δ, D.hrs, app_δ]

lemma map_comp (D : PathData X) (f : X ⟶ Y) (g : Y ⟶ Z) : D.map (f ≫ g) = (D.map f).map g :=
  rfl

noncomputable abbrev S₁ : SSet.{0} := glue Δ[1] (Δ[1].δ 0 (yonedaEquiv (𝟙 _)))
noncomputable abbrev S₂ : SSet.{0} := glue S₁ (S₁.δ 0 glue.edge)
/-- **The representing shape of four composable edges** (the spine of `Δ[4]`, built by gluing). -/
noncomputable abbrev shape : SSet.{0} := glue S₂ (S₂.δ 0 glue.edge)

noncomputable def i₂ : S₂ ⟶ shape := glue.incl
noncomputable def i₁ : S₁ ⟶ shape := glue.incl ≫ i₂
noncomputable def i₀ : Δ[1] ⟶ shape := glue.incl ≫ i₁

/-- The universal composable edges. -/
noncomputable def univ : PathData shape where
  p := i₀.app _ (yonedaEquiv (𝟙 _))
  q := i₁.app _ glue.edge
  r := i₂.app _ glue.edge
  s := glue.edge
  hpq := by
    rw [← app_δ, glue.δ_edge, i₀, NatTrans.comp_app_apply, app_δ]
    exact app_δ i₁ 0 _
  hqr := by
    rw [← app_δ, glue.δ_edge, i₁, NatTrans.comp_app_apply, app_δ]
    exact app_δ i₂ 0 _
  hrs := by rw [glue.δ_edge, i₂, app_δ]

lemma yonedaEquiv_symm_app_id {n : ℕ} (x : X _⦋n⦌) :
    (SSet.yonedaEquiv.symm x).app _ (yonedaEquiv (𝟙 Δ[n])) = x := by
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

noncomputable def desc₁ (D : PathData X) : S₁ ⟶ X :=
  glue.desc (SSet.yonedaEquiv.symm D.p) D.q (by rw [D.hpq, app_δ, yonedaEquiv_symm_app_id])

noncomputable def desc₂ (D : PathData X) : S₂ ⟶ X :=
  glue.desc (desc₁ D) D.r (by rw [D.hqr, app_δ, desc₁, glue.desc_edge])

/-- The classifying map of four composable edges. -/
noncomputable def desc (D : PathData X) : shape ⟶ X :=
  glue.desc (desc₂ D) D.s (by rw [D.hrs, app_δ, desc₂, glue.desc_edge])

lemma i₂_desc (D : PathData X) : i₂ ≫ desc D = desc₂ D := glue.incl_desc _ _ _

lemma i₁_desc (D : PathData X) : i₁ ≫ desc D = desc₁ D := by
  rw [i₁, Category.assoc, i₂_desc, desc₂, glue.incl_desc]

lemma i₀_desc (D : PathData X) : i₀ ≫ desc D = SSet.yonedaEquiv.symm D.p := by
  rw [i₀, Category.assoc, i₁_desc, desc₁, glue.incl_desc]

lemma univ_map_desc (D : PathData X) : univ.map (desc D) = D := by
  ext
  · show (desc D).app _ (i₀.app _ (yonedaEquiv (𝟙 _))) = D.p
    rw [← NatTrans.comp_app_apply, i₀_desc, yonedaEquiv_symm_app_id]
  · show (desc D).app _ (i₁.app _ glue.edge) = D.q
    rw [← NatTrans.comp_app_apply, i₁_desc, desc₁, glue.desc_edge]
  · show (desc D).app _ (i₂.app _ glue.edge) = D.r
    rw [← NatTrans.comp_app_apply, i₂_desc, desc₂, glue.desc_edge]
  · show (desc D).app _ glue.edge = D.s
    rw [desc, glue.desc_edge]

lemma hom_ext {f g : shape ⟶ X} (h : univ.map f = univ.map g) : f = g := by
  have hp := congrArg PathData.p h
  have hq := congrArg PathData.q h
  have hr := congrArg PathData.r h
  have hs := congrArg PathData.s h
  refine glue.hom_ext hs (glue.hom_ext ?_ (glue.hom_ext ?_ ?_))
  · simpa only [map, univ, i₂, ← NatTrans.comp_app_apply, Category.assoc] using hr
  · simpa only [map, univ, i₁, i₂, ← NatTrans.comp_app_apply, Category.assoc] using hq
  · apply yonedaEquiv.injective
    rw [← Category.id_comp (glue.incl ≫ _), ← Category.id_comp (glue.incl ≫ glue.incl ≫ _ ≫ g),
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    simpa only [map, univ, i₀, i₁, i₂, ← NatTrans.comp_app_apply, Category.assoc] using hp

lemma desc_comp (D : PathData X) (f : X ⟶ Y) : desc D ≫ f = desc (D.map f) :=
  hom_ext (by rw [map_comp, univ_map_desc, univ_map_desc])

/-- **`shape` represents four composable edges.** -/
noncomputable def equiv (X : SSet.{0}) : (shape ⟶ X) ≃ PathData X where
  toFun f := univ.map f
  invFun := desc
  left_inv _ := hom_ext (univ_map_desc _)
  right_inv := univ_map_desc

/-! #### Native paths and the natural pentagon 3-cell -/

section Native

variable {K : ChosenKan.{0}} (D : PathData K.X)

open MixedData (nface_one)

def np : K.toNKan.PathSpace (K.X.δ 1 D.p) (K.X.δ 0 D.p) :=
  ⟨D.p, nface_one _ 1 (by omega), nface_one _ 0 (by omega)⟩
def nq : K.toNKan.PathSpace (K.X.δ 0 D.p) (K.X.δ 0 D.q) :=
  ⟨D.q, (nface_one _ 1 (by omega)).trans D.hpq, nface_one _ 0 (by omega)⟩
def nr : K.toNKan.PathSpace (K.X.δ 0 D.q) (K.X.δ 0 D.r) :=
  ⟨D.r, (nface_one _ 1 (by omega)).trans D.hqr, nface_one _ 0 (by omega)⟩
def ns : K.toNKan.PathSpace (K.X.δ 0 D.r) (K.X.δ 0 D.s) :=
  ⟨D.s, (nface_one _ 1 (by omega)).trans D.hrs, nface_one _ 0 (by omega)⟩

variable {a b c d e : K.toNKan.Obj}

lemma src_eq_tgt {x y z : K.toNKan.Obj} (u : K.toNKan.PathSpace x y)
    (w : K.toNKan.PathSpace y z) : K.X.δ 1 w.simplex = K.X.δ 0 u.simplex :=
  ((nface_one _ 1 (by omega)).symm.trans w.source).trans
    ((nface_one _ 0 (by omega)).symm.trans u.target).symm

/-- Path data from native paths. -/
def ofNative (p : K.toNKan.PathSpace a b) (q : K.toNKan.PathSpace b c)
    (r : K.toNKan.PathSpace c d) (s : K.toNKan.PathSpace d e) : PathData K.X :=
  ⟨p.simplex, q.simplex, r.simplex, s.simplex, src_eq_tgt p q, src_eq_tgt q r, src_eq_tgt r s⟩

end Native

noncomputable abbrev D₀ : PathData (free shape).X := univ.map (unit shape)

/-- The universal pentagon 3-cell: the repository's native one in `U F shape`. -/
noncomputable def T₀ :=
  (free shape).toNKan.frontSeedFS2_native (np D₀) (nq D₀) (nr D₀) (ns D₀)

lemma D₀_map_lift {K : ChosenKan.{0}} (D : PathData K.X) :
    D₀.map (lift K (desc D)).hom = D := by
  rw [← map_comp, unit_lift, univ_map_desc]

variable {K : ChosenKan.{0}} {a b c d e : K.toNKan.Obj}

/-- **The natural inner-right pentagon 3-cell on arbitrary paths.** For every `K` and all native
paths `p, q, r, s` of `K`, a `Path3` from `pentagonInnerRightFrontPath2 p q r s` to
`reflPath2 (compPath q (compPath r s))`, with all four faces the chosen recipes of `K`. -/
noncomputable def filler (p : K.toNKan.PathSpace a b) (q : K.toNKan.PathSpace b c)
    (r : K.toNKan.PathSpace c d) (s : K.toNKan.PathSpace d e) :
    K.toNKan.Path3 (K.toNKan.pentagonInnerRightFrontPath2 p q r s)
      (K.toNKan.reflPath2 (K.toNKan.compPath q (K.toNKan.compPath r s))) :=
  have h := D₀_map_lift (ofNative p q r s)
  (ChosenKan.liftN K (desc (ofNative p q r s))).pentagonPath3Of
    (np D₀) (nq D₀) (nr D₀) (ns D₀) p q r s
    (by
      change d = (lift K _).hom.app _ ((free shape).X.δ 0 D₀.r)
      rw [app_δ]
      change d = K.X.δ 0 (D₀.map (lift K _).hom).r
      rw [h]
      exact r.target.symm.trans (MixedData.nface_one _ 0 (by omega)))
    (by
      change e = (lift K _).hom.app _ ((free shape).X.δ 0 D₀.s)
      rw [app_δ]
      change e = K.X.δ 0 (D₀.map (lift K _).hom).s
      rw [h]
      exact s.target.symm.trans (MixedData.nface_one _ 0 (by omega)))
    (congrArg PathData.p h).symm (congrArg PathData.q h).symm
    (congrArg PathData.r h).symm (congrArg PathData.s h).symm
    T₀

lemma filler_simplex (p : K.toNKan.PathSpace a b) (q : K.toNKan.PathSpace b c)
    (r : K.toNKan.PathSpace c d) (s : K.toNKan.PathSpace d e) :
    (filler p q r s).simplex = (lift K (desc (ofNative p q r s))).hom.app _ T₀.simplex := rfl

/-- **Strict naturality in the data.** -/
theorem filler_strict {L : ChosenKan.{0}} (g : K ⟶ L) (p : K.toNKan.PathSpace a b)
    (q : K.toNKan.PathSpace b c) (r : K.toNKan.PathSpace c d) (s : K.toNKan.PathSpace d e) :
    g.hom.app _ (filler p q r s).simplex =
      (filler ((ChosenKan.Hom.toN g).path p) ((ChosenKan.Hom.toN g).path q)
        ((ChosenKan.Hom.toN g).path r) ((ChosenKan.Hom.toN g).path s)).simplex := by
  rw [filler_simplex, filler_simplex]
  have : ofNative ((ChosenKan.Hom.toN g).path p) ((ChosenKan.Hom.toN g).path q)
      ((ChosenKan.Hom.toN g).path r) ((ChosenKan.Hom.toN g).path s) =
        (ofNative p q r s).map g.hom := rfl
  rw [this, ← desc_comp, ← lift_comp_strict]
  rfl

end PathData


end NaturalCoherence
