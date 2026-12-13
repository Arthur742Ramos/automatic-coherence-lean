import NaturalCoherence.FixedShellsLast

/-!
# Strict naturality of the explicit native pentagon witness

`FixedPentagon.lean` replaced the chosen reflexive back tetrahedron of
`KanComplex.pentagonWitness_native` by an explicit one and proved that the resulting back
contraction is strictly natural under choice-preserving maps (`NKan.Hom`). This file carries the
naturality through the remaining route `pentagonPath3OfBackComparisonReflPath3` and through the
front-refl adapter `FixedRecipe.frontOfPentagon`:

* `NKan.Hom.pentagonWitnessExplicit_map`: `F` carries the explicit pentagon witness of
  `p, q, r, s` to the explicit pentagon witness of `F p, F q, F r, F s`, as an equation of
  `3`-simplices.
* `NKan.Hom.frontSeedFS2Explicit_map`: the same for the front-refl seed.
* `NKan.Hom.pentagonPath3OfBackComparisonReflPath3_map`,
  `NKan.Hom.pentagonInnerRightFrontReflPath3OfPentagonPath3_map`: the two adapters themselves are
  strictly natural for arbitrary inputs whose simplices correspond.

Along the way: map lemmas for the generic tetrahedron operations (`tetrahedronReplaceFace1`,
`tetrahedronComparisonTetrahedron`, `tetrahedronFace0Path3`, `tetrahedronFace2Path3`,
`tetrahedronFace3Path3`, `transFillerTetrahedron`, `whiskerLeftTetrahedron`,
`whiskerRightTetrahedron`, `associatorTetrahedron`) at arbitrary corresponding data, and for every
pentagon-specific tetrahedron of the route at the transported data `F.path p, …`.

The side conditions "the simplex on the `L` side is the image of the one on the `K` side" are
discharged by `map_tac`, a recursive tactic that only applies the proved `_map` lemmas.
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

namespace NKan

namespace Hom

variable {K L : NKan} (F : Hom K L)

lemma path_simplex {a b : K.Obj} (p : K.PathSpace a b) : (F.path p).simplex = F.map 1 p.simplex :=
  rfl

lemma obj_eq (a : K.Obj) : F.obj a = F.map 0 a := rfl

set_option hygiene false in
/-- Discharge `L`-simplex = `F.map` of `K`-simplex goals using only proved map lemmas. -/
syntax "map_tac" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | assumption
    | exact F.path_simplex _
    | exact F.obj_eq _
    | with_reducible rfl
    | ((with_reducible apply F.compPath_map) <;> map_tac)
    | ((with_reducible apply F.compTriangle_map) <;> map_tac)
    | ((with_reducible apply F.reflPath_map) <;> map_tac)
    | ((with_reducible apply F.reflPath2_map) <;> map_tac)
    | ((with_reducible apply F.reflPath3_map) <;> map_tac)
    | ((with_reducible apply F.symmPath2_map) <;> map_tac)
    | ((with_reducible apply F.sourceDegenerateTriangle_map) <;> map_tac)
    | ((with_reducible apply F.assocTriangle_map) <;> map_tac)
    | ((with_reducible apply F.associatorPath2_map) <;> map_tac)
    | ((with_reducible apply F.whiskerRightTriangle_map) <;> map_tac)
    | ((with_reducible apply F.whiskerRightPath2_map) <;> map_tac)
    | ((with_reducible apply F.whiskerLeftPath2_map) <;> map_tac)
    | ((with_reducible apply F.transPath2_map) <;> map_tac)
    | ((with_reducible apply F.whiskerLeftCompTriangle_map) <;> map_tac)
    | ((with_reducible apply F.pentagonRightBackTriangle_map) <;> map_tac)
    | ((with_reducible apply F.pentagonInnerBackTriangle_map) <;> map_tac)
    | ((with_reducible apply F.trianglePath2_map) <;> map_tac)
    | ((with_reducible apply F.triangleComparisonTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.reflTriangleTetrahedron_map) <;> map_tac))

/-! ### Generic tetrahedron operations -/

section Generic

variable {a b c : K.Obj} {a' b' c' : L.Obj}

lemma transFillerTetrahedron_map {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r)
    {p' q' r' : L.PathSpace a' b'} (α' : L.Path2 p' q') (β' : L.Path2 q' r')
    (hb : b' = F.map 0 b) (hα : α'.simplex = F.map 2 α.simplex)
    (hβ : β'.simplex = F.map 2 β.simplex) :
    (L.transFillerTetrahedron α' β').simplex = F.map 3 (K.transFillerTetrahedron α β).simplex := by
  dsimp only [KanComplex.transFillerTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath2_map _ _ (F.reflPath_map b b' hb)
  · exact hβ
  · exact hα

lemma whiskerLeftTetrahedron_map (r : K.PathSpace c a) {p q : K.PathSpace a b} (α : K.Path2 p q)
    (r' : L.PathSpace c' a') {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q')
    (hr : r'.simplex = F.map 1 r.simplex) (hp : p'.simplex = F.map 1 p.simplex)
    (hq : q'.simplex = F.map 1 q.simplex) (hα : α'.simplex = F.map 2 α.simplex) :
    (L.whiskerLeftTetrahedron r' α').simplex = F.map 3 (K.whiskerLeftTetrahedron r α).simplex :=
  F.whiskerLeftSimplex_map r α r' α' hr hp hq hα

lemma tetrahedronReplaceFace1_map
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (Κ : K.Path3 α β) (ω : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3)
    {p01' : L.PathSpace a' b'} {p12' p13' : L.PathSpace b' c'} {p02' p03' : L.PathSpace a' c'}
    {γ' : L.Path2 p12' p13'} {α' β' : L.Path2 p02' p03'}
    {τ2' : L.Triangle p01' p03' p13'} {τ3' : L.Triangle p01' p02' p12'}
    (Κ' : L.Path3 α' β') (ω' : L.Tetrahedron γ'.toTriangle α'.toTriangle τ2' τ3')
    (hγ : γ'.simplex = F.map 2 γ.simplex) (hτ3 : τ3'.simplex = F.map 2 τ3.simplex)
    (hΚ : Κ'.simplex = F.map 3 Κ.simplex) (hω : ω'.simplex = F.map 3 ω.simplex) :
    (L.tetrahedronReplaceFace1 Κ' ω').simplex = F.map 3 (K.tetrahedronReplaceFace1 Κ ω).simplex := by
  dsimp only [KanComplex.tetrahedronReplaceFace1]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath3_map _ _ hγ
  · exact hΚ
  · exact hω
  · exact F.reflTriangleTetrahedron_map _ _ hτ3

lemma tetrahedronComparisonTetrahedron_map
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p021 p022 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α : K.Path2 p021 p03} {β : K.Path2 p022 p03}
    {δ : K.Path2 p021 p022} {τ2 : K.Triangle p01 p03 p13}
    {τ31 : K.Triangle p01 p021 p12} {τ32 : K.Triangle p01 p022 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ31)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ32)
    (κ : K.Tetrahedron (K.reflPath2 p12).toTriangle δ.toTriangle τ32 τ31)
    {p01' : L.PathSpace a' b'} {p12' p13' : L.PathSpace b' c'}
    {p021' p022' p03' : L.PathSpace a' c'}
    {γ' : L.Path2 p12' p13'} {α' : L.Path2 p021' p03'} {β' : L.Path2 p022' p03'}
    {δ' : L.Path2 p021' p022'} {τ2' : L.Triangle p01' p03' p13'}
    {τ31' : L.Triangle p01' p021' p12'} {τ32' : L.Triangle p01' p022' p12'}
    (ω₁' : L.Tetrahedron γ'.toTriangle α'.toTriangle τ2' τ31')
    (ω₂' : L.Tetrahedron γ'.toTriangle β'.toTriangle τ2' τ32')
    (κ' : L.Tetrahedron (L.reflPath2 p12').toTriangle δ'.toTriangle τ32' τ31')
    (hγ : γ'.simplex = F.map 2 γ.simplex) (h₁ : ω₁'.simplex = F.map 3 ω₁.simplex)
    (h₂ : ω₂'.simplex = F.map 3 ω₂.simplex) (hκ : κ'.simplex = F.map 3 κ.simplex) :
    (L.tetrahedronComparisonTetrahedron ω₁' ω₂' κ').simplex =
      F.map 3 (K.tetrahedronComparisonTetrahedron ω₁ ω₂ κ).simplex := by
  dsimp only [KanComplex.tetrahedronComparisonTetrahedron, KanComplex.tetrahedronComparisonSimplex]
  rw [F.map_face 3 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.tetrahedronComparisonHorn]
  split_ifs
  · exact F.reflPath3_map _ _ hγ
  · exact h₂
  · exact h₁
  · exact hκ

lemma tetrahedronFace0Path3_map
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ₁ γ₂ : K.Path2 p12 p13} {α : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ₁.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ₂.toTriangle α.toTriangle τ2 τ3)
    {p01' : L.PathSpace a' b'} {p12' p13' : L.PathSpace b' c'} {p02' p03' : L.PathSpace a' c'}
    {γ₁' γ₂' : L.Path2 p12' p13'} {α' : L.Path2 p02' p03'}
    {τ2' : L.Triangle p01' p03' p13'} {τ3' : L.Triangle p01' p02' p12'}
    (ω₁' : L.Tetrahedron γ₁'.toTriangle α'.toTriangle τ2' τ3')
    (ω₂' : L.Tetrahedron γ₂'.toTriangle α'.toTriangle τ2' τ3')
    (hα : α'.simplex = F.map 2 α.simplex) (hτ3 : τ3'.simplex = F.map 2 τ3.simplex)
    (h₁ : ω₁'.simplex = F.map 3 ω₁.simplex) (h₂ : ω₂'.simplex = F.map 3 ω₂.simplex) :
    (L.tetrahedronFace0Path3 ω₁' ω₂').simplex = F.map 3 (K.tetrahedronFace0Path3 ω₁ ω₂).simplex := by
  dsimp only [KanComplex.tetrahedronFace0Path3]
  rw [F.map_face 3 0 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath3_map _ _ hα
  · exact h₂
  · exact h₁
  · exact F.reflTriangleTetrahedron_map _ _ hτ3

lemma tetrahedronFace2Path3_map {p q r : K.PathSpace a b} {θ : K.Path2 q r}
    {η₁ η₂ : K.Path2 p q} {μ₁ μ₂ : K.Path2 p r} (κ : K.Path3 η₁ η₂)
    (ω₁ : K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle θ.toTriangle μ₁.toTriangle
      η₁.toTriangle)
    (ω₂ : K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle θ.toTriangle μ₂.toTriangle
      η₂.toTriangle)
    {p' q' r' : L.PathSpace a' b'} {θ' : L.Path2 q' r'}
    {η₁' η₂' : L.Path2 p' q'} {μ₁' μ₂' : L.Path2 p' r'} (κ' : L.Path3 η₁' η₂')
    (ω₁' : L.Tetrahedron (L.reflPath2 (L.reflPath b')).toTriangle θ'.toTriangle μ₁'.toTriangle
      η₁'.toTriangle)
    (ω₂' : L.Tetrahedron (L.reflPath2 (L.reflPath b')).toTriangle θ'.toTriangle μ₂'.toTriangle
      η₂'.toTriangle)
    (hb : b' = F.map 0 b) (hκ : κ'.simplex = F.map 3 κ.simplex)
    (h₁ : ω₁'.simplex = F.map 3 ω₁.simplex) (h₂ : ω₂'.simplex = F.map 3 ω₂.simplex) :
    (L.tetrahedronFace2Path3 κ' ω₁' ω₂').simplex =
      F.map 3 (K.tetrahedronFace2Path3 κ ω₁ ω₂).simplex := by
  dsimp only [KanComplex.tetrahedronFace2Path3]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath3_map _ _ (F.reflPath2_map _ _ (F.reflPath_map b b' hb))
  · exact h₂
  · exact h₁
  · exact hκ

lemma tetrahedronFace3Path3_map {p q r : K.PathSpace a b} {θ : K.Path2 q r}
    {η₁ η₂ : K.Path2 p q} {μ₁ μ₂ : K.Path2 p r} (κ : K.Path3 μ₁ μ₂)
    (ω₁ : K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle θ.toTriangle μ₁.toTriangle
      η₁.toTriangle)
    (ω₂ : K.Tetrahedron (K.reflPath2 (K.reflPath b)).toTriangle θ.toTriangle μ₂.toTriangle
      η₂.toTriangle)
    {p' q' r' : L.PathSpace a' b'} {θ' : L.Path2 q' r'}
    {η₁' η₂' : L.Path2 p' q'} {μ₁' μ₂' : L.Path2 p' r'} (κ' : L.Path3 μ₁' μ₂')
    (ω₁' : L.Tetrahedron (L.reflPath2 (L.reflPath b')).toTriangle θ'.toTriangle μ₁'.toTriangle
      η₁'.toTriangle)
    (ω₂' : L.Tetrahedron (L.reflPath2 (L.reflPath b')).toTriangle θ'.toTriangle μ₂'.toTriangle
      η₂'.toTriangle)
    (hb : b' = F.map 0 b) (hκ : κ'.simplex = F.map 3 κ.simplex)
    (h₁ : ω₁'.simplex = F.map 3 ω₁.simplex) (h₂ : ω₂'.simplex = F.map 3 ω₂.simplex) :
    (L.tetrahedronFace3Path3 κ' ω₁' ω₂').simplex =
      F.map 3 (K.tetrahedronFace3Path3 κ ω₁ ω₂).simplex := by
  dsimp only [KanComplex.tetrahedronFace3Path3]
  rw [F.map_face 3 4 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs
  · exact F.reflPath3_map _ _ (F.reflPath2_map _ _ (F.reflPath_map b b' hb))
  · exact h₂
  · exact h₁
  · exact hκ

end Generic

/-! ### Projection lemmas and further generic tetrahedra -/

@[simp] lemma path2_toTriangle_simplex {M : KanComplex} {a b : M.Obj} {p q : M.PathSpace a b}
    (α : M.Path2 p q) : α.toTriangle.simplex = α.simplex := rfl

@[simp] lemma path3_toTetrahedron_simplex {M : KanComplex} {a b : M.Obj}
    {p q : M.PathSpace a b} {α β : M.Path2 p q} (η : M.Path3 α β) :
    η.toTetrahedron.simplex = η.simplex := rfl

section Generic2

variable {a b c d : K.Obj} {a' b' c' d' : L.Obj}

lemma associatorTetrahedron_map (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (p' : L.PathSpace a' b') (q' : L.PathSpace b' c')
    (r' : L.PathSpace c' d') (hp : p'.simplex = F.map 1 p.simplex)
    (hq : q'.simplex = F.map 1 q.simplex) (hr : r'.simplex = F.map 1 r.simplex) :
    (L.associatorTetrahedron p' q' r').simplex =
      F.map 3 (K.associatorTetrahedron p q r).simplex :=
  F.triangleComparisonTetrahedron_map _ _ _ _ (F.compPath_map _ _ _ _ hq hr)
    (F.assocTriangle_map _ _ _ _ _ _ hp hq hr)
    (F.compTriangle_map _ _ _ _ hp (F.compPath_map _ _ _ _ hq hr))

lemma whiskerRightTetrahedron_map {p q : K.PathSpace a b} (α : K.Path2 p q)
    (r : K.PathSpace b c) {p' q' : L.PathSpace a' b'} (α' : L.Path2 p' q')
    (r' : L.PathSpace b' c') (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex)
    (hq : q'.simplex = F.map 1 q.simplex)
    (hα : α'.simplex = F.map 2 α.simplex) (hr : r'.simplex = F.map 1 r.simplex) :
    (L.whiskerRightTetrahedron α' r').simplex =
      F.map 3 (K.whiskerRightTetrahedron α r).simplex :=
  F.triangleComparisonTetrahedron_map _ _ _ _ hr
    (F.whiskerRightTriangle_map _ _ _ _ hb hp hα hr) (F.compTriangle_map _ _ _ _ hq hr)

end Generic2

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.associatorTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.whiskerRightTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.assocTriangleFillerTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.transFillerTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.whiskerLeftTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.tetrahedronReplaceFace1_map) <;> map_tac)
    | ((with_reducible apply F.tetrahedronComparisonTetrahedron_map) <;> map_tac)
    | ((with_reducible apply F.tetrahedronFace0Path3_map) <;> map_tac)
    | ((with_reducible apply F.tetrahedronFace2Path3_map) <;> map_tac)
    | ((with_reducible apply F.tetrahedronFace3Path3_map) <;> map_tac)
    | ((with_reducible apply F.tetrahedronPath3_map) <;> map_tac)
    | ((with_reducible apply F.symmPath3_map) <;> map_tac)
    | ((with_reducible apply F.transPath3_map) <;> map_tac)
    | (simp only [path2_toTriangle_simplex, path3_toTetrahedron_simplex]; map_tac))

/-! ### Pentagon-specific tetrahedra at the transported data -/

section Pentagon

variable {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d)
  (s : K.PathSpace d e)

lemma whiskerLeftCompTriangleFillerTetrahedron_map :
    (L.whiskerLeftCompTriangleFillerTetrahedron (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.whiskerLeftCompTriangleFillerTetrahedron q r s).simplex := by
  dsimp only [KanComplex.whiskerLeftCompTriangleFillerTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.whiskerLeftCompHorn]
  split_ifs <;> map_tac

lemma pentagonRightBackFillerTetrahedron_map :
    (L.pentagonRightBackFillerTetrahedron (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonRightBackFillerTetrahedron p q r s).simplex := by
  dsimp only [KanComplex.pentagonRightBackFillerTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonRightBackHorn]
  split_ifs <;> map_tac

lemma pentagonInnerBackFillerTetrahedron_map :
    (L.pentagonInnerBackFillerTetrahedron (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonInnerBackFillerTetrahedron p q r s).simplex := by
  dsimp only [KanComplex.pentagonInnerBackFillerTetrahedron]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonInnerBackHorn]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | with_reducible exact F.whiskerLeftCompTriangleFillerTetrahedron_map _ _ _
    | with_reducible exact F.pentagonRightBackFillerTetrahedron_map _ _ _ _
    | with_reducible exact F.pentagonInnerBackFillerTetrahedron_map _ _ _ _)

lemma pentagonBackComparisonTetrahedron_map :
    (L.pentagonBackComparisonTetrahedron (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonBackComparisonTetrahedron p q r s).simplex := by
  dsimp only [KanComplex.pentagonBackComparisonTetrahedron]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

lemma pentagonFrontComparisonTetrahedron_map :
    (L.pentagonFrontComparisonTetrahedron (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonFrontComparisonTetrahedron q r s).simplex := by
  dsimp only [KanComplex.pentagonFrontComparisonTetrahedron]
  rw [F.map_face 3 1 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

lemma pentagonFrontBridgeTetrahedron_map :
    (L.pentagonFrontBridgeTetrahedron (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonFrontBridgeTetrahedron q r s).simplex := by
  unfold KanComplex.pentagonFrontBridgeTetrahedron
  map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | with_reducible exact F.pentagonBackComparisonTetrahedron_map _ _ _ _
    | with_reducible exact F.pentagonFrontComparisonTetrahedron_map _ _ _
    | with_reducible exact F.pentagonFrontBridgeTetrahedron_map _ _ _)

lemma pentagonStep1BoundaryCoreTetrahedron_map :
    (L.pentagonStep1BoundaryCoreTetrahedron (F.path p) (F.path q) (F.path r)
      (F.path s)).simplex =
      F.map 3 (K.pentagonStep1BoundaryCoreTetrahedron p q r s).simplex := by
  dsimp only [KanComplex.pentagonStep1BoundaryCoreTetrahedron]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| with_reducible exact F.pentagonStep1BoundaryCoreTetrahedron_map _ _ _ _)

lemma pentagonStep12BoundaryCoreTetrahedron_map :
    (L.pentagonStep12BoundaryCoreTetrahedron (F.path p) (F.path q) (F.path r)
      (F.path s)).simplex =
      F.map 3 (K.pentagonStep12BoundaryCoreTetrahedron p q r s).simplex := by
  dsimp only [KanComplex.pentagonStep12BoundaryCoreTetrahedron]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| with_reducible exact F.pentagonStep12BoundaryCoreTetrahedron_map _ _ _ _)

lemma pentagonStep123BoundaryCoreTetrahedron_map :
    (L.pentagonStep123BoundaryCoreTetrahedron (F.path p) (F.path q) (F.path r)
      (F.path s)).simplex =
      F.map 3 (K.pentagonStep123BoundaryCoreTetrahedron p q r s).simplex := by
  dsimp only [KanComplex.pentagonStep123BoundaryCoreTetrahedron]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

lemma pentagonRightBoundaryCoreTetrahedron_map :
    (L.pentagonRightBoundaryCoreTetrahedron (F.path p) (F.path q) (F.path r)
      (F.path s)).simplex =
      F.map 3 (K.pentagonRightBoundaryCoreTetrahedron p q r s).simplex := by
  dsimp only [KanComplex.pentagonRightBoundaryCoreTetrahedron]
  rw [F.map_face 3 3 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

lemma pentagonRHSRawSimplex_map :
    L.pentagonRHSRawSimplex (F.path p) (F.path q) (F.path r) (F.path s) =
      F.map 3 (K.pentagonRHSRawSimplex p q r s) := by
  dsimp only [KanComplex.pentagonRHSRawSimplex]
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.pentagonRHSRawHorn]
  split_ifs <;> map_tac

lemma pentagonRHSRawPath2_map :
    (L.pentagonRHSRawPath2 (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 2 (K.pentagonRHSRawPath2 p q r s).simplex := by
  dsimp only [KanComplex.pentagonRHSRawPath2]
  rw [F.map_face 2 1 _ (by omega), F.pentagonRHSRawSimplex_map]

lemma pentagonRHSRawTetrahedron_map :
    (L.pentagonRHSRawTetrahedron (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonRHSRawTetrahedron p q r s).simplex :=
  F.pentagonRHSRawSimplex_map p q r s

lemma pentagonInnerRightReflCandidateTetrahedron_map :
    (L.pentagonInnerRightReflCandidateTetrahedron (F.path p) (F.path q) (F.path r)
      (F.path s)).simplex =
      F.map 3 (K.pentagonInnerRightReflCandidateTetrahedron p q r s).simplex :=
  F.pentagonInnerRightReflSimplex_map p q r s _ _ _ _ rfl rfl rfl rfl rfl

lemma pentagonInnerBackComparisonTetrahedron_mapPath :
    (L.pentagonInnerBackComparisonTetrahedron (F.path p) (F.path q) (F.path r)
      (F.path s)).simplex =
      F.map 3 (K.pentagonInnerBackComparisonTetrahedron p q r s).simplex :=
  F.pentagonInnerBackComparisonTetrahedron_map p q r s _ _ _ _ rfl rfl rfl rfl rfl

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | with_reducible exact F.pentagonStep123BoundaryCoreTetrahedron_map _ _ _ _
    | with_reducible exact F.pentagonRightBoundaryCoreTetrahedron_map _ _ _ _
    | with_reducible exact F.pentagonRHSRawPath2_map _ _ _ _
    | with_reducible exact F.pentagonRHSRawTetrahedron_map _ _ _ _
    | with_reducible exact F.pentagonInnerRightReflCandidateTetrahedron_map _ _ _ _
    | with_reducible exact F.pentagonInnerBackComparisonTetrahedron_mapPath _ _ _ _)

lemma pentagonRawBigComparisonTetrahedron_map :
    (L.pentagonRawBigComparisonTetrahedron (F.path p) (F.path q) (F.path r)
      (F.path s)).simplex =
      F.map 3 (K.pentagonRawBigComparisonTetrahedron p q r s).simplex := by
  unfold KanComplex.pentagonRawBigComparisonTetrahedron
  map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| with_reducible exact F.pentagonRawBigComparisonTetrahedron_map _ _ _ _)

lemma pentagonRawLeftComparisonPath3_map :
    (L.pentagonRawLeftComparisonPath3 (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonRawLeftComparisonPath3 p q r s).simplex := by
  unfold KanComplex.pentagonRawLeftComparisonPath3
  map_tac

lemma pentagonRawAlternativePath3_map :
    (L.pentagonRawAlternativePath3 (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (K.pentagonRawAlternativePath3 p q r s).simplex := by
  unfold KanComplex.pentagonRawAlternativePath3
  apply F.symmPath3_map <;> first | exact F.pentagonRawLeftComparisonPath3_map _ _ _ _ | map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.pentagonRawLeftComparisonPath3_map) <;> map_tac)
    | ((with_reducible apply F.pentagonRawAlternativePath3_map) <;> map_tac))

variable {p q r s}

/-- The back-contraction input type of the pentagon adapters, at `K`. -/
abbrev BackContract (K : NKan) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :=
  K.Path3
    (K.trianglePath2 (K.pentagonInnerBackTriangle p q r s) (K.pentagonRightBackTriangle p q r s))
    (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))

/-- The pentagon 3-cell type, at `K`. -/
abbrev PentagonCell (K : NKan) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :=
  K.Path3
    (K.transPath2 (K.associatorPath2 (K.compPath p q) r s)
      (K.associatorPath2 p q (K.compPath r s)))
    (K.transPath2
      (K.transPath2 (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
        (K.associatorPath2 p (K.compPath q r) s))
      (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))

lemma pentagonBackNormalizationTetrahedronFromBackContract_map
    (β : BackContract K p q r s) (β' : BackContract L (F.path p) (F.path q) (F.path r) (F.path s))
    (hβ : β'.simplex = F.map 3 β.simplex) :
    (L.pentagonBackNormalizationTetrahedronFromBackContract _ _ _ _ β').simplex =
      F.map 3 (K.pentagonBackNormalizationTetrahedronFromBackContract p q r s β).simplex := by
  unfold KanComplex.pentagonBackNormalizationTetrahedronFromBackContract
  map_tac

lemma pentagonBoundaryTetrahedronFromMiddleComparison_map
    (μ : K.Tetrahedron
        (K.reflPath2 (K.reflPath e)).toTriangle
        (K.transPath2
          (K.transPath2
            (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
            (K.associatorPath2 p (K.compPath q r) s))
          (K.whiskerLeftPath2 p (K.associatorPath2 q r s))).toTriangle
        (K.transPath2
          (K.transPath2
            (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
            (K.associatorPath2 p (K.compPath q r) s))
          (K.whiskerLeftPath2 p (K.associatorPath2 q r s))).toTriangle
        (K.trianglePath2
          (K.pentagonInnerBackTriangle p q r s)
          (K.pentagonRightBackTriangle p q r s)).toTriangle)
    (μ' : L.Tetrahedron
        (L.reflPath2 (L.reflPath (F.obj e))).toTriangle
        (L.transPath2
          (L.transPath2
            (L.whiskerRightPath2 (L.associatorPath2 (F.path p) (F.path q) (F.path r)) (F.path s))
            (L.associatorPath2 (F.path p) (L.compPath (F.path q) (F.path r)) (F.path s)))
          (L.whiskerLeftPath2 (F.path p)
            (L.associatorPath2 (F.path q) (F.path r) (F.path s)))).toTriangle
        (L.transPath2
          (L.transPath2
            (L.whiskerRightPath2 (L.associatorPath2 (F.path p) (F.path q) (F.path r)) (F.path s))
            (L.associatorPath2 (F.path p) (L.compPath (F.path q) (F.path r)) (F.path s)))
          (L.whiskerLeftPath2 (F.path p)
            (L.associatorPath2 (F.path q) (F.path r) (F.path s)))).toTriangle
        (L.trianglePath2
          (L.pentagonInnerBackTriangle (F.path p) (F.path q) (F.path r) (F.path s))
          (L.pentagonRightBackTriangle (F.path p) (F.path q) (F.path r) (F.path s))).toTriangle)
    (hμ : μ'.simplex = F.map 3 μ.simplex) :
    (L.pentagonBoundaryTetrahedronFromMiddleComparison _ _ _ _ μ').simplex =
      F.map 3 (K.pentagonBoundaryTetrahedronFromMiddleComparison p q r s μ).simplex := by
  dsimp only [KanComplex.pentagonBoundaryTetrahedronFromMiddleComparison]
  rw [F.map_face 3 2 _ (by omega), F.map_fill]
  congr 2
  apply horn_ext
  intro i hi
  simp only [hornMap]
  split_ifs <;> map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.pentagonBackNormalizationTetrahedronFromBackContract_map) <;> map_tac)
    | ((with_reducible apply F.pentagonBoundaryTetrahedronFromMiddleComparison_map) <;> map_tac))

/-- **Strict naturality of the back-contraction-to-pentagon adapter** for arbitrary inputs
whose simplices correspond. -/
lemma pentagonPath3OfBackComparisonReflPath3_map
    (β : BackContract K p q r s) (β' : BackContract L (F.path p) (F.path q) (F.path r) (F.path s))
    (hβ : β'.simplex = F.map 3 β.simplex) :
    (L.pentagonPath3OfBackComparisonReflPath3 _ _ _ _ β').simplex =
      F.map 3 (K.pentagonPath3OfBackComparisonReflPath3 p q r s β).simplex := by
  dsimp only [KanComplex.pentagonPath3OfBackComparisonReflPath3]
  map_tac

lemma pentagonBackComparisonFromLoopContraction_map
    (β : BackContract K p q r s) (β' : BackContract L (F.path p) (F.path q) (F.path r) (F.path s))
    (hβ : β'.simplex = F.map 3 β.simplex) :
    (L.pentagonBackComparisonFromLoopContraction _ _ _ _ β').simplex =
      F.map 3 (K.pentagonBackComparisonFromLoopContraction p q r s β).simplex := by
  unfold KanComplex.pentagonBackComparisonFromLoopContraction
  map_tac

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.pentagonBackComparisonFromLoopContraction_map) <;> map_tac))

lemma pentagonInnerRightFrontReflPath3OfBackPath3_map
    (β : BackContract K p q r s) (β' : BackContract L (F.path p) (F.path q) (F.path r) (F.path s))
    (hβ : β'.simplex = F.map 3 β.simplex) :
    (L.pentagonInnerRightFrontReflPath3OfBackPath3 _ _ _ _ β').simplex =
      F.map 3 (K.pentagonInnerRightFrontReflPath3OfBackPath3 p q r s β).simplex := by
  unfold KanComplex.pentagonInnerRightFrontReflPath3OfBackPath3
  map_tac

lemma pentagonBackComparisonReflPath3OfPentagonPath3_map
    (π : PentagonCell K p q r s) (π' : PentagonCell L (F.path p) (F.path q) (F.path r) (F.path s))
    (hπ : π'.simplex = F.map 3 π.simplex) :
    (L.pentagonBackComparisonReflPath3OfPentagonPath3 _ _ _ _ π').simplex =
      F.map 3 (K.pentagonBackComparisonReflPath3OfPentagonPath3 p q r s π).simplex := by
  dsimp only [KanComplex.pentagonBackComparisonReflPath3OfPentagonPath3,
    KanComplex.pentagonBackComparisonReflPath3OfMiddlePath3]
  map_tac

/-- **Strict naturality of the pentagon-to-front adapter** for arbitrary inputs whose simplices
correspond. -/
lemma pentagonInnerRightFrontReflPath3OfPentagonPath3_map
    (π : PentagonCell K p q r s) (π' : PentagonCell L (F.path p) (F.path q) (F.path r) (F.path s))
    (hπ : π'.simplex = F.map 3 π.simplex) :
    (L.pentagonInnerRightFrontReflPath3OfPentagonPath3 _ _ _ _ π').simplex =
      F.map 3 (K.pentagonInnerRightFrontReflPath3OfPentagonPath3 p q r s π).simplex := by
  dsimp only [KanComplex.pentagonInnerRightFrontReflPath3OfPentagonPath3]
  exact F.pentagonInnerRightFrontReflPath3OfBackPath3_map _ _
    (F.pentagonBackComparisonReflPath3OfPentagonPath3_map π π' hπ)

variable (p q r s)

/-- **Strict naturality of the explicit native pentagon witness.** -/
theorem pentagonWitnessExplicit_map :
    (pentagonWitnessExplicit L (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (pentagonWitnessExplicit K p q r s).simplex :=
  F.pentagonPath3OfBackComparisonReflPath3_map _ _
    (F.pentagonBackContractExplicit_map p q r s _ _ _ _ rfl rfl rfl rfl rfl)

/-- **Strict naturality of the explicit front-refl seed** obtained from the explicit pentagon
witness through `FixedRecipe.frontOfPentagon`. -/
theorem frontSeedFS2Explicit_map :
    (frontSeedFS2Explicit L (F.path p) (F.path q) (F.path r) (F.path s)).simplex =
      F.map 3 (frontSeedFS2Explicit K p q r s).simplex :=
  F.pentagonInnerRightFrontReflPath3OfPentagonPath3_map _ _ (F.pentagonWitnessExplicit_map p q r s)

end Pentagon

end Hom

end NKan

end NaturalCoherence
