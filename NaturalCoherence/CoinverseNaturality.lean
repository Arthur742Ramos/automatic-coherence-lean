import NaturalCoherence.FixedPentagonNaturality
import NaturalCoherence.UnitalStructural

/-!
# Strict naturality of the coinverse and inverse recipes

The native interface has two outer-horn inverses of a path `p : a ⟶ b`:

* `invPath p` (fill of `Λ²₀`, face `d₀`), with `rightInverseTriangle` and `rightInversePath2`;
  their naturality is in `Recipes.lean` (`invPath_map`, `rightInversePath2_map`).
* `coinvPath p` (fill of `Λ²₂`, face `d₂`), with `leftInverseTriangleCandidate`,
  `leftInverseCandidatePath2`, the comparison `coinvToInvPath2 : coinv p ⇒ inv p` and the left
  contraction `leftInversePath2 : inv p · p ⇒ refl b`.

This file proves that every simplicial map of chosen Kan complexes preserving the chosen fillers
(`NKan.Hom`) carries each of the second group of recipes to the same recipe on the image data,
on the nose: `coinvSimplex_map`, `coinvPath_map`, `leftInverseTriangleCandidate_map`,
`leftInverseCandidatePath2_map`, `coinvToInvPath2_map`, `leftInversePath2_map`.
`coinvToInvPath2` and `leftInversePath2` are built from unitors, associators, whiskerings and
vertical composites; these are discharged by `map_tac`, extended here with the unitor and
coinverse lemmas.

The canonical forms (`*_mapPath`) take the image data to be `F.path p`.
-/

namespace NaturalCoherence

open HigherLambdaModel.Lambda ExtensionalKan

namespace NKan

namespace Hom

variable {K L : NKan} (F : Hom K L)

section Coinverse

variable {a b : K.Obj} {a' b' : L.Obj}

lemma coinvSimplex_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    L.coinvSimplex p' = F.map 2 (K.coinvSimplex p) := by
  unfold KanComplex.coinvSimplex
  rw [F.map_fill]
  congr 1
  apply horn_ext
  intro i hi
  simp only [hornMap, KanComplex.coinvHorn]
  split_ifs
  · exact hp
  · exact F.reflPath_map b b' hb

lemma coinvPath_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.coinvPath p').simplex = F.map 1 (K.coinvPath p).simplex := by
  change L.face 1 2 (L.coinvSimplex p') = F.map 1 (K.face 1 2 (K.coinvSimplex p))
  rw [F.map_face 1 2 _ (by omega), F.coinvSimplex_map p p' hb hp]

lemma leftInverseTriangleCandidate_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.leftInverseTriangleCandidate p').simplex =
      F.map 2 (K.leftInverseTriangleCandidate p).simplex :=
  F.coinvSimplex_map p p' hb hp

lemma leftInverseCandidatePath2_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.leftInverseCandidatePath2 p').simplex =
      F.map 2 (K.leftInverseCandidatePath2 p).simplex :=
  F.symmPath2_map _ _ hb (F.reflPath_map b b' hb)
    (F.trianglePath2_map _ _ _ _ hp
      (F.leftInverseTriangleCandidate_map p p' hb hp)
      (F.compTriangle_map _ _ _ _ (F.coinvPath_map p p' hb hp) hp))

end Coinverse

set_option hygiene false in
macro_rules
  | `(tactic| map_tac) => `(tactic| first
    | ((with_reducible apply F.leftUnitorPath2_map) <;> map_tac)
    | ((with_reducible apply F.rightUnitorPath2_map) <;> map_tac)
    | ((with_reducible apply F.invPath_map) <;> map_tac)
    | ((with_reducible apply F.rightInversePath2_map) <;> map_tac)
    | ((with_reducible apply F.coinvPath_map) <;> map_tac)
    | ((with_reducible apply F.leftInverseCandidatePath2_map) <;> map_tac))

section Coinverse

variable {a b : K.Obj} {a' b' : L.Obj}

lemma coinvToInvPath2_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.coinvToInvPath2 p').simplex = F.map 2 (K.coinvToInvPath2 p).simplex := by
  dsimp only [KanComplex.coinvToInvPath2]
  map_tac

lemma leftInversePath2_map (p : K.PathSpace a b) (p' : L.PathSpace a' b')
    (ha : a' = F.map 0 a) (hb : b' = F.map 0 b) (hp : p'.simplex = F.map 1 p.simplex) :
    (L.leftInversePath2 p').simplex = F.map 2 (K.leftInversePath2 p).simplex := by
  dsimp only [KanComplex.leftInversePath2]
  have h := F.coinvToInvPath2_map p p' ha hb hp
  map_tac

/-! ### Canonical image data -/

variable (p : K.PathSpace a b)

theorem invPath_mapPath :
    (L.invPath (F.path p)).simplex = F.map 1 (K.invPath p).simplex :=
  F.invPath_map p _ rfl rfl

theorem coinvPath_mapPath :
    (L.coinvPath (F.path p)).simplex = F.map 1 (K.coinvPath p).simplex :=
  F.coinvPath_map p _ rfl rfl

theorem rightInversePath2_mapPath :
    (L.rightInversePath2 (F.path p)).simplex = F.map 2 (K.rightInversePath2 p).simplex :=
  F.rightInversePath2_map p _ rfl rfl

theorem leftInverseCandidatePath2_mapPath :
    (L.leftInverseCandidatePath2 (F.path p)).simplex =
      F.map 2 (K.leftInverseCandidatePath2 p).simplex :=
  F.leftInverseCandidatePath2_map p _ rfl rfl

theorem coinvToInvPath2_mapPath :
    (L.coinvToInvPath2 (F.path p)).simplex = F.map 2 (K.coinvToInvPath2 p).simplex :=
  F.coinvToInvPath2_map p _ rfl rfl rfl

theorem leftInversePath2_mapPath :
    (L.leftInversePath2 (F.path p)).simplex = F.map 2 (K.leftInversePath2 p).simplex :=
  F.leftInversePath2_map p _ rfl rfl rfl

end Coinverse

end Hom

end NKan

end NaturalCoherence
