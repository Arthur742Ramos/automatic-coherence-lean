import NaturalCoherence.GNerveProduct
import NaturalCoherence.FixedPentagonNaturality

/-!
# Unitors, gauge invariance and the canonical pentagon in `N(G) × K(A, 2)`

Continuation of `GNerveProduct.lean`, for the native Kan complex `GAKan b` (chosen composition
triangle over `g, h` labelled `b g h`, for an arbitrary `b : G → G → A`).

* **Unitors.** `lab_leftUnitorPath2`, `lab_rightUnitorPath2`: the native unitors carry
  `-b 1 g` and `-b g 1`. `triangle`: the native triangle law (a `Path3` between
  `ρ ▷ q` and `α(p, 1, q) · (p ◁ λ)`) holds for every `b`. `leftUnitor_trivial_iff`,
  `rightUnitor_trivial_iff`: a unitor is joined to the identity `2`-cell iff `b 1 g = 0`
  (resp. `b g 1 = 0`).
* **Rigidity in dimension `≥ 3`.** `GA.eq_of_faces`: a simplex of dimension `≥ 3` is determined
  by all of its faces but one. Hence `path3_simplex_eq` (any two `Path3 α β` are the same
  simplex) and `fill_eq_of_isFiller` (chosen fillers of horns of dimension `≥ 3` are the only
  fillers).
* **The canonical pentagon.** `canonicalPentagon b p q r s` is `pentagonWitnessExplicit`, the
  pentagon `3`-cell *built* by the native recipes from the explicit back contraction (not obtained
  from the label criterion). `canonicalPentagon_eq_path3OfLab`: it is the `3`-simplex given by
  the label criterion.
* **Gauge.** For `c : G → A` with `c 1 = 0` and `c g⁻¹ = -c g`, `gaugeHom c` is a simplicial
  endomorphism of `GA G A` (adding `c g₁₂ - c g₀₂ + c g₀₁` to every label), an isomorphism with
  inverse `gaugeHom (-c)` (`gaugeIso`). With `b' = b + δc` (`gaugeCochain b c`):
  - `gauge_compSimplex`: it carries the chosen composition triangles of `b` to those of `b'`;
    `gauge_fill_inner`: it commutes with the chosen inner `2`-horn fillers;
    `gauge_fill`: it commutes with the chosen fillers of every horn of dimension `≥ 3`.
  - `lab_gaugePath2`: `2`-cell labels are invariant, so `Path3` existence is preserved and
    reflected (`nonempty_path3_gauge_iff`).
  - `coboundary_gaugeCochain`: `δ(b + δc) = δb`. Hence the associator, unitor and pentagon labels
    are gauge invariant, and the gauge carries the native associator, both unitors, both pentagon
    composites and **the canonical pentagon** of `b` to those of `b'`, as equations of simplices
    (`gauge_associatorPath2`, `gauge_leftUnitorPath2`, `gauge_rightUnitorPath2`,
    `gauge_pentagonLong`, `gauge_pentagonShort`, `gauge_canonicalPentagon`).

Not covered: the chosen fillers of outer `2`-horns and of `1`-horns are classical in both models,
and the gauge is not shown to commute with them (in general it does not). The gauge does not
normalize `b`: with `c 1 = 0` the unitor labels `b 1 g`, `b g 1` are invariant.
-/

open CategoryTheory Simplicial SSet HigherLambdaModel.Lambda ExtensionalKan

namespace NaturalCoherence

variable {G : Type} [Group G] {A : Type} [AddCommGroup A]

/-! ### Rigidity of `GA G A` in dimension `≥ 3` -/

/-- Values of the two components away from `j` are read off the face `δ_j`. -/
lemma GA.fst_eq_of_face {k : ℕ} {x y : (GA G A) _⦋k + 1⦌} (j : Fin (k + 2))
    (h : (GA G A).δ j x = (GA G A).δ j y) {p q : Fin (k + 2)} (hp : p ≠ j) (hq : q ≠ j) :
    x.1.1 p q = y.1.1 p q := by
  obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hp
  obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hq
  have := congrArg (fun z : (GA G A) _⦋k⦌ => z.1.1 p' q') h
  simpa only [GA_δ_fst] using this

lemma GA.snd_eq_of_face {k : ℕ} {x y : (GA G A) _⦋k + 1⦌} (j : Fin (k + 2))
    (h : (GA G A).δ j x = (GA G A).δ j y) {p q r : Fin (k + 2)} (hp : p ≠ j) (hq : q ≠ j)
    (hr : r ≠ j) : x.2.1 p q r = y.2.1 p q r := by
  obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hp
  obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hq
  obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
  have := congrArg (fun z : (GA G A) _⦋k⦌ => z.2.1 p' q' r') h
  simpa only [GA_δ_snd] using this

/-- In `Fin (m + 4)` some index avoids any three given ones. -/
lemma exists_fin_avoid {m : ℕ} (a b c : Fin (m + 4)) : ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ c := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin (m + 4))) ⊆ {a, b, c} := by
    intro j _
    by_cases ha : j = a
    · simp [ha]
    by_cases hb : j = b
    · simp [hb]
    simp [h j ha hb]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b, c} : Finset (Fin (m + 4))).card ≤ 3 := Finset.card_le_three
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **Rigidity**: a simplex of dimension `≥ 3` of `N(G) × K(A, 2)` is determined by all of its
faces except possibly one. -/
theorem GA.eq_of_faces {m : ℕ} {x y : (GA G A) _⦋m + 3⦌} (k : Fin (m + 4))
    (h : ∀ j : Fin (m + 4), j ≠ k → (GA G A).δ j x = (GA G A).δ j y) : x = y := by
  refine Prod.ext (Subtype.ext (funext fun p => funext fun q => ?_))
    (Subtype.ext (funext fun p => funext fun q => funext fun r => ?_))
  · obtain ⟨j, hjp, hjq, hjk⟩ := exists_fin_avoid p q k
    exact GA.fst_eq_of_face j (h j hjk) (Ne.symm hjp) (Ne.symm hjq)
  · rw [x.2.cone k p q r, y.2.cone k p q r]
    have key : ∀ u v : Fin (m + 4), x.2.1 k u v = y.2.1 k u v := by
      intro u v
      obtain ⟨j, hjk, hju, hjv⟩ := exists_fin_avoid k u v
      exact GA.snd_eq_of_face j (h j hjk) (Ne.symm hjk) (Ne.symm hju) (Ne.symm hjv)
    rw [key q r, key p r, key p q]

namespace GAKan

variable {b : G → G → A}

/-- Native form of rigidity. -/
theorem eq_of_faces {m : ℕ} {x y : (GAKan b).Simplex (m + 3)} (k : ℕ)
    (h : ∀ j, j ≤ m + 3 → j ≠ k → (GAKan b).face (m + 2) j x = (GAKan b).face (m + 2) j y) :
    x = y := by
  refine GA.eq_of_faces (G := G) (A := A) (x := x) (y := y) ⟨min k (m + 3), by omega⟩ ?_
  intro j hj
  have hjk : (j : ℕ) ≠ k := by
    intro hk
    apply hj
    ext
    simp only
    omega
  have := h j (by omega) hjk
  rwa [face_eq j (by omega), face_eq j (by omega)] at this

/-- **Chosen fillers in dimension `≥ 3` are unique**: any filler of a horn of dimension
`≥ 3` is the chosen one. -/
theorem fill_eq_of_isFiller {m k : ℕ} (Λ : Horn (GAKan b).toSimplicialSet (m + 2) k)
    (σ : (GAKan b).Simplex (m + 3))
    (hσ : ∀ i (_hi : i ≤ m + 3) (hik : i ≠ k), (GAKan b).face (m + 2) i σ = Λ.facet i hik) :
    (GAKan b).fill Λ = σ := by
  refine eq_of_faces k fun j hj hjk => ?_
  rw [(GAKan b).fill_spec Λ hj hjk, hσ j hj hjk]

/-- **Any two `3`-cells with the same boundary are the same simplex.** -/
theorem path3_simplex_eq {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    {α β : (GAKan b).Path2 p q} (κ κ' : (GAKan b).Path3 α β) : κ.simplex = κ'.simplex := by
  refine eq_of_faces (m := 0) 0 fun j hj _ => ?_
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl
  · rw [κ.face1, κ'.face1]
  · rw [κ.face2, κ'.face2]
  · rw [κ.face3, κ'.face3]

/-! ### Unitors and the triangle law -/

/-- **The native left unitor carries `-b 1 g`.** -/
@[simp]
theorem lab_leftUnitorPath2 {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    lab b ((GAKan b).leftUnitorPath2 p).simplex = -b 1 (gv b p.simplex) := by
  change lab b ((GAKan b).face 2 1 ((GAKan b).fill ((GAKan b).leftUnitorHorn p))) = _
  rw [lab_fill_face1]
  simp only [KanComplex.leftUnitorHorn, Nat.reduceEqDiff, ↓reduceDIte, lab_reflPath2,
    lab_sourceDegenerateTriangle, lab_compTriangle, gv_reflPath, zero_add, zero_sub]

/-- **The native right unitor carries `-b g 1`.** -/
@[simp]
theorem lab_rightUnitorPath2 {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    lab b ((GAKan b).rightUnitorPath2 p).simplex = -b (gv b p.simplex) 1 := by
  change lab b ((GAKan b).face 2 1 ((GAKan b).fill ((GAKan b).rightUnitorHorn p))) = _
  rw [lab_fill_face1]
  simp only [KanComplex.rightUnitorHorn, Nat.reduceEqDiff, ↓reduceDIte, lab_reflPath2,
    lab_compTriangle, gv_reflPath, zero_add, zero_sub]

/-- **The triangle law** of the native unitors and associator, for every `b`:
`ρ_p ▷ q` and `α(p, 1, q) · (p ◁ λ_q)` are joined by a native `Path3`. -/
theorem triangle {u v w : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) :
    Nonempty ((GAKan b).Path3
      ((GAKan b).whiskerRightPath2 ((GAKan b).rightUnitorPath2 p) q)
      ((GAKan b).transPath2 ((GAKan b).associatorPath2 p ((GAKan b).reflPath v) q)
        ((GAKan b).whiskerLeftPath2 p ((GAKan b).leftUnitorPath2 q)))) := by
  rw [nonempty_path3_iff]
  simp only [lab_whiskerRightPath2, lab_rightUnitorPath2, lab_transPath2, lab_associatorPath2,
    lab_whiskerLeftPath2, lab_leftUnitorPath2, gv_reflPath, coboundary, mul_one, one_mul]
  abel

/-- The reflexive `2`-cell transported along an equality of paths. -/
noncomputable def eqPath2 {u v : (GAKan b).Obj} {m n : (GAKan b).PathSpace u v} (h : m = n) :
    (GAKan b).Path2 m n :=
  h ▸ (GAKan b).reflPath2 m

@[simp]
lemma lab_eqPath2_def {u v : (GAKan b).Obj} {m n : (GAKan b).PathSpace u v} (h : m = n) :
    lab b (eqPath2 h).simplex = 0 :=
  lab_eqPath2 h

lemma compPath_reflPath_left {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    (GAKan b).compPath ((GAKan b).reflPath u) p = p :=
  path_ext (by rw [gv_compPath, gv_reflPath, one_mul])

lemma compPath_reflPath_right {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    (GAKan b).compPath p ((GAKan b).reflPath v) = p :=
  path_ext (by rw [gv_compPath, gv_reflPath, mul_one])

/-- The left unitor is joined to the identity `2`-cell (transported along
`1 · p = p`) iff `b 1 g = 0`. -/
theorem leftUnitor_trivial_iff {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    Nonempty ((GAKan b).Path3 ((GAKan b).leftUnitorPath2 p)
      (eqPath2 (compPath_reflPath_left p))) ↔
      b 1 (gv b p.simplex) = 0 := by
  rw [nonempty_path3_iff, lab_leftUnitorPath2, lab_eqPath2_def, neg_eq_zero]

/-- The right unitor is joined to the identity `2`-cell iff `b g 1 = 0`. -/
theorem rightUnitor_trivial_iff {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    Nonempty ((GAKan b).Path3 ((GAKan b).rightUnitorPath2 p)
      (eqPath2 (compPath_reflPath_right p))) ↔
      b (gv b p.simplex) 1 = 0 := by
  rw [nonempty_path3_iff, lab_rightUnitorPath2, lab_eqPath2_def, neg_eq_zero]

/-! ### The canonical pentagon -/

variable (b) in
/-- **The canonical pentagon** of `GAKan b`: the explicit native pentagon `3`-cell, built by the
repository's pentagon recipes from the explicit back contraction. -/
noncomputable def canonicalPentagon {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    (GAKan b).Path3 (pentagonShort p q r s) (pentagonLong p q r s) :=
  NKan.pentagonWitnessExplicit (GAKan b) p q r s

/-- The canonical pentagon is the `3`-simplex given by the label criterion. -/
theorem canonicalPentagon_eq_path3OfLab {t u v w x : (GAKan b).Obj}
    (p : (GAKan b).PathSpace t u) (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w)
    (s : (GAKan b).PathSpace w x)
    (h : lab b (pentagonShort p q r s).simplex = lab b (pentagonLong p q r s).simplex) :
    (canonicalPentagon b p q r s).simplex = (path3OfLab _ _ h).simplex :=
  path3_simplex_eq _ _

end GAKan

/-! ### Gauge transformations -/

/-- The cochains used to gauge: `c 1 = 0` and `c g⁻¹ = -c g`. -/
structure GaugeCochain (G A : Type) [Group G] [AddCommGroup A] where
  toFun : G → A
  map_one : toFun 1 = 0
  map_inv : ∀ g, toFun g⁻¹ = -toFun g

namespace GaugeCochain

/-- The negative gauge cochain. -/
def neg (c : GaugeCochain G A) : GaugeCochain G A where
  toFun g := -c.toFun g
  map_one := by rw [c.map_one, neg_zero]
  map_inv g := by rw [c.map_inv]

/-- The coboundary `δc (g, h) = c h - c (g * h) + c g`. -/
def delta (c : GaugeCochain G A) (g h : G) : A := c.toFun h - c.toFun (g * h) + c.toFun g

end GaugeCochain

/-- The gauged composition labels `b + δc`. -/
def gaugeCochain (b : G → G → A) (c : GaugeCochain G A) (g h : G) : A := b g h + c.delta g h

/-- **The associator class is gauge invariant**: `δ(b + δc) = δb`. -/
theorem coboundary_gaugeCochain (b : G → G → A) (c : GaugeCochain G A) (g h k : G) :
    GAKan.coboundary (gaugeCochain b c) g h k = GAKan.coboundary b g h k := by
  simp only [GAKan.coboundary, gaugeCochain, GaugeCochain.delta, mul_assoc]
  abel

lemma Cocycle1G.C.swap {k : ℕ} (a : Cocycle1G.C G k) (p q : Fin k) : a.1 q p = (a.1 p q)⁻¹ := by
  rw [a.eq_inv_mul p q p, a.diag, mul_one]

/-- The gauge term `c g₁₂ - c g₀₂ + c g₀₁` on the triple `p, q, r`. -/
def gaugeTerm (c : GaugeCochain G A) {k : ℕ} (g : Cocycle1G.C G k) (p q r : Fin k) : A :=
  c.toFun (g.1 q r) - c.toFun (g.1 p r) + c.toFun (g.1 p q)

/-- Add the gauge term to the label cocycle. -/
def gaugeLabel (c : GaugeCochain G A) {k : ℕ} (g : Cocycle1G.C G k) (x : Cocycle2A.C A k) :
    Cocycle2A.C A k :=
  ⟨fun p q r => x.1 p q r + gaugeTerm c g p q r,
    ⟨fun p q r s => by
        have := x.cocycle p q r s
        simp only [gaugeTerm]
        calc _ = x.1 q r s - x.1 p r s + x.1 p q s - x.1 p q r := by abel
          _ = 0 := this,
      fun p q => by simp [gaugeTerm, x.left, g.diag, c.map_one],
      fun p q => by simp [gaugeTerm, x.right, g.diag, c.map_one],
      fun p q => by simp [gaugeTerm, x.outer, g.diag, c.map_one, Cocycle1G.C.swap g q p,
        c.map_inv]⟩⟩

/-- The gauge on simplices: keep the `G`-component, add the gauge term to the labels. -/
def gaugeSimplex (c : GaugeCochain G A) {n : ℕ} (x : (GA G A) _⦋n⦌) : (GA G A) _⦋n⦌ :=
  (x.1, gaugeLabel c x.1 x.2)

/-- **The gauge is a simplicial map.** -/
def gaugeHom (c : GaugeCochain G A) : GA G A ⟶ GA G A where
  app _ := ↾fun x => (x.1, gaugeLabel c x.1 x.2)
  naturality _ _ _ := rfl

lemma gaugeSimplex_gaugeSimplex_neg (c : GaugeCochain G A) {n : ℕ} (x : (GA G A) _⦋n⦌) :
    gaugeSimplex c.neg (gaugeSimplex c x) = x := by
  refine Prod.ext rfl (Subtype.ext (funext fun p => funext fun q => funext fun r => ?_))
  simp only [gaugeSimplex, gaugeLabel, gaugeTerm, GaugeCochain.neg]
  abel

/-- **The gauge is an isomorphism**, with inverse the gauge by `-c`. -/
def gaugeIso (c : GaugeCochain G A) : GA G A ≅ GA G A where
  hom := gaugeHom c
  inv := gaugeHom c.neg
  hom_inv_id := by
    ext _ x
    exact gaugeSimplex_gaugeSimplex_neg c x
  inv_hom_id := by
    ext _ x
    have := gaugeSimplex_gaugeSimplex_neg c.neg x
    have hc : c.neg.neg = c := by cases c; simp [GaugeCochain.neg]
    rwa [hc] at this

namespace GAKan

variable {b : G → G → A} (c : GaugeCochain G A)

/-- The gauge, from `GAKan b` to `GAKan (b + δc)`, on native simplices. -/
noncomputable def gmap (b : G → G → A) (n : ℕ) (x : (GAKan b).Simplex n) :
    (GAKan (gaugeCochain b c)).Simplex n :=
  gaugeSimplex c (n := n) x

lemma gmap_face (n i : ℕ) (x : (GAKan b).Simplex (n + 1)) (hi : i ≤ n + 1) :
    gmap c b n ((GAKan b).face n i x) = (GAKan (gaugeCochain b c)).face n i (gmap c b (n + 1) x) := by
  rw [face_eq i hi, face_eq i hi]
  rfl

lemma gmap_degen (n i : ℕ) (x : (GAKan b).Simplex n) (hi : i ≤ n) :
    gmap c b (n + 1) ((GAKan b).degen n i x) =
      (GAKan (gaugeCochain b c)).degen n i (gmap c b n x) := by
  rw [degen_eq i hi, degen_eq i hi]
  rfl

/-- The gauge is the identity on edges. -/
@[simp]
lemma gmap_one (x : (GAKan b).Simplex 1) : gmap c b 1 x = x :=
  Prod.ext rfl (Cocycle2A.C.subsingleton_two.elim _ _)

lemma gmap_zero (x : (GAKan b).Simplex 0) : gmap c b 0 x = x := Subsingleton.elim _ _

variable (b) in
/-- The vertices of the gauged model are those of the original one. -/
noncomputable def tObj (x : (GAKan b).Obj) : (GAKan (gaugeCochain b c)).Obj := x

/-- The paths of the gauged model are those of the original one (the gauge is the identity on
edges). -/
noncomputable def tPath {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    (GAKan (gaugeCochain b c)).PathSpace (tObj b c u) (tObj b c v) :=
  ⟨p.simplex, p.source, p.target⟩

@[simp]
lemma gv_tPath {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    gv (gaugeCochain b c) (tPath c p).simplex = gv b p.simplex := rfl

lemma lab_gmap (x : (GAKan b).Simplex 2) :
    lab (gaugeCochain b c) (gmap c b 2 x) =
      lab b x + (c.toFun (x.1.1 1 2) - c.toFun (x.1.1 0 2) + c.toFun (x.1.1 0 1)) := rfl

/-- **The gauge carries the chosen composition triangles of `b` to those of `b + δc`.** -/
theorem gauge_compSimplex {u v w : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) :
    gmap c b 2 ((GAKan b).compSimplex p q) =
      GAKan0.innerTriangle (gv b p.simplex) (gv b q.simplex)
        (gaugeCochain b c (gv b p.simplex) (gv b q.simplex)) := by
  rw [compSimplex_eq]
  refine GA.tri_ext rfl rfl ?_
  simp [gmap, gaugeSimplex, gaugeLabel, gaugeTerm, GAKan0.innerTriangle, labelCochain,
    gaugeCochain, GaugeCochain.delta, Cocycle1G.ofPot]

/-- The gauge on horns. -/
noncomputable def gaugeHorn {n k : ℕ} (Λ : Horn (GAKan b).toSimplicialSet n k) :
    Horn (GAKan (gaugeCochain b c)).toSimplicialSet n k :=
  NKan.hornMap (K := GAKan b) (L := GAKan (gaugeCochain b c)) (gmap c b)
    (fun n i σ hi => gmap_face c n i σ hi) Λ

/-- **The gauge commutes with the chosen inner `2`-horn fillers** (the composition triangles). -/
theorem gauge_fill_inner (Λ : Horn (GAKan b).toSimplicialSet 1 1) :
    gmap c b 2 ((GAKan b).fill Λ) = (GAKan (gaugeCochain b c)).fill (gaugeHorn c Λ) := by
  change gmap c b 2 (GAKan0.innerFill b Λ) = GAKan0.innerFill (gaugeCochain b c) (gaugeHorn c Λ)
  have h0 : (gaugeHorn c Λ).facet 0 (by omega) = Λ.facet 0 (by omega) :=
    gmap_one c (b := b) _
  have h2 : (gaugeHorn c Λ).facet 2 (by omega) = Λ.facet 2 (by omega) :=
    gmap_one c (b := b) _
  simp only [GAKan0.innerFill, h0, h2]
  refine GA.tri_ext rfl rfl ?_
  simp [gmap, gaugeSimplex, gaugeLabel, gaugeTerm, GAKan0.innerTriangle, labelCochain,
    gaugeCochain, GaugeCochain.delta, Cocycle1G.ofPot]

/-- **The gauge commutes with the chosen fillers of every horn of dimension `≥ 3`.** -/
theorem gauge_fill {m k : ℕ} (Λ : Horn (GAKan b).toSimplicialSet (m + 2) k) :
    gmap c b (m + 3) ((GAKan b).fill Λ) = (GAKan (gaugeCochain b c)).fill (gaugeHorn c Λ) := by
  refine (fill_eq_of_isFiller _ _ fun i hi hik => ?_).symm
  rw [← gmap_face c _ _ _ hi, (GAKan b).fill_spec Λ hi hik]
  rfl

/-- The gauge of a `2`-cell. -/
noncomputable def gaugePath2 {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v} (α : (GAKan b).Path2 p q) :
    (GAKan (gaugeCochain b c)).Path2 (tPath c p) (tPath c q) where
  simplex := gmap c b 2 α.simplex
  face0 := by rw [← gmap_face c _ _ _ (by omega), α.face0, gmap_one]; rfl
  face1 := by rw [← gmap_face c _ _ _ (by omega), α.face1, gmap_one]; rfl
  face2 := by rw [← gmap_face c _ _ _ (by omega), α.face2, gmap_one]; rfl

/-- **Labels of `2`-cells are gauge invariant.** -/
@[simp]
theorem lab_gaugePath2 {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) :
    lab (gaugeCochain b c) (gaugePath2 c α).simplex = lab b α.simplex := by
  change lab (gaugeCochain b c) (gmap c b 2 α.simplex) = _
  rw [lab_gmap, path2_fst12, path2_fst01, ← gv_face11 (b := b), α.face1, ← gv_path2 α,
    c.map_one]
  abel

/-- `Path3` existence is preserved and reflected by the gauge. -/
theorem nonempty_path3_gauge_iff {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α β : (GAKan b).Path2 p q) :
    Nonempty ((GAKan (gaugeCochain b c)).Path3 (gaugePath2 c α) (gaugePath2 c β)) ↔
      Nonempty ((GAKan b).Path3 α β) := by
  rw [nonempty_path3_iff, nonempty_path3_iff, lab_gaugePath2, lab_gaugePath2]

/-- A `2`-cell of the gauged model whose source has the same group element and whose label is
the same is the gauge of the given `2`-cell (`2`-simplices are determined by two edges and the
label). -/
theorem gmap_path2_eq {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    (α : (GAKan b).Path2 p q) {u' v' : (GAKan (gaugeCochain b c)).Obj}
    {p' q' : (GAKan (gaugeCochain b c)).PathSpace u' v'}
    (α' : (GAKan (gaugeCochain b c)).Path2 p' q')
    (hp : gv (gaugeCochain b c) p'.simplex = gv b p.simplex)
    (h : lab (gaugeCochain b c) α'.simplex = lab b α.simplex) :
    gmap c b 2 α.simplex = α'.simplex := by
  refine GA.tri_ext ?_ ?_ ?_
  · change α.simplex.1.1 0 1 = α'.simplex.1.1 0 1
    rw [path2_fst01, path2_fst01, hp]
  · change α.simplex.1.1 1 2 = α'.simplex.1.1 1 2
    rw [path2_fst12, path2_fst12]
  · change lab (gaugeCochain b c) (gaugePath2 c α).simplex = _
    rw [lab_gaugePath2]
    exact h.symm

/-- A `3`-cell of the gauged model on a boundary with the same group element and labels is the
gauge of the given `3`-cell. -/
theorem gmap_path3_eq {u v : (GAKan b).Obj} {p q : (GAKan b).PathSpace u v}
    {α β : (GAKan b).Path2 p q} (κ : (GAKan b).Path3 α β) {u' v' : (GAKan (gaugeCochain b c)).Obj}
    {p' q' : (GAKan (gaugeCochain b c)).PathSpace u' v'}
    {α' β' : (GAKan (gaugeCochain b c)).Path2 p' q'} (κ' : (GAKan (gaugeCochain b c)).Path3 α' β')
    (hp : gv (gaugeCochain b c) p'.simplex = gv b p.simplex)
    (hα : lab (gaugeCochain b c) α'.simplex = lab b α.simplex)
    (hβ : lab (gaugeCochain b c) β'.simplex = lab b β.simplex) :
    gmap c b 3 κ.simplex = κ'.simplex := by
  refine eq_of_faces (m := 0) 4 fun j hj _ => ?_
  rw [← gmap_face c _ _ _ hj]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · rw [κ.face0, κ'.face0]
    exact gmap_path2_eq c _ _ (by rw [gv_reflPath, gv_reflPath])
      (by rw [lab_reflPath2, lab_reflPath2])
  · rw [κ.face1, κ'.face1]
    exact gmap_path2_eq c _ _ hp hβ
  · rw [κ.face2, κ'.face2]
    exact gmap_path2_eq c _ _ hp hα
  · rw [κ.face3, κ'.face3]
    exact gmap_path2_eq c _ _ hp (by rw [lab_reflPath2, lab_reflPath2])

/-! #### The native recipes under the gauge -/

/-- **The gauge carries the native associator of `b` to that of `b + δc`.** -/
theorem gauge_associatorPath2 {u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace u v)
    (q : (GAKan b).PathSpace v w) (r : (GAKan b).PathSpace w x) :
    gmap c b 2 ((GAKan b).associatorPath2 p q r).simplex =
      ((GAKan (gaugeCochain b c)).associatorPath2 (tPath c p) (tPath c q) (tPath c r)).simplex :=
  gmap_path2_eq c ((GAKan b).associatorPath2 p q r)
    ((GAKan (gaugeCochain b c)).associatorPath2 (tPath c p) (tPath c q) (tPath c r))
    (by simp only [gv_compPath, gv_tPath]) (by
    rw [lab_associatorPath2, lab_associatorPath2, coboundary_gaugeCochain]
    rfl)

/-- The gauge carries the native left unitor of `b` to that of `b + δc`. -/
theorem gauge_leftUnitorPath2 {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    gmap c b 2 ((GAKan b).leftUnitorPath2 p).simplex =
      ((GAKan (gaugeCochain b c)).leftUnitorPath2 (tPath c p)).simplex :=
  gmap_path2_eq c ((GAKan b).leftUnitorPath2 p)
    ((GAKan (gaugeCochain b c)).leftUnitorPath2 (tPath c p))
    (by simp only [gv_compPath, gv_tPath, gv_reflPath]) (by
    rw [lab_leftUnitorPath2, lab_leftUnitorPath2]
    simp only [gaugeCochain, GaugeCochain.delta, one_mul, c.map_one]
    simp only [add_zero, sub_self]
    rfl)

/-- The gauge carries the native right unitor of `b` to that of `b + δc`. -/
theorem gauge_rightUnitorPath2 {u v : (GAKan b).Obj} (p : (GAKan b).PathSpace u v) :
    gmap c b 2 ((GAKan b).rightUnitorPath2 p).simplex =
      ((GAKan (gaugeCochain b c)).rightUnitorPath2 (tPath c p)).simplex :=
  gmap_path2_eq c ((GAKan b).rightUnitorPath2 p)
    ((GAKan (gaugeCochain b c)).rightUnitorPath2 (tPath c p))
    (by simp only [gv_compPath, gv_tPath, gv_reflPath]) (by
    rw [lab_rightUnitorPath2, lab_rightUnitorPath2]
    simp only [gaugeCochain, GaugeCochain.delta, mul_one, c.map_one]
    simp only [zero_sub, neg_add_cancel, add_zero]
    rfl)

lemma lab_pentagonLong {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    lab b (pentagonLong p q r s).simplex =
      coboundary b (gv b p.simplex) (gv b q.simplex) (gv b r.simplex) +
        coboundary b (gv b p.simplex) (gv b q.simplex * gv b r.simplex) (gv b s.simplex) +
        coboundary b (gv b q.simplex) (gv b r.simplex) (gv b s.simplex) := by
  simp only [pentagonLong, lab_transPath2, lab_whiskerRightPath2, lab_whiskerLeftPath2,
    lab_associatorPath2, gv_compPath]

lemma lab_pentagonShort {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    lab b (pentagonShort p q r s).simplex =
      coboundary b (gv b p.simplex * gv b q.simplex) (gv b r.simplex) (gv b s.simplex) +
        coboundary b (gv b p.simplex) (gv b q.simplex) (gv b r.simplex * gv b s.simplex) := by
  simp only [pentagonShort, lab_transPath2, lab_associatorPath2, gv_compPath]

/-- The gauge carries both pentagon composites of `b` to those of `b + δc`. -/
theorem gauge_pentagonLong {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    gmap c b 2 (pentagonLong p q r s).simplex =
      (pentagonLong (b := gaugeCochain b c) (tPath c p) (tPath c q) (tPath c r) (tPath c s)).simplex :=
  gmap_path2_eq c (pentagonLong p q r s)
    (pentagonLong (b := gaugeCochain b c) (tPath c p) (tPath c q) (tPath c r) (tPath c s))
    (by simp only [gv_compPath, gv_tPath]) (by
    rw [lab_pentagonLong, lab_pentagonLong, coboundary_gaugeCochain, coboundary_gaugeCochain,
      coboundary_gaugeCochain]
    rfl)

theorem gauge_pentagonShort {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    gmap c b 2 (pentagonShort p q r s).simplex =
      (pentagonShort (b := gaugeCochain b c) (tPath c p) (tPath c q) (tPath c r) (tPath c s)).simplex :=
  gmap_path2_eq c (pentagonShort p q r s)
    (pentagonShort (b := gaugeCochain b c) (tPath c p) (tPath c q) (tPath c r) (tPath c s))
    (by simp only [gv_compPath, gv_tPath]) (by
    rw [lab_pentagonShort, lab_pentagonShort, coboundary_gaugeCochain, coboundary_gaugeCochain]
    rfl)

/-- **The gauge carries the canonical pentagon of `b` to the canonical pentagon of `b + δc`**,
as an equation of `3`-simplices. -/
theorem gauge_canonicalPentagon {t u v w x : (GAKan b).Obj} (p : (GAKan b).PathSpace t u)
    (q : (GAKan b).PathSpace u v) (r : (GAKan b).PathSpace v w) (s : (GAKan b).PathSpace w x) :
    gmap c b 3 (canonicalPentagon b p q r s).simplex =
      (canonicalPentagon (gaugeCochain b c) (tPath c p) (tPath c q) (tPath c r) (tPath c s)).simplex :=
  gmap_path3_eq c (canonicalPentagon b p q r s)
    (canonicalPentagon (gaugeCochain b c) (tPath c p) (tPath c q) (tPath c r) (tPath c s))
    (by simp only [gv_compPath, gv_tPath])
    (by
      rw [lab_pentagonShort, lab_pentagonShort, coboundary_gaugeCochain, coboundary_gaugeCochain]
      rfl)
    (by
      rw [lab_pentagonLong, lab_pentagonLong, coboundary_gaugeCochain, coboundary_gaugeCochain,
        coboundary_gaugeCochain]
      rfl)

end GAKan

end NaturalCoherence
