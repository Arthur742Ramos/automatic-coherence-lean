module

public import Lean

@[expose] public section

/-!
# Native front coherence for Kan complexes

This file includes the original fixed-filler statement definitions so the
Challenge does not trust any project-specific import. A path is an edge, and
a path between paths is a simplex with the specified degenerate side.
The compared claim contracts the literal mixed-whiskering front boundary
for any bare Kan complex with chosen horn fillers. It does not assume filler uniqueness,
extensionality, a model already equipped with coherence, or geometric reflection.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.proofsInPublic true

namespace NativeKan

/-- The original face-and-degeneracy interface, with all its in-range simplicial identities. -/ structure SimplicialSet where
  Simplex : Nat → Type
  face : (n : Nat) → Nat → Simplex (n + 1) → Simplex n
  degen : (n : Nat) → Nat → Simplex n → Simplex (n + 1)
  face_degen0_eq : ∀ (σ : Simplex 0),
      face 0 0 (degen 0 0 σ) = σ
  face_degen0_succ : ∀ (σ : Simplex 0),
      face 0 1 (degen 0 0 σ) = σ
  face_face : ∀ (n : Nat) (σ : Simplex (n + 2)) {i j : Nat},
      i ≤ j → j ≤ n + 1 →
      face n i (face (n + 1) (j + 1) σ) = face n j (face (n + 1) i σ)
  face_degen_lt : ∀ (n : Nat) (σ : Simplex (n + 1)) {i j : Nat},
      i < j → j ≤ n + 1 →
      face (n + 1) i (degen (n + 1) j σ) = degen n (j - 1) (face n i σ)
  face_degen_eq : ∀ (n : Nat) (σ : Simplex (n + 1)) {i : Nat},
      i ≤ n + 1 →
      face (n + 1) i (degen (n + 1) i σ) = σ
  face_degen_succ : ∀ (n : Nat) (σ : Simplex (n + 1)) {i : Nat},
      i ≤ n + 1 →
      face (n + 1) (i + 1) (degen (n + 1) i σ) = σ
  face_degen_gt : ∀ (n : Nat) (σ : Simplex (n + 1)) {i j : Nat},
      j + 1 < i → i ≤ n + 2 →
      face (n + 1) i (degen (n + 1) j σ) = degen n j (face n (i - 1) σ)
  degen_degen : ∀ (n : Nat) (σ : Simplex n) {i j : Nat},
      i ≤ j → j ≤ n →
      degen (n + 1) (j + 1) (degen n i σ) = degen (n + 1) i (degen n j σ)

/-- The vertex type of a simplicial set. -/ abbrev SimplicialSet.Obj (S : SimplicialSet) : Type := S.Simplex 0

/-- A missing-face boundary with all specified adjacent facets compatible. -/ structure Horn (S : SimplicialSet) (n missing : Nat) where
  missing_le : missing ≤ n + 1
  facet : ∀ (i : Nat), i ≠ missing → S.Simplex n
  compatibility :
    match n with
    | 0 => True
    | m + 1 =>
        ∀ {i j : Nat} (_hi : i ≤ n + 1) (_hj : j ≤ n + 1)
          (hmi : i ≠ missing) (hmj : j ≠ missing),
          i < j →
          S.face m i (facet j hmj) = S.face m (j - 1) (facet i hmi)

/-- The original bare Kan interface: a simplicial set with a chosen filler for each horn. -/ structure KanComplex extends SimplicialSet where
  fill : ∀ {n missing : Nat}, Horn toSimplicialSet n missing → Simplex (n + 1)
  fill_spec : ∀ {n missing : Nat} (Λ : Horn toSimplicialSet n missing)
      {i : Nat} (_hi : i ≤ n + 1) (hmi : i ≠ missing),
      face n i (fill Λ) = Λ.facet i hmi

/-- A path from `a` to `b` is a 1-simplex with the prescribed endpoints. We use the standard simplicial convention that `d₁` is the source and `d₀` the target. -/ structure KanComplex.PathSpace (K : KanComplex) (a b : K.Obj) where
  simplex : K.Simplex 1
  source : K.face 0 1 simplex = a
  target : K.face 0 0 simplex = b

/-- The reflexive path at `a`, given by the degenerate edge on `a`. -/ def KanComplex.reflPath (K : KanComplex) (a : K.Obj) : K.PathSpace a a where
  simplex := K.degen 0 0 a
  source := K.face_degen0_succ a
  target := K.face_degen0_eq a

/-- A 2-simplex with prescribed three boundary edges. This records the actual chosen triangle witnessing the composite of two edges or any other simplicial 2-cell with general boundary. -/ structure KanComplex.Triangle (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (m : K.PathSpace a c) (q : K.PathSpace b c) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = q.simplex
  face1 : K.face 1 1 simplex = m.simplex
  face2 : K.face 1 2 simplex = p.simplex

/-- A semantic 2-cell between parallel paths is a 2-simplex whose two nonzero faces are the given paths and whose remaining face is the reflexive edge at the common target. This is the standard left-homotopy boundary convention in a Kan complex. -/ structure KanComplex.Path2 (K : KanComplex) {a b : K.Obj}
    (p q : K.PathSpace a b) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = (K.reflPath b).simplex
  face1 : K.face 1 1 simplex = q.simplex
  face2 : K.face 1 2 simplex = p.simplex

/-- Every path 2-cell determines a triangle with degenerate third side. -/ def KanComplex.Path2.toTriangle (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Triangle p q (K.reflPath b) where
  simplex := α.simplex
  face0 := α.face0
  face1 := α.face1
  face2 := α.face2

/-- Reflexivity of semantic 2-cells by degenerating a 1-simplex. -/ def KanComplex.reflPath2 (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) : K.Path2 p p := by
  refine
    { simplex := K.degen 1 1 p.simplex
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · calc
      K.face 1 0 (K.degen 1 1 p.simplex)
          = K.degen 0 0 (K.face 0 0 p.simplex) := by
              simpa using! (K.face_degen_lt 0 p.simplex (i := 0) (j := 1) (by omega) (by omega))
      _ = K.degen 0 0 b := by rw [p.target]
      _ = (K.reflPath b).simplex := rfl
  · simpa using! (K.face_degen_eq 0 p.simplex (i := 1) (by omega))
  · simpa using! (K.face_degen_succ 0 p.simplex (i := 1) (by omega))

/-- A semantic 3-cell between parallel semantic 2-cells. The boundary follows the same left-homotopy convention as `Path2`: `d₁` and `d₂` are the target and source 2-cells, `d₀` is the fully degenerate 2-cell at the common target, and `d₃` is the degenerate 2-cell on the common source path. -/ structure KanComplex.Path3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α β : K.Path2 p q) where
  simplex : K.Simplex 3
  face0 : K.face 2 0 simplex = (K.reflPath2 (K.reflPath b)).simplex
  face1 : K.face 2 1 simplex = β.simplex
  face2 : K.face 2 2 simplex = α.simplex
  face3 : K.face 2 3 simplex = (K.reflPath2 p).simplex

/-- The degenerate triangle at the source of a path. -/ def KanComplex.sourceDegenerateTriangle (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) : K.Triangle (K.reflPath a) p p := by
  refine
    { simplex := K.degen 1 0 p.simplex
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · simpa using! (K.face_degen_eq 0 p.simplex (i := 0) (by omega))
  · simpa using! (K.face_degen_succ 0 p.simplex (i := 0) (by omega))
  · calc
      K.face 1 2 (K.degen 1 0 p.simplex)
          = K.degen 0 0 (K.face 0 1 p.simplex) := by
              simpa using! (K.face_degen_gt 0 p.simplex (i := 2) (j := 0) (by omega) (by omega))
      _ = K.degen 0 0 a := by rw [p.source]
      _ = (K.reflPath a).simplex := rfl

/-- The fixed native horn construction from the original simplicial operations. -/ def KanComplex.compHorn (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) :
    Horn K.toSimplicialSet 1 1 :=
  { missing_le := by omega
    facet := fun i _ => if h0 : i = 0 then q.simplex else p.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hi0 : i = 0 := by omega
      have hj2 : j = 2 := by omega
      subst hi0
      subst hj2
      simp
      exact p.target.trans q.source.symm }

/-- The fixed native horn construction from the original simplicial operations. -/ def KanComplex.compSimplex (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) : K.Simplex 2 :=
  K.fill (K.compHorn p q)

/-- Compose two semantic paths by filling the inner horn with faces `q` and `p` and taking the missing middle face as the composite edge. -/ def KanComplex.compPath (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) : K.PathSpace a c := by
  let Λ := K.compHorn p q
  refine
    { simplex := K.face 1 1 (K.compSimplex p q)
      source := ?_
      target := ?_ }
  · have h2 : K.face 1 2 (K.compSimplex p q) = p.simplex := by
      simpa [KanComplex.compSimplex, Λ] using!
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 0 1 (K.face 1 1 (K.compSimplex p q))
          = K.face 0 1 (K.face 1 2 (K.compSimplex p q)) := by
              symm
              simpa [KanComplex.compSimplex] using!
                (K.face_face 0 (K.compSimplex p q) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 0 1 p.simplex := by rw [h2]
      _ = a := p.source
  · have h0 : K.face 1 0 (K.compSimplex p q) = q.simplex := by
      simpa [KanComplex.compSimplex, Λ] using!
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 0 0 (K.face 1 1 (K.compSimplex p q))
          = K.face 0 0 (K.face 1 0 (K.compSimplex p q)) := by
              simpa [KanComplex.compSimplex] using!
                (K.face_face 0 (K.compSimplex p q) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 0 0 q.simplex := by rw [h0]
      _ = c := q.target

/-- The chosen 2-simplex used to compose `p` and `q`. This makes the horn filler underlying `compPath` available as explicit data for later coherence arguments. -/ def KanComplex.compTriangle (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) :
    K.Triangle p (K.compPath p q) q := by
  let Λ := K.compHorn p q
  refine
    { simplex := K.compSimplex p q
      face0 := ?_
      face1 := rfl
      face2 := ?_ }
  · simpa [KanComplex.compSimplex, Λ] using!
      (K.fill_spec Λ (i := 0) (by omega) (by omega))
  · simpa [KanComplex.compSimplex, Λ] using!
      (K.fill_spec Λ (i := 2) (by omega) (by omega))

/-- Symmetry of semantic 2-cells, obtained by filling a 3-horn. -/ def KanComplex.symmPath2 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Path2 q p := by
  let ε := K.reflPath2 (K.reflPath b)
  let ρ := K.reflPath2 p
  let Λ : Horn K.toSimplicialSet 2 1 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex else if h2 : i = 2 then ρ.simplex else α.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
          omega
        rcases hij_cases with h02 | h03 | h23
        · rcases h02 with ⟨rfl, rfl⟩
          simpa using! ρ.face0.trans ε.face1.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using! α.face0.trans ε.face2.symm
        · rcases h23 with ⟨rfl, rfl⟩
          simpa using! α.face2.trans ρ.face2.symm }
  refine
    { simplex := K.face 2 1 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ))
          = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using! (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 ε.simplex := by rw [h0]
      _ = (K.reflPath b).simplex := ε.face0
  · have h2 : K.face 2 2 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 ρ.simplex := by rw [h2]
      _ = p.simplex := ρ.face1
  · have h3 : K.face 2 3 (K.fill Λ) = α.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 α.simplex := by rw [h3]
      _ = q.simplex := α.face1

/-- The fixed native horn construction from the original simplicial operations. -/ def KanComplex.triangleComparisonHorn (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    Horn K.toSimplicialSet 2 1 :=
  let ε := K.reflPath2 q
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then ε.simplex else if h2 : i = 2 then τ₂.simplex else τ₁.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using! τ₂.face0.trans ε.face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using! τ₁.face0.trans ε.face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using! τ₁.face2.trans τ₂.face2.symm }

/-- The fixed native horn construction from the original simplicial operations. -/ def KanComplex.triangleComparisonSimplex (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) : K.Simplex 3 :=
  K.fill (K.triangleComparisonHorn τ₁ τ₂)

/-- Two triangles with the same outer boundary induce a semantic 2-cell between their middle edges. -/ def KanComplex.trianglePath2 (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    K.Path2 m n := by
  let Λ := K.triangleComparisonHorn τ₁ τ₂
  refine
    { simplex := K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.triangleComparisonSimplex τ₁ τ₂) = (K.reflPath2 q).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂))
          = K.face 1 0 (K.face 2 0 (K.triangleComparisonSimplex τ₁ τ₂)) := by
              simpa using!
                (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂)
                  (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.reflPath2 q).simplex := by rw [h0]
      _ = (K.reflPath c).simplex := (K.reflPath2 q).face0
  · have h2 : K.face 2 2 (K.triangleComparisonSimplex τ₁ τ₂) = τ₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂))
          = K.face 1 1 (K.face 2 2 (K.triangleComparisonSimplex τ₁ τ₂)) := by
              symm
              simpa using!
                (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂)
                  (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 τ₂.simplex := by rw [h2]
      _ = n.simplex := τ₂.face1
  · have h3 : K.face 2 3 (K.triangleComparisonSimplex τ₁ τ₂) = τ₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂))
          = K.face 1 1 (K.face 2 3 (K.triangleComparisonSimplex τ₁ τ₂)) := by
              symm
              simpa using!
                (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂)
                  (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 τ₁.simplex := by rw [h3]
      _ = m.simplex := τ₁.face1

/-- The auxiliary triangle whose comparison with the chosen composition triangle yields the semantic associator 2-cell. -/ def KanComplex.assocTriangle (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Triangle p (K.compPath (K.compPath p q) r) (K.compPath q r) := by
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then (K.compTriangle q r).simplex
        else if h1 : i = 1 then (K.compTriangle (K.compPath p q) r).simplex
        else (K.compTriangle p q).simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
          omega
        rcases hij_cases with h01 | h03 | h13
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle (K.compPath p q) r).face0.trans
            (K.compTriangle q r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle p q).face0.trans
            (K.compTriangle q r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle p q).face1.trans
            (K.compTriangle (K.compPath p q) r).face2.symm }
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle q r).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using! (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q r).simplex := by rw [h0]
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle (K.compPath p q) r).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using! (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle (K.compPath p q) r).simplex := by rw [h1]
      _ = (K.compPath (K.compPath p q) r).simplex := (K.compTriangle (K.compPath p q) r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p q).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ))
          = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 (K.compTriangle p q).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p q).face2

/-- Associativity of semantic path composition, as a semantic 2-cell. -/ def KanComplex.associatorPath2 (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Path2 (K.compPath (K.compPath p q) r) (K.compPath p (K.compPath q r)) :=
  K.trianglePath2 (K.assocTriangle p q r) (K.compTriangle p (K.compPath q r))

/-- The auxiliary triangle whose comparison with the chosen composition triangle yields right whiskering of a semantic 2-cell. -/ def KanComplex.whiskerRightTriangle (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Triangle q (K.compPath p r) r := by
  let αinv := K.symmPath2 α
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then (K.sourceDegenerateTriangle r).simplex
        else if h1 : i = 1 then (K.compTriangle p r).simplex
        else αinv.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
          omega
        rcases hij_cases with h01 | h03 | h13
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle p r).face0.trans
            (K.sourceDegenerateTriangle r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using! αinv.face0.trans (K.sourceDegenerateTriangle r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using! αinv.face1.trans (K.compTriangle p r).face2.symm }
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.sourceDegenerateTriangle r).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using! (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.sourceDegenerateTriangle r).simplex := by rw [h0]
      _ = r.simplex := (K.sourceDegenerateTriangle r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle p r).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using! (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle p r).simplex := by rw [h1]
      _ = (K.compPath p r).simplex := (K.compTriangle p r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = αinv.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ))
          = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 αinv.simplex := by rw [h3]
      _ = q.simplex := αinv.face2

/-- Right whiskering of semantic 2-cells by a semantic 1-path. -/ def KanComplex.whiskerRightPath2 (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Path2 (K.compPath p r) (K.compPath q r) :=
  K.trianglePath2 (K.whiskerRightTriangle α r) (K.compTriangle q r)

/-- The fixed native horn construction from the original simplicial operations. -/ def KanComplex.whiskerLeftHorn (K : KanComplex) {x a b : K.Obj}
    (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) :
    Horn K.toSimplicialSet 2 1 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then α.simplex
      else if h2 : i = 2 then (K.compTriangle r q).simplex
      else (K.compTriangle r p).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle r q).face0.trans α.face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle r p).face0.trans α.face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle r p).face2.trans (K.compTriangle r q).face2.symm }

/-- The fixed native horn construction from the original simplicial operations. -/ def KanComplex.whiskerLeftSimplex (K : KanComplex) {x a b : K.Obj}
    (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Simplex 3 :=
  K.fill (K.whiskerLeftHorn r α)

/-- Left whiskering of semantic 2-cells by a semantic 1-path, obtained by filling the tetrahedron whose other faces are the original 2-cell and the two composition triangles. -/ def KanComplex.whiskerLeftPath2 (K : KanComplex) {x a b : K.Obj}
    (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Path2 (K.compPath r p) (K.compPath r q) := by
  let Λ := K.whiskerLeftHorn r α
  refine
    { simplex := K.face 2 1 (K.whiskerLeftSimplex r α)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.whiskerLeftSimplex r α) = α.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.whiskerLeftSimplex r α))
          = K.face 1 0 (K.face 2 0 (K.whiskerLeftSimplex r α)) := by
              simpa using!
                (K.face_face 1 (K.whiskerLeftSimplex r α)
                  (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 α.simplex := by rw [h0]
      _ = (K.reflPath b).simplex := α.face0
  · have h2 : K.face 2 2 (K.whiskerLeftSimplex r α) = (K.compTriangle r q).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.whiskerLeftSimplex r α))
          = K.face 1 1 (K.face 2 2 (K.whiskerLeftSimplex r α)) := by
              symm
              simpa using!
                (K.face_face 1 (K.whiskerLeftSimplex r α)
                  (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle r q).simplex := by rw [h2]
      _ = (K.compPath r q).simplex := (K.compTriangle r q).face1
  · have h3 : K.face 2 3 (K.whiskerLeftSimplex r α) = (K.compTriangle r p).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.whiskerLeftSimplex r α))
          = K.face 1 1 (K.face 2 3 (K.whiskerLeftSimplex r α)) := by
              symm
              simpa using!
                (K.face_face 1 (K.whiskerLeftSimplex r α)
                  (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle r p).simplex := by rw [h3]
      _ = (K.compPath r p).simplex := (K.compTriangle r p).face1

/-- Midpoint horn for the source-side square comparing `(α ◁ η) ▷ δ` against `α ◁ (η ▷ δ)`. -/ def KanComplex.whiskerLeftWhiskerRightMidHorn (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    Horn K.toSimplicialSet 2 1 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then (K.whiskerRightPath2 η δ).simplex
      else if h2 : i = 2 then (K.compTriangle α (K.compPath γ δ)).simplex
      else (K.assocTriangle α β δ).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle α (K.compPath γ δ)).face0.trans
          (K.whiskerRightPath2 η δ).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using! (K.assocTriangle α β δ).face0.trans
          (K.whiskerRightPath2 η δ).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using! (K.assocTriangle α β δ).face2.trans
          (K.compTriangle α (K.compPath γ δ)).face2.symm }

/-- Midpoint 2-cell whose left comparison is already constructive; the remaining obstruction for `whiskerLeftWhiskerRight` is its right comparison against the right-whiskered route. -/ def KanComplex.whiskerLeftWhiskerRightMidPath2 (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Path2 (K.compPath (K.compPath α β) δ) (K.compPath α (K.compPath γ δ)) := by
  let Λ := K.whiskerLeftWhiskerRightMidHorn α η δ
  refine
    { simplex := K.face 2 1 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.whiskerRightPath2 η δ).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ))
          = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using!
                (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.whiskerRightPath2 η δ).simplex := by rw [h0]
      _ = (K.reflPath d).simplex := (K.whiskerRightPath2 η δ).face0
  · have h2 : K.face 2 2 (K.fill Λ) = (K.compTriangle α (K.compPath γ δ)).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle α (K.compPath γ δ)).simplex := by rw [h2]
      _ = (K.compPath α (K.compPath γ δ)).simplex := (K.compTriangle α (K.compPath γ δ)).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.assocTriangle α β δ).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.assocTriangle α β δ).simplex := by rw [h3]
      _ = (K.compPath (K.compPath α β) δ).simplex := (K.assocTriangle α β δ).face1

/-- The direct Horn[2,0]-filler whose remaining faces are the target symmetry, the direct right whisker, and the midpoint route. -/ def KanComplex.whiskerLeftWhiskerRightMidRightHorn (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    Horn K.toSimplicialSet 2 0 :=
  let A := (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
  let W := (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
  let M := (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
  { missing_le := by omega
    facet := fun i _ =>
      if h1 : i = 1 then A.simplex
      else if h2 : i = 2 then W.simplex
      else M.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h12 | h13 | h23
      · rcases h12 with ⟨rfl, rfl⟩
        simpa [A, W] using! W.face1.trans A.face1.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa [A, M] using! M.face1.trans A.face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa [W, M] using! M.face2.trans W.face2.symm }

/-- The raw 3-simplex filling the direct Horn[2,0] for the remaining right half of `whiskerLeftWhiskerRight`. -/ def KanComplex.whiskerLeftWhiskerRightMidRightSimplex (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Simplex 3 :=
  K.fill (K.whiskerLeftWhiskerRightMidRightHorn α η δ)

/-- The unresolved front loop on `reflPath d` extracted from the direct Horn[2,0]-filler for the remaining right half. -/ def KanComplex.whiskerLeftWhiskerRightMidRightFrontPath2 (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Path2 (K.reflPath d) (K.reflPath d) := by
  let Λ := K.whiskerLeftWhiskerRightMidRightHorn α η δ
  refine
    { simplex := K.face 2 0 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h1 :
        K.face 2 1 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ) =
          ((K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle).simplex := by
      simpa [KanComplex.whiskerLeftWhiskerRightMidRightSimplex, Λ] using!
        (K.fill_spec Λ (i := 1) (by omega) (by omega))
    calc
      K.face 1 0 (K.face 2 0 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ))
          = K.face 1 0 (K.face 2 1 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ)) := by
              symm
              simpa using!
                (K.face_face 1 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ)
                  (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 ((K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle).simplex := by
            rw [h1]
      _ = (K.reflPath d).simplex := (K.symmPath2 (K.associatorPath2 α γ δ)).face0
  · have h2 :
        K.face 2 2 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ) =
          ((K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle).simplex := by
      simpa [KanComplex.whiskerLeftWhiskerRightMidRightSimplex, Λ] using!
        (K.fill_spec Λ (i := 2) (by omega) (by omega))
    calc
      K.face 1 1 (K.face 2 0 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ))
          = K.face 1 0 (K.face 2 2 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ)) := by
              symm
              simpa using!
                (K.face_face 1 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ)
                  (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 0
            ((K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle).simplex := by
              rw [h2]
      _ = (K.reflPath d).simplex :=
            (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).face0
  · have h3 :
        K.face 2 3 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ) =
          (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle.simplex := by
      simpa [KanComplex.whiskerLeftWhiskerRightMidRightSimplex, Λ] using!
        (K.fill_spec Λ (i := 3) (by omega) (by omega))
    calc
      K.face 1 2 (K.face 2 0 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ))
          = K.face 1 0 (K.face 2 3 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ)) := by
              symm
              simpa using!
                (K.face_face 1 (K.whiskerLeftWhiskerRightMidRightSimplex α η δ)
                  (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 1 0 (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle.simplex := by
            rw [h3]
      _ = (K.reflPath d).simplex :=
            (K.whiskerLeftWhiskerRightMidPath2 α η δ).face0

/-! Frozen native proof dependency closure. -/

structure KanComplex.Tetrahedron (K : KanComplex)
    {a b c d : K.Obj}
    {p01 : K.PathSpace a b} {p02 : K.PathSpace a c} {p03 : K.PathSpace a d}
    {p12 : K.PathSpace b c} {p13 : K.PathSpace b d} {p23 : K.PathSpace c d}
    (τ0 : K.Triangle p12 p13 p23)
    (τ1 : K.Triangle p02 p03 p23)
    (τ2 : K.Triangle p01 p03 p13)
    (τ3 : K.Triangle p01 p02 p12) where
  simplex : K.Simplex 3
  face0 : K.face 2 0 simplex = τ0.simplex
  face1 : K.face 2 1 simplex = τ1.simplex
  face2 : K.face 2 2 simplex = τ2.simplex
  face3 : K.face 2 3 simplex = τ3.simplex

def KanComplex.Path3.toTetrahedron (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} {α β : K.Path2 p q} (η : K.Path3 α β) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      β.toTriangle
      α.toTriangle
      (K.reflPath2 p).toTriangle where
  simplex := η.simplex
  face0 := η.face0
  face1 := η.face1
  face2 := η.face2
  face3 := η.face3

def KanComplex.Tetrahedron.toPath3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} {α β : K.Path2 p q}
    (ω : K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      β.toTriangle
      α.toTriangle
      (K.reflPath2 p).toTriangle) :
    K.Path3 α β where
  simplex := ω.simplex
  face0 := ω.face0
  face1 := ω.face1
  face2 := ω.face2
  face3 := ω.face3

theorem KanComplex.reflPath2_reflPath_simplex
    (K : KanComplex) (b : K.Obj) :
    K.degen 1 0 (K.reflPath b).simplex = (K.reflPath2 (K.reflPath b)).simplex := by
  change K.degen 1 0 (K.degen 0 0 b) = K.degen 1 1 (K.degen 0 0 b)
  symm
  simpa using! (K.degen_degen 0 b (i := 0) (j := 0) (by omega) (by omega))

def KanComplex.reflPath3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) : K.Path3 α α := by
  refine
    { simplex := K.degen 2 1 α.simplex
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · calc
      K.face 2 0 (K.degen 2 1 α.simplex)
          = K.degen 1 0 (K.face 1 0 α.simplex) := by
              simpa using! (K.face_degen_lt 1 α.simplex (i := 0) (j := 1) (by omega) (by omega))
      _ = K.degen 1 0 (K.reflPath b).simplex := by rw [α.face0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := K.reflPath2_reflPath_simplex b
  · simpa using! (K.face_degen_eq 1 α.simplex (i := 1) (by omega))
  · simpa using! (K.face_degen_succ 1 α.simplex (i := 1) (by omega))
  · calc
      K.face 2 3 (K.degen 2 1 α.simplex)
          = K.degen 1 1 (K.face 1 2 α.simplex) := by
              simpa using! (K.face_degen_gt 1 α.simplex (i := 3) (j := 1) (by omega) (by omega))
      _ = K.degen 1 1 p.simplex := by rw [α.face2]
      _ = (K.reflPath2 p).simplex := rfl

def KanComplex.transPath3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} {α β γ : K.Path2 p q}
    (η : K.Path3 α β) (θ : K.Path3 β γ) : K.Path3 α γ := by
  let ε := K.reflPath3 (K.reflPath2 (K.reflPath b))
  let ρ := K.reflPath3 (K.reflPath2 p)
  let Λ : Horn K.toSimplicialSet 3 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then θ.simplex
        else if h3 : i = 3 then η.simplex
        else ρ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! θ.face0.trans ε.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using! η.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using! ρ.face0.trans ε.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using! η.face1.trans θ.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using! ρ.face1.trans θ.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! ρ.face3.trans η.face3.symm }
  refine
    { simplex := K.face 3 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 0 (K.fill Λ)) := by
              simpa using! (K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := ε.face1
  · have h1 : K.face 3 1 (K.fill Λ) = θ.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using! (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 θ.simplex := by rw [h1]
      _ = γ.simplex := θ.face1
  · have h3 : K.face 3 3 (K.fill Λ) = η.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 η.simplex := by rw [h3]
      _ = α.simplex := η.face2
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ) (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p).simplex := ρ.face2

def KanComplex.symmPath3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} {α β : K.Path2 p q}
    (η : K.Path3 α β) : K.Path3 β α := by
  let ε := K.reflPath3 (K.reflPath2 (K.reflPath b))
  let ρ := K.reflPath3 α
  let rp := K.reflPath3 (K.reflPath2 p)
  let Λ : Horn K.toSimplicialSet 3 1 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h2 : i = 2 then ρ.simplex
        else if h3 : i = 3 then η.simplex
        else rp.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h02 | hrest
        · rcases h02 with ⟨rfl, rfl⟩
          simpa using! ρ.face0.trans ε.face1.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using! η.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using! rp.face0.trans ε.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using! η.face2.trans ρ.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using! rp.face2.trans ρ.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! rp.face3.trans η.face3.symm }
  refine
    { simplex := K.face 3 1 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 1 (K.fill Λ))
          = K.face 2 0 (K.face 3 0 (K.fill Λ)) := by
              simpa using! (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := ε.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h2]
      _ = α.simplex := ρ.face1
  · have h3 : K.face 3 3 (K.fill Λ) = η.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 η.simplex := by rw [h3]
      _ = β.simplex := η.face1
  · have h4 : K.face 3 4 (K.fill Λ) = rp.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ) (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 rp.simplex := by rw [h4]
      _ = (K.reflPath2 p).simplex := rp.face1

def KanComplex.symmTetrahedron (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      (K.symmPath2 α).toTriangle
      (K.reflPath2 p).toTriangle
      α.toTriangle := by
  let ε := K.reflPath2 (K.reflPath b)
  let ρ := K.reflPath2 p
  let Λ : Horn K.toSimplicialSet 2 1 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex else if h2 : i = 2 then ρ.simplex else α.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
          omega
        rcases hij_cases with h02 | h03 | h23
        · rcases h02 with ⟨rfl, rfl⟩
          simpa using! ρ.face0.trans ε.face1.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using! α.face0.trans ε.face2.symm
        · rcases h23 with ⟨rfl, rfl⟩
          simpa using! α.face2.trans ρ.face2.symm }
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · change K.face 2 1 (K.fill Λ) = (K.symmPath2 α).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 2) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)

def KanComplex.triangleComparisonTetrahedron (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    K.Tetrahedron
      (K.reflPath2 q).toTriangle
      (K.trianglePath2 τ₁ τ₂).toTriangle
      τ₂
      τ₁ := by
  let Λ := K.triangleComparisonHorn τ₁ τ₂
  refine
    { simplex := K.triangleComparisonSimplex τ₁ τ₂
      face0 := ?_
      face1 := rfl
      face2 := ?_
      face3 := ?_ }
  · simpa [KanComplex.triangleComparisonSimplex, KanComplex.triangleComparisonHorn, Λ] using!
      (K.fill_spec Λ (i := 0) (by omega) (by omega))
  · simpa [KanComplex.triangleComparisonSimplex, KanComplex.triangleComparisonHorn, Λ] using!
      (K.fill_spec Λ (i := 2) (by omega) (by omega))
  · simpa [KanComplex.triangleComparisonSimplex, KanComplex.triangleComparisonHorn, Λ] using!
      (K.fill_spec Λ (i := 3) (by omega) (by omega))

def KanComplex.reflTriangleTetrahedron (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m : K.PathSpace a c} {q : K.PathSpace b c}
    (τ : K.Triangle p m q) :
    K.Tetrahedron
      (K.reflPath2 q).toTriangle
      (K.reflPath2 m).toTriangle
      τ
      τ := by
  refine
    { simplex := K.degen 2 2 τ.simplex
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · calc
      K.face 2 0 (K.degen 2 2 τ.simplex)
          = K.degen 1 1 (K.face 1 0 τ.simplex) := by
              simpa using! (K.face_degen_lt 1 τ.simplex (i := 0) (j := 2) (by omega) (by omega))
      _ = K.degen 1 1 q.simplex := by rw [τ.face0]
      _ = (K.reflPath2 q).toTriangle.simplex := rfl
  · calc
      K.face 2 1 (K.degen 2 2 τ.simplex)
          = K.degen 1 1 (K.face 1 1 τ.simplex) := by
              simpa using! (K.face_degen_lt 1 τ.simplex (i := 1) (j := 2) (by omega) (by omega))
      _ = K.degen 1 1 m.simplex := by rw [τ.face1]
      _ = (K.reflPath2 m).toTriangle.simplex := rfl
  · simpa using! (K.face_degen_eq 1 τ.simplex (i := 2) (by omega))
  · simpa using! (K.face_degen_succ 1 τ.simplex (i := 2) (by omega))

def KanComplex.tetrahedronPath3Horn (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) :
    Horn K.toSimplicialSet 3 1 :=
  let ε := (K.reflPath3 γ).toTetrahedron
  let ρ := K.reflTriangleTetrahedron τ3
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then ε.simplex
      else if h2 : i = 2 then ω₂.simplex
      else if h3 : i = 3 then ω₁.simplex
      else ρ.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases :
          (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
            (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
        omega
      rcases hij_cases with h02 | hrest
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using! ω₂.face0.trans ε.face1.symm
      · rcases hrest with h03 | hrest
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using! ω₁.face0.trans ε.face2.symm
        · rcases hrest with h04 | hrest
          · rcases h04 with ⟨rfl, rfl⟩
            simpa using! ρ.face0.trans ε.face3.symm
          · rcases hrest with h23 | hrest
            · rcases h23 with ⟨rfl, rfl⟩
              simpa using! ω₁.face2.trans ω₂.face2.symm
            · rcases hrest with h24 | h34
              · rcases h24 with ⟨rfl, rfl⟩
                simpa using! ρ.face2.trans ω₂.face3.symm
              · rcases h34 with ⟨rfl, rfl⟩
                simpa using! ρ.face3.trans ω₁.face3.symm }

def KanComplex.tetrahedronPath3Simplex (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) : K.Simplex 4 :=
  K.fill (K.tetrahedronPath3Horn ω₁ ω₂)

def KanComplex.tetrahedronPath3 (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) :
    K.Path3 α β := by
  let Λ := K.tetrahedronPath3Horn ω₁ ω₂
  let ε := (K.reflPath3 γ).toTetrahedron
  let ρ := K.reflTriangleTetrahedron τ3
  refine
    { simplex := K.face 3 1 (K.tetrahedronPath3Simplex ω₁ ω₂)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.tetrahedronPath3Simplex ω₁ ω₂) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 1 (K.tetrahedronPath3Simplex ω₁ ω₂))
          = K.face 2 0 (K.face 3 0 (K.tetrahedronPath3Simplex ω₁ ω₂)) := by
              simpa using!
                (K.face_face 2 (K.tetrahedronPath3Simplex ω₁ ω₂)
                  (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath c)).simplex := ε.face0
  · have h2 : K.face 3 2 (K.tetrahedronPath3Simplex ω₁ ω₂) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.tetrahedronPath3Simplex ω₁ ω₂))
          = K.face 2 1 (K.face 3 2 (K.tetrahedronPath3Simplex ω₁ ω₂)) := by
              symm
              simpa using!
                (K.face_face 2 (K.tetrahedronPath3Simplex ω₁ ω₂)
                  (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω₂.simplex := by rw [h2]
      _ = β.simplex := ω₂.face1
  · have h3 : K.face 3 3 (K.tetrahedronPath3Simplex ω₁ ω₂) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 1 (K.tetrahedronPath3Simplex ω₁ ω₂))
          = K.face 2 1 (K.face 3 3 (K.tetrahedronPath3Simplex ω₁ ω₂)) := by
              symm
              simpa using!
                (K.face_face 2 (K.tetrahedronPath3Simplex ω₁ ω₂)
                  (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h3]
      _ = α.simplex := ω₁.face1
  · have h4 : K.face 3 4 (K.tetrahedronPath3Simplex ω₁ ω₂) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.tetrahedronPath3Simplex ω₁ ω₂))
          = K.face 2 1 (K.face 3 4 (K.tetrahedronPath3Simplex ω₁ ω₂)) := by
              symm
              simpa using!
                (K.face_face 2 (K.tetrahedronPath3Simplex ω₁ ω₂)
                  (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p02).simplex := ρ.face1

def KanComplex.tetrahedronFace0Path3 (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ₁ γ₂ : K.Path2 p12 p13} {α : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ₁.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ₂.toTriangle α.toTriangle τ2 τ3) :
    K.Path3 γ₁ γ₂ := by
  let ε := (K.reflPath3 α).toTetrahedron
  let ρ := K.reflTriangleTetrahedron τ3
  let Λ : Horn K.toSimplicialSet 3 0 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h1 : i = 1 then ε.simplex
        else if h2 : i = 2 then ω₂.simplex
        else if h3 : i = 3 then ω₁.simplex
        else ρ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
              (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h12 | hrest
        · rcases h12 with ⟨rfl, rfl⟩
          simpa using! ω₂.face1.trans ε.face1.symm
        · rcases hrest with h13 | hrest
          · rcases h13 with ⟨rfl, rfl⟩
            simpa using! ω₁.face1.trans ε.face2.symm
          · rcases hrest with h14 | hrest
            · rcases h14 with ⟨rfl, rfl⟩
              simpa using! ρ.face1.trans ε.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using! ω₁.face2.trans ω₂.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using! ρ.face2.trans ω₂.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! ρ.face3.trans ω₁.face3.symm }
  refine
    { simplex := K.face 3 0 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h1 : K.face 3 1 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 1 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h1]
      _ = (K.reflPath2 (K.reflPath c)).simplex := ε.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 0 ω₂.simplex := by rw [h2]
      _ = γ₂.simplex := ω₂.face0
  · have h3 : K.face 3 3 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 0 ω₁.simplex := by rw [h3]
      _ = γ₁.simplex := ω₁.face0
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 3) (by omega) (by omega))
      _ = K.face 2 0 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p12).simplex := ρ.face0

def KanComplex.tetrahedronFrontPath3 (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ₁ γ₂ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (κ : K.Path3 γ₁ γ₂)
    (ω₁ : K.Tetrahedron γ₁.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ₂.toTriangle β.toTriangle τ2 τ3) :
    K.Path3 α β := by
  let ρ := K.reflTriangleTetrahedron τ3
  let Λ : Horn K.toSimplicialSet 3 1 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then κ.toTetrahedron.simplex
        else if h2 : i = 2 then ω₂.simplex
        else if h3 : i = 3 then ω₁.simplex
        else ρ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h02 | hrest
        · rcases h02 with ⟨rfl, rfl⟩
          simpa using! ω₂.face0.trans κ.toTetrahedron.face1.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using! ω₁.face0.trans κ.toTetrahedron.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using! ρ.face0.trans κ.toTetrahedron.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using! ω₁.face2.trans ω₂.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using! ρ.face2.trans ω₂.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! ρ.face3.trans ω₁.face3.symm }
  refine
    { simplex := K.face 3 1 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = κ.toTetrahedron.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 1 (K.fill Λ))
          = K.face 2 0 (K.face 3 0 (K.fill Λ)) := by
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 κ.toTetrahedron.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath c)).simplex := κ.toTetrahedron.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω₂.simplex := by rw [h2]
      _ = β.simplex := ω₂.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h3]
      _ = α.simplex := ω₁.face1
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p02).simplex := ρ.face1

def KanComplex.tetrahedronReplaceFace1 (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c}
    {p02 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (Κ : K.Path3 α β)
    (ω : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3) :
    K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3 := by
  let ε := (K.reflPath3 γ).toTetrahedron
  let ρ := K.reflTriangleTetrahedron τ3
  let Λ : Horn K.toSimplicialSet 3 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then Κ.toTetrahedron.simplex
        else if h3 : i = 3 then ω.simplex
        else ρ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! Κ.toTetrahedron.face0.trans ε.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using! ω.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using! ρ.face0.trans ε.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using! ω.face1.trans Κ.toTetrahedron.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using! ρ.face1.trans Κ.toTetrahedron.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! ρ.face3.trans ω.face3.symm }
  refine
    { simplex := K.face 3 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 0 (K.fill Λ)) := by
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ = γ.toTriangle.simplex := ε.face1
  · have h1 : K.face 3 1 (K.fill Λ) = Κ.toTetrahedron.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 Κ.toTetrahedron.simplex := by rw [h1]
      _ = β.toTriangle.simplex := Κ.toTetrahedron.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω.simplex := by rw [h3]
      _ = τ2.simplex := ω.face2
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h4]
      _ = τ3.simplex := ρ.face2

def KanComplex.associatorTetrahedron (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q r)).toTriangle
      (K.associatorPath2 p q r).toTriangle
      (K.compTriangle p (K.compPath q r))
      (K.assocTriangle p q r) :=
  K.triangleComparisonTetrahedron
    (K.assocTriangle p q r)
    (K.compTriangle p (K.compPath q r))

def KanComplex.whiskerRightTetrahedron (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Tetrahedron
      (K.reflPath2 r).toTriangle
      (K.whiskerRightPath2 α r).toTriangle
      (K.compTriangle q r)
      (K.whiskerRightTriangle α r) :=
  K.triangleComparisonTetrahedron (K.whiskerRightTriangle α r) (K.compTriangle q r)

def KanComplex.whiskerLeftTetrahedron (K : KanComplex) {x a b : K.Obj}
    (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Tetrahedron
      α.toTriangle
      (K.whiskerLeftPath2 r α).toTriangle
      (K.compTriangle r q)
      (K.compTriangle r p) := by
  let Λ := K.whiskerLeftHorn r α
  refine
    { simplex := K.whiskerLeftSimplex r α
      face0 := ?_
      face1 := rfl
      face2 := ?_
      face3 := ?_ }
  · simpa [KanComplex.whiskerLeftSimplex, KanComplex.whiskerLeftHorn, Λ] using!
      (K.fill_spec Λ (i := 0) (by omega) (by omega))
  · simpa [KanComplex.whiskerLeftSimplex, KanComplex.whiskerLeftHorn, Λ] using!
      (K.fill_spec Λ (i := 2) (by omega) (by omega))
  · simpa [KanComplex.whiskerLeftSimplex, KanComplex.whiskerLeftHorn, Λ] using!
      (K.fill_spec Λ (i := 3) (by omega) (by omega))

def KanComplex.whiskerRightTriangleFillerTetrahedron (K : KanComplex)
    {a b c : K.Obj} {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Tetrahedron
      (K.sourceDegenerateTriangle r)
      (K.compTriangle p r)
      (K.whiskerRightTriangle α r)
      (K.symmPath2 α).toTriangle := by
  let αinv := K.symmPath2 α
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then (K.sourceDegenerateTriangle r).simplex
        else if h1 : i = 1 then (K.compTriangle p r).simplex
        else αinv.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
          omega
        rcases hij_cases with h01 | h03 | h13
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle p r).face0.trans
            (K.sourceDegenerateTriangle r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using! αinv.face0.trans (K.sourceDegenerateTriangle r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using! αinv.face1.trans (K.compTriangle p r).face2.symm }
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 1) (by omega) (by omega)
  · change K.face 2 2 (K.fill Λ) = (K.whiskerRightTriangle α r).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)

def KanComplex.assocTriangleFillerTetrahedron (K : KanComplex)
    {a b c d : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Tetrahedron
      (K.compTriangle q r)
      (K.compTriangle (K.compPath p q) r)
      (K.assocTriangle p q r)
      (K.compTriangle p q) := by
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then (K.compTriangle q r).simplex
        else if h1 : i = 1 then (K.compTriangle (K.compPath p q) r).simplex
        else (K.compTriangle p q).simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
          omega
        rcases hij_cases with h01 | h03 | h13
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle (K.compPath p q) r).face0.trans
            (K.compTriangle q r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle p q).face0.trans
            (K.compTriangle q r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using! (K.compTriangle p q).face1.trans
            (K.compTriangle (K.compPath p q) r).face2.symm }
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 1) (by omega) (by omega)
  · change K.face 2 2 (K.fill Λ) = (K.assocTriangle p q r).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)

def KanComplex.whiskerLeftCompHorn (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 1 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then (K.compTriangle r s).simplex
      else if h2 : i = 2 then (K.compTriangle q (K.compPath r s)).simplex
      else (K.compTriangle q r).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle q (K.compPath r s)).face0.trans
          (K.compTriangle r s).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle q r).face0.trans
          (K.compTriangle r s).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle q r).face2.trans
          (K.compTriangle q (K.compPath r s)).face2.symm }

def KanComplex.whiskerLeftCompTriangle (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Triangle
      (K.compPath q r)
      (K.compPath q (K.compPath r s))
      s := by
  let Λ := K.whiskerLeftCompHorn q r s
  refine
    { simplex := K.face 2 1 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle r s).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ))
          = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using!
                (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.compTriangle r s).simplex := by rw [h0]
      _ = s.simplex := (K.compTriangle r s).face0
  · have h2 : K.face 2 2 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := by rw [h2]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle q r).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q r).simplex := by rw [h3]
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1

def KanComplex.whiskerLeftCompTriangleFillerTetrahedron (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.compTriangle r s)
      (K.whiskerLeftCompTriangle q r s)
      (K.compTriangle q (K.compPath r s))
      (K.compTriangle q r) := by
  let Λ := K.whiskerLeftCompHorn q r s
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · change K.face 2 1 (K.fill Λ) = (K.whiskerLeftCompTriangle q r s).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 2) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)

def KanComplex.pentagonWhiskerFrontPath2 (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Path2
      (K.compPath q (K.compPath r s))
      (K.compPath (K.compPath q r) s) :=
  K.trianglePath2
    (K.whiskerLeftCompTriangle q r s)
    (K.compTriangle (K.compPath q r) s)

def KanComplex.pentagonFrontComparisonTetrahedron (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 s).toTriangle
      (K.trianglePath2
        (K.compTriangle q (K.compPath r s))
        (K.assocTriangle q r s)).toTriangle
      (K.compTriangle (K.compPath q r) s)
      (K.whiskerLeftCompTriangle q r s) := by
  let ε := K.reflTriangleTetrahedron (K.compTriangle r s)
  let ω₂ := K.triangleComparisonTetrahedron
    (K.compTriangle q (K.compPath r s))
    (K.assocTriangle q r s)
  let ω₁ := K.assocTriangleFillerTetrahedron q r s
  let ρ := K.whiskerLeftCompTriangleFillerTetrahedron q r s
  let Λ : Horn K.toSimplicialSet 3 1 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h2 : i = 2 then ω₂.simplex
        else if h3 : i = 3 then ω₁.simplex
        else ρ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h02 | hrest
        · rcases h02 with ⟨rfl, rfl⟩
          simpa using! ω₂.face0.trans ε.face1.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using! ω₁.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using! ρ.face0.trans ε.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using! ω₁.face2.trans ω₂.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using! ρ.face2.trans ω₂.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! ρ.face3.trans ω₁.face3.symm }
  refine
    { simplex := K.face 3 1 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 1 (K.fill Λ))
          = K.face 2 0 (K.face 3 0 (K.fill Λ)) := by
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h0]
      _ = (K.reflPath2 s).toTriangle.simplex := ε.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω₂.simplex := by rw [h2]
      _ =
        (K.trianglePath2
          (K.compTriangle q (K.compPath r s))
          (K.assocTriangle q r s)).toTriangle.simplex := ω₂.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h3]
      _ = (K.compTriangle (K.compPath q r) s).simplex := ω₁.face1
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using!
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h4]
      _ = (K.whiskerLeftCompTriangle q r s).simplex := ρ.face1

def KanComplex.pentagonWhiskerFrontComparisonPath3 (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Path3
      (K.pentagonWhiskerFrontPath2 q r s)
      (K.trianglePath2
        (K.compTriangle q (K.compPath r s))
        (K.assocTriangle q r s)) :=
  K.tetrahedronPath3
    (K.triangleComparisonTetrahedron
      (K.whiskerLeftCompTriangle q r s)
      (K.compTriangle (K.compPath q r) s))
    (K.pentagonFrontComparisonTetrahedron q r s)

def KanComplex.symmReflPath2BridgeTetrahedron (K : KanComplex)
    {a b : K.Obj} (p : K.PathSpace a b) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      (K.reflPath2 p).toTriangle
      (K.symmPath2 (K.reflPath2 p)).toTriangle
      (K.reflPath2 p).toTriangle :=
  (K.tetrahedronPath3
    (K.symmTetrahedron (K.reflPath2 p))
    (K.reflTriangleTetrahedron (K.reflPath2 p).toTriangle)).toTetrahedron

def KanComplex.trianglePath2SymmAuxTetrahedron (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    K.Tetrahedron
      (K.symmPath2 (K.reflPath2 q)).toTriangle
      (K.symmPath2 (K.trianglePath2 τ₁ τ₂)).toTriangle
      τ₁
      τ₂ := by
  let σ := K.symmTetrahedron (K.reflPath2 q)
  let ω := K.symmTetrahedron (K.trianglePath2 τ₁ τ₂)
  let ρ := K.reflTriangleTetrahedron τ₁
  let κ := K.triangleComparisonTetrahedron τ₁ τ₂
  let Λ : Horn K.toSimplicialSet 3 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then σ.simplex
        else if h1 : i = 1 then ω.simplex
        else if h3 : i = 3 then ρ.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! ω.face0.trans σ.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using! ρ.face0.trans σ.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using! κ.face0.trans σ.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using! ρ.face1.trans ω.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using! κ.face1.trans ω.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! κ.face3.trans ρ.face3.symm }
  refine
    { simplex := K.face 3 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = σ.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 0 (K.fill Λ)) := by
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 σ.simplex := by rw [h0]
      _ = (K.symmPath2 (K.reflPath2 q)).toTriangle.simplex := σ.face1
  · have h1 : K.face 3 1 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω.simplex := by rw [h1]
      _ = (K.symmPath2 (K.trianglePath2 τ₁ τ₂)).toTriangle.simplex := ω.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h3]
      _ = τ₁.simplex := ρ.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = τ₂.simplex := κ.face2

def KanComplex.trianglePath2SymmPath3 (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    K.Path3
      (K.trianglePath2 τ₂ τ₁)
      (K.symmPath2 (K.trianglePath2 τ₁ τ₂)) :=
  K.symmPath3
    (K.tetrahedronFrontPath3
      ((K.symmReflPath2BridgeTetrahedron q).toPath3)
      (K.trianglePath2SymmAuxTetrahedron τ₁ τ₂)
      (K.triangleComparisonTetrahedron τ₂ τ₁))

def KanComplex.pentagonFrontSymmAssociatorPath3 (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Path3
      (K.trianglePath2
        (K.compTriangle q (K.compPath r s))
        (K.assocTriangle q r s))
      (K.symmPath2 (K.associatorPath2 q r s)) :=
  K.trianglePath2SymmPath3
    (K.assocTriangle q r s)
    (K.compTriangle q (K.compPath r s))

def KanComplex.pentagonWhiskerFrontSymmAssociatorPath3 (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Path3
      (K.pentagonWhiskerFrontPath2 q r s)
      (K.symmPath2 (K.associatorPath2 q r s)) := by
  exact K.transPath3
    (K.pentagonWhiskerFrontComparisonPath3 q r s)
    (K.pentagonFrontSymmAssociatorPath3 q r s)

def KanComplex.whiskerLeftWhiskerRightMidRightCandidateTetrahedron
    (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron
      (K.whiskerLeftWhiskerRightMidRightFrontPath2 α η δ).toTriangle
      (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle := by
  let Λ := K.whiskerLeftWhiskerRightMidRightHorn α η δ
  refine
    { simplex := K.whiskerLeftWhiskerRightMidRightSimplex α η δ
      face0 := rfl
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa [KanComplex.whiskerLeftWhiskerRightMidRightSimplex, Λ] using!
      (K.fill_spec Λ (i := 1) (by omega) (by omega))
  · simpa [KanComplex.whiskerLeftWhiskerRightMidRightSimplex, Λ] using!
      (K.fill_spec Λ (i := 2) (by omega) (by omega))
  · simpa [KanComplex.whiskerLeftWhiskerRightMidRightSimplex, Λ] using!
      (K.fill_spec Λ (i := 3) (by omega) (by omega))

def KanComplex.whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3
    (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d)
    (hRight :
      K.Path3
        (K.trianglePath2
          (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
          (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
        (K.symmPath2 (K.associatorPath2 α γ δ))) :
    K.Path3
      (K.whiskerLeftWhiskerRightMidRightFrontPath2 α η δ)
      (K.reflPath2 (K.reflPath d)) := by
  let M := K.whiskerLeftWhiskerRightMidPath2 α η δ
  let W := K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ
  let Ω :=
    K.tetrahedronReplaceFace1 hRight
      (K.triangleComparisonTetrahedron M.toTriangle W.toTriangle)
  simpa [M, W] using!
    (K.tetrahedronFace0Path3
      (K.whiskerLeftWhiskerRightMidRightCandidateTetrahedron α η δ)
      Ω)

def KanComplex.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron
    (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d)
    (Ω :
      K.Tetrahedron
        (K.reflPath2 (K.reflPath d)).toTriangle
        (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
        (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
        (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle) :
    K.Path3
      (K.trianglePath2
        (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
        (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
      (K.pentagonWhiskerFrontPath2 α γ δ) := by
  let M := K.whiskerLeftWhiskerRightMidPath2 α η δ
  let W := K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ
  let Ω' :=
    K.tetrahedronReplaceFace1
      (K.symmPath3 (K.pentagonWhiskerFrontSymmAssociatorPath3 α γ δ))
      Ω
  simpa [M, W] using!
    (K.tetrahedronPath3
      (K.triangleComparisonTetrahedron M.toTriangle W.toTriangle)
      Ω')

def KanComplex.whiskerLeftWhiskerRightMidHornExact (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    Horn K.toSimplicialSet 2 1 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then (K.whiskerRightPath2 η δ).simplex
      else if h2 : i = 2 then (K.compTriangle α (K.compPath γ δ)).simplex
      else (K.assocTriangle α β δ).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using! (K.compTriangle α (K.compPath γ δ)).face0.trans
          (K.whiskerRightPath2 η δ).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using! (K.assocTriangle α β δ).face0.trans
          (K.whiskerRightPath2 η δ).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using! (K.assocTriangle α β δ).face2.trans
          (K.compTriangle α (K.compPath γ δ)).face2.symm }

def KanComplex.whiskerLeftWhiskerRightMidFillerTetrahedronExact (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron
      (K.whiskerRightPath2 η δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
      (K.compTriangle α (K.compPath γ δ))
      (K.assocTriangle α β δ) := by
  let Λ := K.whiskerLeftWhiskerRightMidHornExact α η δ
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · change K.face 2 1 (K.fill Λ) = (K.whiskerLeftWhiskerRightMidPath2 α η δ).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 2) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)

def KanComplex.reverseParallelTetrahedron (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b}
    {l m : K.PathSpace a c} {q r : K.PathSpace b c}
    {η : K.Path2 q r} {ηinv : K.Path2 r q} {θ : K.Path2 l m}
    {τ₁ : K.Triangle p l q} {τ₂ : K.Triangle p m r}
    (κ : K.Tetrahedron η.toTriangle θ.toTriangle τ₂ τ₁)
    (σ : K.Tetrahedron (K.reflPath2 (K.reflPath c)).toTriangle ηinv.toTriangle
      (K.reflPath2 q).toTriangle η.toTriangle) :
    K.Tetrahedron ηinv.toTriangle (K.symmPath2 θ).toTriangle τ₁ τ₂ := by
  let ω := K.symmTetrahedron θ
  let ρ := K.reflTriangleTetrahedron τ₁
  let Λ : Horn K.toSimplicialSet 3 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then σ.simplex
        else if h1 : i = 1 then ω.simplex
        else if h3 : i = 3 then ρ.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using! ω.face0.trans σ.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using! ρ.face0.trans σ.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using! κ.face0.trans σ.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using! ρ.face1.trans ω.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using! κ.face1.trans ω.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using! κ.face3.trans ρ.face3.symm }
  refine
    { simplex := K.face 3 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = σ.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 0 (K.fill Λ)) := by
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 σ.simplex := by rw [h0]
      _ = ηinv.toTriangle.simplex := σ.face1
  · have h1 : K.face 3 1 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω.simplex := by rw [h1]
      _ = (K.symmPath2 θ).toTriangle.simplex := ω.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h3]
      _ = τ₁.simplex := ρ.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using! (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = τ₂.simplex := κ.face2

def fillFourMixed (K : KanComplex) (m : Nat) (hm : m≤4)
    (facets : Nat → K.Simplex 3)
    (compat : ∀ i j, i≤4 → j≤4 → i≠m → j≠m → i<j →
      K.face 2 i (facets j) = K.face 2 (j-1) (facets i)) :
    {w : K.Simplex 4 // ∀ j, j≤4 → j≠m → K.face 3 j w = facets j} := by
  let Λ : Horn K.toSimplicialSet 3 m :=
    ⟨hm,fun i _ => facets i,by
      intro i j hi hj hmi hmj hij
      exact compat i j hi hj hmi hmj hij⟩
  exact ⟨K.fill Λ,fun j hj h => K.fill_spec Λ (i:=j) hj h⟩

def KanComplex.mixedTransportFirst (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.whiskerRightTriangle η δ)
      (K.whiskerRightTriangle (K.whiskerLeftPath2 α η) δ)
      (K.assocTriangle α β δ)
      (K.compTriangle α γ) := by
  let A := K.whiskerRightTriangleFillerTetrahedron η δ
  let B := K.whiskerRightTriangleFillerTetrahedron (K.whiskerLeftPath2 α η) δ
  let C := K.assocTriangleFillerTetrahedron α β δ
  let D := K.reverseParallelTetrahedron (K.whiskerLeftTetrahedron α η) (K.symmTetrahedron η)
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=2 then C.simplex else D.simplex
  let F := fillFourMixed K 3 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=4) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using! B.face0.trans A.face0.symm
    · simpa [f] using! C.face0.trans A.face1.symm
    · simpa [f] using! D.face0.trans A.face3.symm
    · simpa [f] using! C.face1.trans B.face1.symm
    · simpa [f] using! D.face1.trans B.face3.symm
    · simpa [f] using! D.face2.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h1 : K.face 3 1 F.val = B.simplex := F.property 1 (by omega) (by omega)
  have h2 : K.face 3 2 F.val = C.simplex := F.property 2 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 3 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h0).trans A.face2)
  · exact (K.face_face 2 F.val (i:=1) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h1).trans B.face2)
  · exact (K.face_face 2 F.val (i:=2) (j:=2) (by omega) (by omega)).trans
      ((congrArg (K.face 2 2) h2).trans C.face2)
  · exact (K.face_face 2 F.val (i:=3) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 3) h4).trans D.face3)

def KanComplex.mixedTransportSecond (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.whiskerRightPath2 η δ).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.assocTriangle α γ δ)
      (K.assocTriangle α β δ) := by
  let A := K.whiskerRightTetrahedron η δ
  let B := K.whiskerRightTetrahedron (K.whiskerLeftPath2 α η) δ
  let C := K.assocTriangleFillerTetrahedron α γ δ
  let D := K.mixedTransportFirst α η δ
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourMixed K 2 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨ (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using! B.face0.trans A.face0.symm
    · simpa [f] using! C.face0.trans A.face2.symm
    · simpa [f] using! D.face0.trans A.face3.symm
    · simpa [f] using! C.face1.trans B.face2.symm
    · simpa [f] using! D.face1.trans B.face3.symm
    · simpa [f] using! D.face3.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h1 : K.face 3 1 F.val = B.simplex := F.property 1 (by omega) (by omega)
  have h3 : K.face 3 3 F.val = C.simplex := F.property 3 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 2 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=1) (by omega) (by omega)).trans
      ((congrArg (K.face 2 1) h0).trans A.face1)
  · exact (K.face_face 2 F.val (i:=1) (j:=1) (by omega) (by omega)).trans
      ((congrArg (K.face 2 1) h1).trans B.face1)
  · exact (K.face_face 2 F.val (i:=2) (j:=2) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 2) h3).trans C.face2)
  · exact (K.face_face 2 F.val (i:=2) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 2) h4).trans D.face2)

def KanComplex.mixedTransportThird (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
      (K.associatorPath2 α γ δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle := by
  let A := K.reflTriangleTetrahedron (K.whiskerRightPath2 η δ).toTriangle
  let B := K.associatorTetrahedron α γ δ
  let C := K.whiskerLeftWhiskerRightMidFillerTetrahedronExact α η δ
  let D := K.mixedTransportSecond α η δ
  let f (i : Nat) := if i=0 then A.simplex else if i=2 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFourMixed K 1 (by omega) f (by
    intro i j hi hj hn hnj hij
    have e : (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨ (i=2 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using! B.face0.trans A.face1.symm
    · simpa [f] using! C.face0.trans A.face2.symm
    · simpa [f] using! D.face0.trans A.face3.symm
    · simpa [f] using! C.face2.trans B.face2.symm
    · simpa [f] using! D.face2.trans B.face3.symm
    · simpa [f] using! D.face3.trans C.face3.symm)
  have h0 : K.face 3 0 F.val = A.simplex := F.property 0 (by omega) (by omega)
  have h2 : K.face 3 2 F.val = B.simplex := F.property 2 (by omega) (by omega)
  have h3 : K.face 3 3 F.val = C.simplex := F.property 3 (by omega) (by omega)
  have h4 : K.face 3 4 F.val = D.simplex := F.property 4 (by omega) (by omega)
  refine ⟨K.face 3 1 F.val,?_,?_,?_,?_⟩
  · exact (K.face_face 2 F.val (i:=0) (j:=0) (by omega) (by omega)).trans
      ((congrArg (K.face 2 0) h0).trans A.face0)
  · exact (K.face_face 2 F.val (i:=1) (j:=1) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 1) h2).trans B.face1)
  · exact (K.face_face 2 F.val (i:=1) (j:=2) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 1) h3).trans C.face1)
  · exact (K.face_face 2 F.val (i:=1) (j:=3) (by omega) (by omega)).symm.trans
      ((congrArg (K.face 2 1) h4).trans D.face1)

def KanComplex.mixedNormalizedBoundary_native (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
      (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle :=
  K.reverseParallelTetrahedron (K.mixedTransportThird α η δ)
    (K.reflPath3 (K.reflPath2 (K.reflPath d))).toTetrahedron

def KanComplex.frontSeedFS1_native (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Path3 (K.whiskerLeftWhiskerRightMidRightFrontPath2 α η δ)
      (K.reflPath2 (K.reflPath d)) :=
  K.whiskerLeftWhiskerRightMidRightFrontPath3OfRightPath3 α η δ
    (K.transPath3
      (K.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron α η δ
        (K.mixedNormalizedBoundary_native α η δ))
      (K.pentagonWhiskerFrontSymmAssociatorPath3 α γ δ))

/-- FS1: the exact selected mixed-whiskering front loop contracts. -/
theorem PalomarNative.mixed_front_contracts (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) {q q' : K.PathSpace b c} (η : K.Path2 q q') (r : K.PathSpace c d) :
    Nonempty (K.Path3 (K.whiskerLeftWhiskerRightMidRightFrontPath2 p η r)
      (K.reflPath2 (K.reflPath d))) := ⟨K.frontSeedFS1_native p η r⟩

end NativeKan
