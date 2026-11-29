module
public import Lean
@[expose] public section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option backward.proofsInPublic true
namespace HigherLambdaModel.Lambda.ExtensionalKan
structure SimplicialSet where
  Simplex : Nat → Type
  face : (n : Nat) → Nat → Simplex (n + 1) → Simplex n
  degen : (n : Nat) → Nat → Simplex n → Simplex (n + 1)
  face_degen0_eq : ∀ (σ : Simplex 0), face 0 0 (degen 0 0 σ) = σ
  face_degen0_succ : ∀ (σ : Simplex 0), face 0 1 (degen 0 0 σ) = σ
  face_face : ∀ (n : Nat) (σ : Simplex (n + 2)) {i j : Nat}, i ≤ j → j ≤ n + 1 → face n i (face (n + 1) (j + 1) σ) = face n j (face (n + 1) i σ)
  face_degen_lt : ∀ (n : Nat) (σ : Simplex (n + 1)) {i j : Nat}, i < j → j ≤ n + 1 → face (n + 1) i (degen (n + 1) j σ) = degen n (j - 1) (face n i σ)
  face_degen_eq : ∀ (n : Nat) (σ : Simplex (n + 1)) {i : Nat}, i ≤ n + 1 → face (n + 1) i (degen (n + 1) i σ) = σ
  face_degen_succ : ∀ (n : Nat) (σ : Simplex (n + 1)) {i : Nat}, i ≤ n + 1 → face (n + 1) (i + 1) (degen (n + 1) i σ) = σ
  face_degen_gt : ∀ (n : Nat) (σ : Simplex (n + 1)) {i j : Nat}, j + 1 < i → i ≤ n + 2 → face (n + 1) i (degen (n + 1) j σ) = degen n j (face n (i - 1) σ)
  degen_degen : ∀ (n : Nat) (σ : Simplex n) {i j : Nat}, i ≤ j → j ≤ n → degen (n + 1) (j + 1) (degen n i σ) = degen (n + 1) i (degen n j σ)
abbrev SimplicialSet.Obj (S : SimplicialSet) : Type := S.Simplex 0
structure Horn (S : SimplicialSet) (n missing : Nat) where
  missing_le : missing ≤ n + 1
  facet : ∀ (i : Nat), i ≠ missing → S.Simplex n
  compatibility :
    match n with
    | 0 => True
    | m + 1 =>
        ∀ {i j : Nat} (_hi : i ≤ n + 1) (_hj : j ≤ n + 1) (hmi : i ≠ missing) (hmj : j ≠ missing), i < j → S.face m i (facet j hmj) = S.face m (j - 1) (facet i hmi)
structure KanComplex extends SimplicialSet where
  fill : ∀ {n missing : Nat}, Horn toSimplicialSet n missing → Simplex (n + 1)
  fill_spec : ∀ {n missing : Nat} (Λ : Horn toSimplicialSet n missing)
      {i : Nat} (_hi : i ≤ n + 1) (hmi : i ≠ missing),
      face n i (fill Λ) = Λ.facet i hmi
structure KanComplex.PathSpace (K : KanComplex) (a b : K.Obj) where
  simplex : K.Simplex 1
  source : K.face 0 1 simplex = a
  target : K.face 0 0 simplex = b
def KanComplex.reflPath (K : KanComplex) (a : K.Obj) : K.PathSpace a a where
  simplex := K.degen 0 0 a
  source := K.face_degen0_succ a
  target := K.face_degen0_eq a
structure KanComplex.Triangle (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (m : K.PathSpace a c) (q : K.PathSpace b c) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = q.simplex
  face1 : K.face 1 1 simplex = m.simplex
  face2 : K.face 1 2 simplex = p.simplex
structure KanComplex.Path2 (K : KanComplex) {a b : K.Obj} (p q : K.PathSpace a b) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = (K.reflPath b).simplex
  face1 : K.face 1 1 simplex = q.simplex
  face2 : K.face 1 2 simplex = p.simplex
def KanComplex.reflPath2 (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) : K.Path2 p p := by
  refine
    { simplex := K.degen 1 1 p.simplex
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · calc
      K.face 1 0 (K.degen 1 1 p.simplex) = K.degen 0 0 (K.face 0 0 p.simplex) := (K.face_degen_lt 0 p.simplex (i := 0) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.degen 0 0 b := by rw [p.target]
      _ = (K.reflPath b).simplex := rfl
  · simpa using (K.face_degen_eq 0 p.simplex (i := 1) (of_decide_eq_true rfl))
  · simpa using (K.face_degen_succ 0 p.simplex (i := 1) (of_decide_eq_true rfl))
structure KanComplex.Path3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α β : K.Path2 p q) where
  simplex : K.Simplex 3
  face0 : K.face 2 0 simplex = (K.reflPath2 (K.reflPath b)).simplex
  face1 : K.face 2 1 simplex = β.simplex
  face2 : K.face 2 2 simplex = α.simplex
  face3 : K.face 2 3 simplex = (K.reflPath2 p).simplex
def KanComplex.sourceDegenerateTriangle (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) : K.Triangle (K.reflPath a) p p := by
  refine
    { simplex := K.degen 1 0 p.simplex
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · simpa using (K.face_degen_eq 0 p.simplex (i := 0) (of_decide_eq_true rfl))
  · simpa using (K.face_degen_succ 0 p.simplex (i := 0) (of_decide_eq_true rfl))
  · calc
      K.face 1 2 (K.degen 1 0 p.simplex) = K.degen 0 0 (K.face 0 1 p.simplex) := (K.face_degen_gt 0 p.simplex (i := 2) (j := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.degen 0 0 a := by rw [p.source]
      _ = (K.reflPath a).simplex := rfl
def KanComplex.compHorn (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : Horn K.toSimplicialSet 1 1 :=
  { missing_le := of_decide_eq_true rfl
    facet := fun i _ => if h0 : i = 0 then q.simplex else p.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hi0 : i = 0 := by omega
      have hj2 : j = 2 := by omega
      subst hi0
      subst hj2
      simp
      exact p.target.trans q.source.symm }
def KanComplex.compSimplex (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : K.Simplex 2 :=
  K.fill (K.compHorn p q)
def KanComplex.compPath (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : K.PathSpace a c := by
  let Λ := K.compHorn p q
  refine
    { simplex := K.face 1 1 (K.compSimplex p q)
      source := ?_, target := ?_ }
  · have h2 : K.face 1 2 (K.compSimplex p q) = p.simplex := by
      simpa [KanComplex.compSimplex, Λ] using!
      K.fill_spec Λ (i := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 0 1 (K.face 1 1 (K.compSimplex p q)) = K.face 0 1 (K.face 1 2 (K.compSimplex p q)) := (K.face_face 0 (K.compSimplex p q) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 0 1 p.simplex := congrArg (K.face 0 1) h2
      _ = a := p.source
  · have h0 : K.face 1 0 (K.compSimplex p q) = q.simplex := by
      simpa [KanComplex.compSimplex, Λ] using!
      K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 0 0 (K.face 1 1 (K.compSimplex p q)) = K.face 0 0 (K.face 1 0 (K.compSimplex p q)) := (K.face_face 0 (K.compSimplex p q) (i := 0) (j := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 0 0 q.simplex := congrArg (K.face 0 0) h0
      _ = c := q.target
def KanComplex.compTriangle (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : K.Triangle p (K.compPath p q) q := by
  let Λ := K.compHorn p q
  refine
    { simplex := K.compSimplex p q
      face0 := ?_, face1 := rfl, face2 := ?_ }
  · simpa [KanComplex.compSimplex, Λ] using! (K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  · simpa [KanComplex.compSimplex, Λ] using! (K.fill_spec Λ (i := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
def KanComplex.transPath2 (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r) :
    K.Path2 p r := by
  let ε := K.reflPath2 (K.reflPath b)
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := of_decide_eq_true rfl
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex else if h1 : i = 1 then β.simplex else α.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
          omega
        rcases hij_cases with h01 | h03 | h13
        · rcases h01 with ⟨rfl, rfl⟩
          exact β.face0.trans ε.face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          exact α.face0.trans ε.face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          exact α.face1.trans β.face2.symm }
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = ε.simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 ε.simplex := congrArg (K.face 1 1) h0
      _ = (K.reflPath b).simplex := ε.face1
  · have h1 : K.face 2 1 (K.fill Λ) = β.simplex := K.fill_spec Λ (i := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 β.simplex := congrArg (K.face 1 1) h1
      _ = r.simplex := β.face1
  · have h3 : K.face 2 3 (K.fill Λ) = α.simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 2 α.simplex := congrArg (K.face 1 2) h3
      _ = p.simplex := α.face2
def KanComplex.symmPath2 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Path2 q p := by
  let ε := K.reflPath2 (K.reflPath b)
  let ρ := K.reflPath2 p
  let Λ : Horn K.toSimplicialSet 2 1 :=
    { missing_le := of_decide_eq_true rfl
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex else if h2 : i = 2 then ρ.simplex else α.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
          omega
        rcases hij_cases with h02 | h03 | h23
        · rcases h02 with ⟨rfl, rfl⟩
          simpa using ρ.face0.trans ε.face1.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using α.face0.trans ε.face2.symm
        · rcases h23 with ⟨rfl, rfl⟩
          simpa using α.face2.trans ρ.face2.symm }
  refine
    { simplex := K.face 2 1 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = ε.simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ)) = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 0 ε.simplex := congrArg (K.face 1 0) h0
      _ = (K.reflPath b).simplex := ε.face0
  · have h2 : K.face 2 2 (K.fill Λ) = ρ.simplex := K.fill_spec Λ (i := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 ρ.simplex := congrArg (K.face 1 1) h2
      _ = p.simplex := ρ.face1
  · have h3 : K.face 2 3 (K.fill Λ) = α.simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 α.simplex := congrArg (K.face 1 1) h3
      _ = q.simplex := α.face1
def KanComplex.triangleComparisonHorn (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    Horn K.toSimplicialSet 2 1 :=
  let ε := K.reflPath2 q
  { missing_le := of_decide_eq_true rfl
    facet := fun i _ =>
      if h0 : i = 0 then ε.simplex else if h2 : i = 2 then τ₂.simplex else τ₁.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using τ₂.face0.trans ε.face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using τ₁.face0.trans ε.face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using τ₁.face2.trans τ₂.face2.symm }
def KanComplex.triangleComparisonSimplex (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) : K.Simplex 3 :=
  K.fill (K.triangleComparisonHorn τ₁ τ₂)
def KanComplex.trianglePath2 (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {m n : K.PathSpace a c} {q : K.PathSpace b c}
    (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    K.Path2 m n := by
  let Λ := K.triangleComparisonHorn τ₁ τ₂
  refine
    { simplex := K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.triangleComparisonSimplex τ₁ τ₂) = (K.reflPath2 q).simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)) = K.face 1 0 (K.face 2 0 (K.triangleComparisonSimplex τ₁ τ₂)) := (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂) (i := 0) (j := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 0 (K.reflPath2 q).simplex := congrArg (K.face 1 0) h0
      _ = (K.reflPath c).simplex := (K.reflPath2 q).face0
  · have h2 : K.face 2 2 (K.triangleComparisonSimplex τ₁ τ₂) = τ₂.simplex := K.fill_spec Λ (i := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)) = K.face 1 1 (K.face 2 2 (K.triangleComparisonSimplex τ₁ τ₂)) := (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 1 1 τ₂.simplex := congrArg (K.face 1 1) h2
      _ = n.simplex := τ₂.face1
  · have h3 : K.face 2 3 (K.triangleComparisonSimplex τ₁ τ₂) = τ₁.simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)) = K.face 1 1 (K.face 2 3 (K.triangleComparisonSimplex τ₁ τ₂)) := (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂) (i := 1) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 1 1 τ₁.simplex := congrArg (K.face 1 1) h3
      _ = m.simplex := τ₁.face1
def KanComplex.assocTriangle (K : KanComplex) {a b c d : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) : K.Triangle p (K.compPath (K.compPath p q) r) (K.compPath q r) := by
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := of_decide_eq_true rfl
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
          simpa using (K.compTriangle (K.compPath p q) r).face0.trans (K.compTriangle q r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face0.trans (K.compTriangle q r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face1.trans (K.compTriangle (K.compPath p q) r).face2.symm }
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle q r).simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.compTriangle q r).simplex := congrArg (K.face 1 1) h0
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle (K.compPath p q) r).simplex := K.fill_spec Λ (i := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.compTriangle (K.compPath p q) r).simplex := congrArg (K.face 1 1) h1
      _ = (K.compPath (K.compPath p q) r).simplex := (K.compTriangle (K.compPath p q) r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p q).simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 2 (K.compTriangle p q).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p q).face2
def KanComplex.associatorPath2 (K : KanComplex) {a b c d : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) : K.Path2 (K.compPath (K.compPath p q) r) (K.compPath p (K.compPath q r)) :=
  K.trianglePath2 (K.assocTriangle p q r) (K.compTriangle p (K.compPath q r))
def KanComplex.whiskerRightTriangle (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Triangle q (K.compPath p r) r := by
  let αinv := K.symmPath2 α
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := of_decide_eq_true rfl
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
          simpa using (K.compTriangle p r).face0.trans (K.sourceDegenerateTriangle r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using αinv.face0.trans (K.sourceDegenerateTriangle r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using αinv.face1.trans (K.compTriangle p r).face2.symm }
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.sourceDegenerateTriangle r).simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.sourceDegenerateTriangle r).simplex := congrArg (K.face 1 1) h0
      _ = r.simplex := (K.sourceDegenerateTriangle r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle p r).simplex := K.fill_spec Λ (i := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.compTriangle p r).simplex := congrArg (K.face 1 1) h1
      _ = (K.compPath p r).simplex := (K.compTriangle p r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = αinv.simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 2 αinv.simplex := congrArg (K.face 1 2) h3
      _ = q.simplex := αinv.face2
def KanComplex.whiskerRightPath2 (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Path2 (K.compPath p r) (K.compPath q r) :=
  K.trianglePath2 (K.whiskerRightTriangle α r) (K.compTriangle q r)
def KanComplex.whiskerLeftHorn (K : KanComplex) {x a b : K.Obj} (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) : Horn K.toSimplicialSet 2 1 :=
  { missing_le := of_decide_eq_true rfl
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
        simpa using (K.compTriangle r q).face0.trans α.face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle r p).face0.trans α.face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle r p).face2.trans (K.compTriangle r q).face2.symm }
def KanComplex.whiskerLeftSimplex (K : KanComplex) {x a b : K.Obj} (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) : K.Simplex 3 :=
  K.fill (K.whiskerLeftHorn r α)
def KanComplex.whiskerLeftPath2 (K : KanComplex) {x a b : K.Obj} (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) : K.Path2 (K.compPath r p) (K.compPath r q) := by
  let Λ := K.whiskerLeftHorn r α
  refine
    { simplex := K.face 2 1 (K.whiskerLeftSimplex r α)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.whiskerLeftSimplex r α) = α.simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 1 (K.whiskerLeftSimplex r α)) = K.face 1 0 (K.face 2 0 (K.whiskerLeftSimplex r α)) := (K.face_face 1 (K.whiskerLeftSimplex r α) (i := 0) (j := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 0 α.simplex := congrArg (K.face 1 0) h0
      _ = (K.reflPath b).simplex := α.face0
  · have h2 : K.face 2 2 (K.whiskerLeftSimplex r α) = (K.compTriangle r q).simplex := K.fill_spec Λ (i := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 1 (K.whiskerLeftSimplex r α)) = K.face 1 1 (K.face 2 2 (K.whiskerLeftSimplex r α)) := (K.face_face 1 (K.whiskerLeftSimplex r α) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 1 1 (K.compTriangle r q).simplex := congrArg (K.face 1 1) h2
      _ = (K.compPath r q).simplex := (K.compTriangle r q).face1
  · have h3 : K.face 2 3 (K.whiskerLeftSimplex r α) = (K.compTriangle r p).simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 1 (K.whiskerLeftSimplex r α)) = K.face 1 1 (K.face 2 3 (K.whiskerLeftSimplex r α)) := (K.face_face 1 (K.whiskerLeftSimplex r α) (i := 1) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 1 1 (K.compTriangle r p).simplex := congrArg (K.face 1 1) h3
      _ = (K.compPath r p).simplex := (K.compTriangle r p).face1
def KanComplex.whiskerLeftCompHorn (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 1 :=
  { missing_le := of_decide_eq_true rfl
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
        simpa using (K.compTriangle q (K.compPath r s)).face0.trans (K.compTriangle r s).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle q r).face0.trans (K.compTriangle r s).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle q r).face2.trans (K.compTriangle q (K.compPath r s)).face2.symm }
def KanComplex.whiskerLeftCompTriangle (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Triangle (K.compPath q r) (K.compPath q (K.compPath r s))
      s := by
  let Λ := K.whiskerLeftCompHorn q r s
  refine
    { simplex := K.face 2 1 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle r s).simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ)) = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 0 (K.compTriangle r s).simplex := congrArg (K.face 1 0) h0
      _ = s.simplex := (K.compTriangle r s).face0
  · have h2 : K.face 2 2 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex := K.fill_spec Λ (i := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := congrArg (K.face 1 1) h2
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle q r).simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.compTriangle q r).simplex := congrArg (K.face 1 1) h3
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
def KanComplex.pentagonRightBackHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 2 :=
  { missing_le := of_decide_eq_true rfl
    facet := fun i _ =>
      if h0 : i = 0 then (K.compTriangle q (K.compPath r s)).simplex
      else if h1 : i = 1 then (K.assocTriangle (K.compPath p q) r s).simplex
      else (K.compTriangle p q).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
        omega
      rcases hij_cases with h01 | h03 | h13
      · rcases h01 with ⟨rfl, rfl⟩
        simpa using (K.assocTriangle (K.compPath p q) r s).face0.trans (K.compTriangle q (K.compPath r s)).face0.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p q).face0.trans (K.compTriangle q (K.compPath r s)).face2.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p q).face1.trans (K.assocTriangle (K.compPath p q) r s).face2.symm }
def KanComplex.pentagonRightBackTriangle (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Triangle p (K.compPath (K.compPath (K.compPath p q) r) s) (K.compPath q (K.compPath r s)) := by
  let Λ := K.pentagonRightBackHorn p q r s
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := congrArg (K.face 1 1) h0
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.assocTriangle (K.compPath p q) r s).simplex := K.fill_spec Λ (i := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.assocTriangle (K.compPath p q) r s).simplex := congrArg (K.face 1 1) h1
      _ = (K.compPath (K.compPath (K.compPath p q) r) s).simplex := (K.assocTriangle (K.compPath p q) r s).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p q).simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 2 (K.compTriangle p q).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p q).face2
def KanComplex.pentagonInnerBackHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 2 :=
  { missing_le := of_decide_eq_true rfl
    facet := fun i _ =>
      if h0 : i = 0 then (K.whiskerLeftCompTriangle q r s).simplex
      else if h1 : i = 1 then (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex
      else (K.compTriangle p (K.compPath q r)).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
        omega
      rcases hij_cases with h01 | h03 | h13
      · rcases h01 with ⟨rfl, rfl⟩
        simpa using (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face0.trans (K.whiskerLeftCompTriangle q r s).face0.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p (K.compPath q r)).face0.trans (K.whiskerLeftCompTriangle q r s).face2.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p (K.compPath q r)).face1.trans (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face2.symm }
def KanComplex.pentagonInnerBackTriangle (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Triangle p (K.compPath (K.compPath (K.compPath p q) r) s) (K.compPath q (K.compPath r s)) := by
  let Λ := K.pentagonInnerBackHorn p q r s
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.whiskerLeftCompTriangle q r s).simplex := K.fill_spec Λ (i := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.whiskerLeftCompTriangle q r s).simplex := congrArg (K.face 1 1) h0
      _ = (K.compPath q (K.compPath r s)).simplex := (K.whiskerLeftCompTriangle q r s).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex :=
      K.fill_spec Λ (i := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 1 (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex := congrArg (K.face 1 1) h1
      _ = (K.compPath (K.compPath (K.compPath p q) r) s).simplex := (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p (K.compPath q r)).simplex := K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      _ = K.face 1 2 (K.compTriangle p (K.compPath q r)).simplex := congrArg (K.face 1 2) h3
      _ = p.simplex := (K.compTriangle p (K.compPath q r)).face2
def KanComplex.pentagonInnerRightReflHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 0 :=
  { missing_le := of_decide_eq_true rfl
    facet := fun i _ =>
      if h1 : i = 1 then (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).simplex
      else if h2 : i = 2 then (K.pentagonRightBackTriangle p q r s).simplex
      else (K.pentagonInnerBackTriangle p q r s).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h12 | h13 | h23
      · rcases h12 with ⟨rfl, rfl⟩
        simpa using (K.pentagonRightBackTriangle p q r s).face1.trans (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).face1.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using (K.pentagonInnerBackTriangle p q r s).face1.trans (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.pentagonInnerBackTriangle p q r s).face2.trans (K.pentagonRightBackTriangle p q r s).face2.symm }
def KanComplex.pentagonInnerRightReflSimplex (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : K.Simplex 3 :=
  K.fill (K.pentagonInnerRightReflHorn p q r s)
def KanComplex.pentagonInnerRightFrontPath2 (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Path2 (K.compPath q (K.compPath r s)) (K.compPath q (K.compPath r s)) := by
  let Λ := K.pentagonInnerRightReflHorn p q r s
  refine
    { simplex := K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h1 : K.face 2 1 (K.pentagonInnerRightReflSimplex p q r s) = (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).simplex :=
      K.fill_spec Λ (i := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 0 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)) = K.face 1 0 (K.face 2 1 (K.pentagonInnerRightReflSimplex p q r s)) := (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s) (i := 0) (j := 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 1 0 (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).simplex := congrArg (K.face 1 0) h1
      _ = (K.reflPath e).simplex := (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).face0
  · have h2 : K.face 2 2 (K.pentagonInnerRightReflSimplex p q r s) = (K.pentagonRightBackTriangle p q r s).simplex :=
      K.fill_spec Λ (i := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 1 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)) = K.face 1 0 (K.face 2 2 (K.pentagonInnerRightReflSimplex p q r s)) := (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s) (i := 0) (j := 1) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 1 0 (K.pentagonRightBackTriangle p q r s).simplex := congrArg (K.face 1 0) h2
      _ = (K.compPath q (K.compPath r s)).simplex := (K.pentagonRightBackTriangle p q r s).face0
  · have h3 : K.face 2 3 (K.pentagonInnerRightReflSimplex p q r s) = (K.pentagonInnerBackTriangle p q r s).simplex :=
      K.fill_spec Λ (i := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    calc
      K.face 1 2 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)) = K.face 1 0 (K.face 2 3 (K.pentagonInnerRightReflSimplex p q r s)) := (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s) (i := 0) (j := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).symm
      _ = K.face 1 0 (K.pentagonInnerBackTriangle p q r s).simplex := congrArg (K.face 1 0) h3
      _ = (K.compPath q (K.compPath r s)).simplex := (K.pentagonInnerBackTriangle p q r s).face0

/-- The specified pentagon front contracts for arbitrary paths using the
given horn fillers, with no extra front seed and no replacement of the
chosen operations. -/
theorem selected_front_contracts (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) ∧
    Nonempty (K.Path3
      (K.transPath2
        (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s)))
      (K.transPath2
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))) := by sorry

/-- In a concrete Kan complex the same front differs from reflexivity even
on identity paths. Its comparison needs a nondegenerate 3-simplex, and
its three displayed horn faces do not determine that simplex uniquely. -/
theorem selected_front_nontrivial :
    ∃ (K : KanComplex) (x : K.Obj),
      let p := K.reflPath x
      let target := K.reflPath2 (K.compPath p (K.compPath p p))
      let front := K.pentagonInnerRightFrontPath2 p p p p
      front ≠ target ∧
      (∀ (w : K.Path3 front target) (i : Nat), i ≤ 2 →
        ∀ t : K.Simplex 2, w.simplex ≠ K.degen 2 i t) ∧
      ∃ (w : K.Path3 front target) (alternative : K.Simplex 3),
        alternative ≠ w.simplex ∧
        ∀ i : Nat, i ≤ 3 → i ≠ 2 → K.face 2 i alternative = K.face 2 i w.simplex := by sorry

end HigherLambdaModel.Lambda.ExtensionalKan
