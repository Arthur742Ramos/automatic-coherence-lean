module
public import Lean
@[expose] public section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace HigherLambdaModel.Lambda
universe u
inductive Term : Type where
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Term → Term
  deriving Repr, DecidableEq, Inhabited
namespace Term
scoped infixl:70 " @ " => Term.app
scoped prefix:65 "ƛ " => Term.lam
def shift (d : Int) (c : Nat) : Term → Term
  | var n => if n < c then var n else var (Int.toNat (n + d))
  | app M N => app (shift d c M) (shift d c N)
  | lam M => lam (shift d (c + 1) M)
abbrev shift1 : Term → Term := shift 1 0
def subst (j : Nat) (N : Term) : Term → Term
  | var n =>
      if n = j then N
      else if n > j then var (n - 1)
      else var n
  | app M₁ M₂ => app (subst j N M₁) (subst j N M₂)
  | lam M => lam (subst (j + 1) (shift1 N) M)
abbrev subst0 (N : Term) (M : Term) : Term := subst 0 N M
scoped notation:max M "[" N "]" => subst0 N M
def hasFreeVar (n : Nat) : Term → Bool
  | var m => m = n
  | app M N => hasFreeVar n M || hasFreeVar n N
  | lam M => hasFreeVar (n + 1) M
end Term
end HigherLambdaModel.Lambda
namespace HigherLambdaModel.Lambda
open Term
inductive BetaStep : Term → Term → Prop where
  | beta : ∀ M N, BetaStep (app (lam M) N) (M[N])
  | appL : ∀ {M M' N}, BetaStep M M' → BetaStep (app M N) (app M' N)
  | appR : ∀ {M N N'}, BetaStep N N' → BetaStep (app M N) (app M N')
  | lam : ∀ {M M'}, BetaStep M M' → BetaStep (Term.lam M) (Term.lam M')
inductive EtaStep : Term → Term → Prop where
  | eta : ∀ M, ¬hasFreeVar 0 M = true → EtaStep (Term.lam (app M (var 0))) (shift (-1) 0 M)
  | appL : ∀ {M M' N}, EtaStep M M' → EtaStep (app M N) (app M' N)
  | appR : ∀ {M N N'}, EtaStep N N' → EtaStep (app M N) (app M N')
  | lam : ∀ {M M'}, EtaStep M M' → EtaStep (Term.lam M) (Term.lam M')
inductive BetaEtaStep : Term → Term → Prop where
  | beta : ∀ {M N}, BetaStep M N → BetaEtaStep M N
  | eta : ∀ {M N}, EtaStep M N → BetaEtaStep M N
scoped infix:50 " →βη " => BetaEtaStep
end HigherLambdaModel.Lambda
namespace HigherLambdaModel.Lambda.HigherTerms
open Term
inductive ReductionSeq : Term → Term → Type where
  | refl (M : Term) : ReductionSeq M M
  | step {M N P : Term} : BetaEtaStep M N → ReductionSeq N P → ReductionSeq M P
  | stepInv {M N P : Term} : BetaEtaStep N M → ReductionSeq N P → ReductionSeq M P
end HigherLambdaModel.Lambda.HigherTerms
namespace HigherLambdaModel.Lambda.ExtensionalKan
open Term HigherTerms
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
      K.face 1 0 (K.degen 1 1 p.simplex) = K.degen 0 0 (K.face 0 0 p.simplex) := by
              simpa using (K.face_degen_lt 0 p.simplex (i := 0) (j := 1) (by omega) (by omega))
      _ = K.degen 0 0 b := by rw [p.target]
      _ = (K.reflPath b).simplex := rfl
  · simpa using (K.face_degen_eq 0 p.simplex (i := 1) (by omega))
  · simpa using (K.face_degen_succ 0 p.simplex (i := 1) (by omega))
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
  · simpa using (K.face_degen_eq 0 p.simplex (i := 0) (by omega))
  · simpa using (K.face_degen_succ 0 p.simplex (i := 0) (by omega))
  · calc
      K.face 1 2 (K.degen 1 0 p.simplex) = K.degen 0 0 (K.face 0 1 p.simplex) := by
              simpa using (K.face_degen_gt 0 p.simplex (i := 2) (j := 0) (by omega) (by omega))
      _ = K.degen 0 0 a := by rw [p.source]
      _ = (K.reflPath a).simplex := rfl
def KanComplex.compHorn (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : Horn K.toSimplicialSet 1 1 :=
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
def KanComplex.compSimplex (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : K.Simplex 2 :=
  K.fill (K.compHorn p q)
def KanComplex.compPath (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : K.PathSpace a c := by
  let Λ := K.compHorn p q
  refine
    { simplex := K.face 1 1 (K.compSimplex p q)
      source := ?_, target := ?_ }
  · have h2 : K.face 1 2 (K.compSimplex p q) = p.simplex := by
      simpa [KanComplex.compSimplex, Λ] using!
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 0 1 (K.face 1 1 (K.compSimplex p q)) = K.face 0 1 (K.face 1 2 (K.compSimplex p q)) := by
              symm
              simpa [KanComplex.compSimplex] using (K.face_face 0 (K.compSimplex p q) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 0 1 p.simplex := by rw [h2]
      _ = a := p.source
  · have h0 : K.face 1 0 (K.compSimplex p q) = q.simplex := by
      simpa [KanComplex.compSimplex, Λ] using!
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 0 0 (K.face 1 1 (K.compSimplex p q)) = K.face 0 0 (K.face 1 0 (K.compSimplex p q)) := by
              simpa [KanComplex.compSimplex] using (K.face_face 0 (K.compSimplex p q) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 0 0 q.simplex := by rw [h0]
      _ = c := q.target
def KanComplex.compTriangle (K : KanComplex) {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) : K.Triangle p (K.compPath p q) q := by
  let Λ := K.compHorn p q
  refine
    { simplex := K.compSimplex p q
      face0 := ?_, face1 := rfl, face2 := ?_ }
  · simpa [KanComplex.compSimplex, Λ] using! (K.fill_spec Λ (i := 0) (by omega) (by omega))
  · simpa [KanComplex.compSimplex, Λ] using! (K.fill_spec Λ (i := 2) (by omega) (by omega))
def KanComplex.transPath2 (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r) :
    K.Path2 p r := by
  let ε := K.reflPath2 (K.reflPath b)
  let Λ : Horn K.toSimplicialSet 2 2 :=
    { missing_le := by omega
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
  · have h0 : K.face 2 0 (K.fill Λ) = ε.simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 ε.simplex := by rw [h0]
      _ = (K.reflPath b).simplex := ε.face1
  · have h1 : K.face 2 1 (K.fill Λ) = β.simplex := K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 β.simplex := by rw [h1]
      _ = r.simplex := β.face1
  · have h3 : K.face 2 3 (K.fill Λ) = α.simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 α.simplex := by rw [h3]
      _ = p.simplex := α.face2
def KanComplex.symmPath2 (K : KanComplex) {a b : K.Obj}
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
          simpa using ρ.face0.trans ε.face1.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using α.face0.trans ε.face2.symm
        · rcases h23 with ⟨rfl, rfl⟩
          simpa using α.face2.trans ρ.face2.symm }
  refine
    { simplex := K.face 2 1 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = ε.simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ)) = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 ε.simplex := by rw [h0]
      _ = (K.reflPath b).simplex := ε.face0
  · have h2 : K.face 2 2 (K.fill Λ) = ρ.simplex := K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 ρ.simplex := by rw [h2]
      _ = p.simplex := ρ.face1
  · have h3 : K.face 2 3 (K.fill Λ) = α.simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 α.simplex := by rw [h3]
      _ = q.simplex := α.face1
def KanComplex.triangleComparisonHorn (K : KanComplex) {a b c : K.Obj}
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
  · have h0 : K.face 2 0 (K.triangleComparisonSimplex τ₁ τ₂) = (K.reflPath2 q).simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)) = K.face 1 0 (K.face 2 0 (K.triangleComparisonSimplex τ₁ τ₂)) := by
              simpa using (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.reflPath2 q).simplex := by rw [h0]
      _ = (K.reflPath c).simplex := (K.reflPath2 q).face0
  · have h2 : K.face 2 2 (K.triangleComparisonSimplex τ₁ τ₂) = τ₂.simplex := K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)) = K.face 1 1 (K.face 2 2 (K.triangleComparisonSimplex τ₁ τ₂)) := by
              symm
              simpa using (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 τ₂.simplex := by rw [h2]
      _ = n.simplex := τ₂.face1
  · have h3 : K.face 2 3 (K.triangleComparisonSimplex τ₁ τ₂) = τ₁.simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.triangleComparisonSimplex τ₁ τ₂)) = K.face 1 1 (K.face 2 3 (K.triangleComparisonSimplex τ₁ τ₂)) := by
              symm
              simpa using (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 τ₁.simplex := by rw [h3]
      _ = m.simplex := τ₁.face1
def KanComplex.assocTriangle (K : KanComplex) {a b c d : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) : K.Triangle p (K.compPath (K.compPath p q) r) (K.compPath q r) := by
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
          simpa using (K.compTriangle (K.compPath p q) r).face0.trans (K.compTriangle q r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face0.trans (K.compTriangle q r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face1.trans (K.compTriangle (K.compPath p q) r).face2.symm }
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle q r).simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q r).simplex := by rw [h0]
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle (K.compPath p q) r).simplex := K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle (K.compPath p q) r).simplex := by rw [h1]
      _ = (K.compPath (K.compPath p q) r).simplex := (K.compTriangle (K.compPath p q) r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p q).simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 (K.compTriangle p q).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p q).face2
def KanComplex.associatorPath2 (K : KanComplex) {a b c d : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) : K.Path2 (K.compPath (K.compPath p q) r) (K.compPath p (K.compPath q r)) :=
  K.trianglePath2 (K.assocTriangle p q r) (K.compTriangle p (K.compPath q r))
def KanComplex.whiskerRightTriangle (K : KanComplex) {a b c : K.Obj}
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
          simpa using (K.compTriangle p r).face0.trans (K.sourceDegenerateTriangle r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using αinv.face0.trans (K.sourceDegenerateTriangle r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using αinv.face1.trans (K.compTriangle p r).face2.symm }
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_, face1 := ?_, face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.sourceDegenerateTriangle r).simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.sourceDegenerateTriangle r).simplex := by rw [h0]
      _ = r.simplex := (K.sourceDegenerateTriangle r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle p r).simplex := K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle p r).simplex := by rw [h1]
      _ = (K.compPath p r).simplex := (K.compTriangle p r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = αinv.simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 αinv.simplex := by rw [h3]
      _ = q.simplex := αinv.face2
def KanComplex.whiskerRightPath2 (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Path2 (K.compPath p r) (K.compPath q r) :=
  K.trianglePath2 (K.whiskerRightTriangle α r) (K.compTriangle q r)
def KanComplex.whiskerLeftHorn (K : KanComplex) {x a b : K.Obj} (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) : Horn K.toSimplicialSet 2 1 :=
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
  · have h0 : K.face 2 0 (K.whiskerLeftSimplex r α) = α.simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.whiskerLeftSimplex r α)) = K.face 1 0 (K.face 2 0 (K.whiskerLeftSimplex r α)) := by
              simpa using (K.face_face 1 (K.whiskerLeftSimplex r α) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 α.simplex := by rw [h0]
      _ = (K.reflPath b).simplex := α.face0
  · have h2 : K.face 2 2 (K.whiskerLeftSimplex r α) = (K.compTriangle r q).simplex := K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.whiskerLeftSimplex r α)) = K.face 1 1 (K.face 2 2 (K.whiskerLeftSimplex r α)) := by
              symm
              simpa using (K.face_face 1 (K.whiskerLeftSimplex r α) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle r q).simplex := by rw [h2]
      _ = (K.compPath r q).simplex := (K.compTriangle r q).face1
  · have h3 : K.face 2 3 (K.whiskerLeftSimplex r α) = (K.compTriangle r p).simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.whiskerLeftSimplex r α)) = K.face 1 1 (K.face 2 3 (K.whiskerLeftSimplex r α)) := by
              symm
              simpa using (K.face_face 1 (K.whiskerLeftSimplex r α) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle r p).simplex := by rw [h3]
      _ = (K.compPath r p).simplex := (K.compTriangle r p).face1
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
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle r s).simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ)) = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.compTriangle r s).simplex := by rw [h0]
      _ = s.simplex := (K.compTriangle r s).face0
  · have h2 : K.face 2 2 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex := K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := by rw [h2]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle q r).simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ)) = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q r).simplex := by rw [h3]
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
def KanComplex.pentagonRightBackHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 2 :=
  { missing_le := by omega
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
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := by rw [h0]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.assocTriangle (K.compPath p q) r s).simplex := K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.assocTriangle (K.compPath p q) r s).simplex := by rw [h1]
      _ = (K.compPath (K.compPath (K.compPath p q) r) s).simplex := (K.assocTriangle (K.compPath p q) r s).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p q).simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 (K.compTriangle p q).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p q).face2
def KanComplex.pentagonInnerBackHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 2 :=
  { missing_le := by omega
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
  · have h0 : K.face 2 0 (K.fill Λ) = (K.whiskerLeftCompTriangle q r s).simplex := K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.whiskerLeftCompTriangle q r s).simplex := by rw [h0]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.whiskerLeftCompTriangle q r s).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ)) = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex := by
            rw [h1]
      _ = (K.compPath (K.compPath (K.compPath p q) r) s).simplex := (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p (K.compPath q r)).simplex := K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ)) = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 (K.compTriangle p (K.compPath q r)).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p (K.compPath q r)).face2
def FunctorSpace (K : KanComplex) : Type := K.Obj → K.Obj
structure ReflexiveKanComplex extends KanComplex where
  F : toKanComplex.Obj → FunctorSpace toKanComplex
  G : FunctorSpace toKanComplex → toKanComplex.Obj
  eta : ∀ (f : FunctorSpace toKanComplex) (x : toKanComplex.Obj), F (G f) x = f x
structure ExtensionalKanComplex extends ReflexiveKanComplex where
  epsilon : ∀ (x : toReflexiveKanComplex.Obj), x = G (F x)
def ReflexiveKanComplex.app (K : ReflexiveKanComplex) (a b : K.Obj) : K.Obj := K.F a b
scoped infixl:70 " ·ₖ " => ReflexiveKanComplex.app
def Valuation (K : ReflexiveKanComplex) := Nat → K.Obj
noncomputable def interpret (K : ReflexiveKanComplex) (ρ : Valuation K) : Term → K.Obj
  | Term.var n => ρ n
  | Term.app M N => K.app (interpret K ρ M) (interpret K ρ N)
  | Term.lam M => K.G (fun f => interpret K (fun n => if n = 0 then f else ρ (n - 1)) M)
def Valuation.update {K : ReflexiveKanComplex} (ρ : Valuation K) (v : K.Obj) : Valuation K := fun n => if n = 0 then v else ρ (n - 1)
theorem nat_add_one_toNat (n : Nat) : (↑n + (1 : Int)).toNat = n + 1 := by
  have h : (↑n : Int) + 1 = ↑(n + 1) := by omega
  rw [h]
  exact Int.toNat_natCast (n + 1)
theorem interpret_shift_aux (K : ReflexiveKanComplex) (M : Term) : ∀ (ρ₁ ρ₂ : Valuation K) (c : Nat), (∀ n, n < c → ρ₁ n = ρ₂ n) → (∀ n, n ≥ c → ρ₁ (n + 1) = ρ₂ n) → interpret K ρ₁ (Term.shift 1 c M) = interpret K ρ₂ M := by
  induction M with
  | var n =>
    intro ρ₁ ρ₂ c h_lt h_ge
    simp only [Term.shift, interpret]
    split
    · rename_i h; exact h_lt n h
    · rename_i h_nlt
      have h : n ≥ c := Nat.le_of_not_lt h_nlt
      simp only [nat_add_one_toNat, interpret]
      exact h_ge n h
  | app M₁ M₂ ih₁ ih₂ =>
    intro ρ₁ ρ₂ c h_lt h_ge
    simp only [Term.shift, interpret, ReflexiveKanComplex.app]
    rw [ih₁ ρ₁ ρ₂ c h_lt h_ge, ih₂ ρ₁ ρ₂ c h_lt h_ge]
  | lam M ih =>
    intro ρ₁ ρ₂ c h_lt h_ge
    simp only [Term.shift, interpret]
    congr 1
    funext f
    apply ih
    · intro n hn
      cases n with
      | zero => rfl
      | succ n => simp only [Nat.succ_sub_one]; exact h_lt n (by omega)
    · intro n hn
      cases n with
      | zero => omega
      | succ n => simp only [Nat.succ_sub_one]; exact h_ge n (by omega)
theorem interpret_shift1 (K : ReflexiveKanComplex) (N : Term) (ρ : Valuation K) (f : K.Obj) : interpret K (fun n => if n = 0 then f else ρ (n - 1)) (Term.shift1 N) = interpret K ρ N := by
  apply interpret_shift_aux
  · intro n hn; omega
  · intro n _
    cases n with
    | zero => rfl
    | succ n =>
      have h1 : n + 1 + 1 ≠ 0 := by omega
      have h2 : n + 1 + 1 - 1 = n + 1 := by omega
      simp only [h1, ↓reduceIte, h2]
theorem interpret_subst_aux (K : ReflexiveKanComplex) (M : Term) : ∀ (N : Term) (ρ : Valuation K) (j : Nat), interpret K ρ (Term.subst j N M) = interpret K (fun n => if n = j then interpret K ρ N
                          else if n > j then ρ (n - 1)
                          else ρ n) M := by
  induction M with
  | var n =>
    intro N ρ j
    simp only [Term.subst, interpret]
    split
    · rfl
    · split <;> simp only [interpret]
  | app M₁ M₂ ih₁ ih₂ =>
    intro N ρ j
    simp only [Term.subst, interpret, ReflexiveKanComplex.app]
    rw [ih₁, ih₂]
  | lam M ih =>
    intro N ρ j
    simp only [Term.subst, interpret]
    congr 1
    funext g
    let ρ' := fun n => if n = 0 then g else ρ (n - 1)
    rw [ih (Term.shift1 N) ρ' (j + 1)]
    congr 1
    funext n
    cases n with
    | zero =>
      have h1 : ¬(0 = j + 1) := by omega
      have h2 : ¬(0 > j + 1) := by omega
      simp only [if_neg h1, if_neg h2, ↓reduceIte]
      rfl
    | succ n =>
      simp only [Nat.succ_sub_one]
      split
      · rename_i heq
        have hneq : n = j := by omega
        simp only [hneq, ↓reduceIte]
        exact interpret_shift1 K N ρ g
      · split
        · rename_i hne hgt
          have hgt' : n > j := by omega
          have hne' : n ≠ j := by omega
          have hn0 : n ≠ 0 := by omega
          simp only [if_neg hne', if_pos hgt']
          show (if n = 0 then g else ρ (n - 1)) = ρ (n - 1)
          simp only [if_neg hn0]
        · rename_i hne hng
          have hne' : n ≠ j := by omega
          have hng' : ¬(n > j) := by omega
          have hn0 : n + 1 ≠ 0 := by omega
          simp only [if_neg hne', if_neg hng']
          show (if n + 1 = 0 then g else ρ (n + 1 - 1)) = ρ n
          simp only [if_neg hn0, Nat.add_sub_cancel]
theorem interpret_subst (K : ReflexiveKanComplex) (M N : Term) (ρ : Valuation K) : interpret K ρ (M[N]) = interpret K (ρ.update (interpret K ρ N)) M := by
  simp only [Term.subst0]
  rw [interpret_subst_aux K M N ρ 0]
  congr 1
  funext n
  simp only [Valuation.update]
  cases n with
  | zero => simp only [↓reduceIte]
  | succ n =>
    have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 > 0 := by omega
    have h3 : n + 1 - 1 = n := by omega
    simp only [if_neg h1, if_pos h2, h3]
theorem nat_sub_one_toNat (n : Nat) (h : n ≥ 1) : (↑n + (-1 : Int)).toNat = n - 1 := by
  have h' : (↑n : Int) + (-1) = ↑(n - 1) := by omega
  rw [h']
  exact Int.toNat_natCast (n - 1)
theorem interpret_unshift_aux (K : ReflexiveKanComplex) (M : Term) : ∀ (ρ₁ ρ₂ : Valuation K) (c : Nat), (∀ n, n < c → ρ₁ n = ρ₂ n) → (∀ n, n > c → ρ₁ n = ρ₂ (n - 1)) → Term.hasFreeVar c M = false → interpret K ρ₁ M = interpret K ρ₂ (Term.shift (-1) c M) := by
  induction M with
  | var n =>
    intro ρ₁ ρ₂ c h_lt h_gt hfv
    simp only [Term.hasFreeVar] at hfv
    simp only [Term.shift, interpret]
    by_cases hn : n < c
    · simp only [hn, ↓reduceIte, interpret]
      exact h_lt n hn
    · -- n ≥ c and n ≠ c (from hfv), so n > c
      have hne : n ≠ c := by
        intro heq
        simp only [heq, decide_true, Bool.true_eq_false] at hfv
      have hn_gt : n > c := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hn) (Ne.symm hne)
      simp only [hn, ↓reduceIte]
      have hn_ge1 : n ≥ 1 := by omega
      simp only [nat_sub_one_toNat n hn_ge1, interpret]
      exact h_gt n hn_gt
  | app M₁ M₂ ih₁ ih₂ =>
    intro ρ₁ ρ₂ c h_lt h_gt hfv
    simp only [Term.hasFreeVar, Bool.or_eq_false_iff] at hfv
    simp only [Term.shift, interpret, ReflexiveKanComplex.app]
    rw [ih₁ ρ₁ ρ₂ c h_lt h_gt hfv.1, ih₂ ρ₁ ρ₂ c h_lt h_gt hfv.2]
  | lam M ih =>
    intro ρ₁ ρ₂ c h_lt h_gt hfv
    simp only [Term.hasFreeVar] at hfv
    simp only [Term.shift, interpret]
    congr 1
    funext g
    let ρ₁' : Valuation K := fun n => if n = 0 then g else ρ₁ (n - 1)
    let ρ₂' : Valuation K := fun n => if n = 0 then g else ρ₂ (n - 1)
    apply ih ρ₁' ρ₂' (c + 1)
    · -- h_lt for c + 1
      intro n hn
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.succ_sub_one, ρ₁', ρ₂']
        exact h_lt n (by omega)
    · -- h_gt for c + 1
      intro n hn
      cases n with
      | zero => omega
      | succ n =>
        -- n + 1 > c + 1 means n > c, so n ≥ 1 and n > 0
        have hn' : n > c := by omega
        have hn0 : n ≠ 0 := by omega
        simp only [Nat.succ_sub_one, ρ₁', ρ₂', hn0, ↓reduceIte]
        exact h_gt n hn'
    · exact hfv
theorem interpret_unshift (K : ReflexiveKanComplex) (M : Term) (ρ : Valuation K) (f : K.Obj) (h : Term.hasFreeVar 0 M = false) : interpret K (fun n => if n = 0 then f else ρ (n - 1)) M = interpret K ρ (Term.shift (-1) 0 M) := by
  apply interpret_unshift_aux
  · intro n hn; omega
  · intro n hn
    have h1 : n ≠ 0 := by omega
    simp only [h1, ↓reduceIte]
  · exact h
def TheoryEq (K : ExtensionalKanComplex) (M N : Term) : Prop := ∀ (ρ : Valuation K.toReflexiveKanComplex), interpret K.toReflexiveKanComplex ρ M = interpret K.toReflexiveKanComplex ρ N
def Theory1 (K : ExtensionalKanComplex) (M N : Term) : Sort _ := ∀ (ρ : Valuation K.toReflexiveKanComplex), K.PathSpace (interpret K.toReflexiveKanComplex ρ M) (interpret K.toReflexiveKanComplex ρ N)
noncomputable def Theory1.comp (K : ExtensionalKanComplex) {L M N : Term} (α : Theory1 K L M) (β : Theory1 K M N) : Theory1 K L N :=
  fun ρ => K.compPath (α ρ) (β ρ)
noncomputable def Theory1.ofTheoryEq (K : ExtensionalKanComplex) {M N : Term} (h : TheoryEq K M N) : Theory1 K M N := by
  intro ρ
  let x := interpret K.toReflexiveKanComplex ρ M
  let y := interpret K.toReflexiveKanComplex ρ N
  have hxy : x = y := h ρ
  exact
    { simplex := K.degen 0 0 x
      source := K.face_degen0_succ x
      target := by simpa [hxy] using K.face_degen0_eq x }
def Theory2 (K : ExtensionalKanComplex) {M N : Term} (α β : Theory1 K M N) : Sort _ :=
  ∀ (ρ : Valuation K.toReflexiveKanComplex), K.Path2 (α ρ) (β ρ)
noncomputable def Theory2.trans (K : ExtensionalKanComplex) {M N : Term}
    {α β γ : Theory1 K M N} :
    Theory2 K α β → Theory2 K β γ → Theory2 K α γ
  | η₁, η₂ => fun ρ => K.transPath2 (η₁ ρ) (η₂ ρ)
noncomputable def Theory2.whiskerLeft (K : ExtensionalKanComplex) {L M N : Term} (α : Theory1 K L M) {β γ : Theory1 K M N} : Theory2 K β γ → Theory2 K (Theory1.comp K α β) (Theory1.comp K α γ)
  | η => fun ρ => K.whiskerLeftPath2 (α ρ) (η ρ)
noncomputable def Theory2.whiskerRight (K : ExtensionalKanComplex) {L M N : Term}
    {α β : Theory1 K L M} (η : Theory2 K α β) (γ : Theory1 K M N) :
    Theory2 K (Theory1.comp K α γ) (Theory1.comp K β γ) :=
  fun ρ => K.whiskerRightPath2 (η ρ) (γ ρ)
noncomputable def Theory2.associator (K : ExtensionalKanComplex) {L M N P : Term} (α : Theory1 K L M) (β : Theory1 K M N) (γ : Theory1 K N P) : Theory2 K (Theory1.comp K (Theory1.comp K α β) γ) (Theory1.comp K α (Theory1.comp K β γ)) :=
  fun ρ => K.associatorPath2 (α ρ) (β ρ) (γ ρ)
def Theory3 (K : ExtensionalKanComplex) {M N : Term}
    {α β : Theory1 K M N} (η θ : Theory2 K α β) : Sort _ :=
  ∀ (ρ : Valuation K.toReflexiveKanComplex), K.Path3 (η ρ) (θ ρ)
theorem beta_sound_reflexive (K : ReflexiveKanComplex) (M N : Term) (ρ : Valuation K) : interpret K ρ (Term.app (Term.lam M) N) = interpret K ρ (M[N]) := by
  let f : FunctorSpace K.toKanComplex := fun v => interpret K (ρ.update v) M
  change K.F (K.G f) (interpret K ρ N) = interpret K ρ (M[N])
  exact (K.eta f (interpret K ρ N)).trans (interpret_subst K M N ρ).symm
theorem beta_sound (K : ExtensionalKanComplex) (M N : Term) (ρ : Valuation K.toReflexiveKanComplex) : interpret K.toReflexiveKanComplex ρ (Term.app (Term.lam M) N) = interpret K.toReflexiveKanComplex ρ (M[N]) := by
  exact beta_sound_reflexive K.toReflexiveKanComplex M N ρ
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
open Term HigherTerms
theorem betaStep_sound (K : ExtensionalKanComplex) (M N : Term) (h : BetaStep M N) (ρ : Valuation K.toReflexiveKanComplex) : interpret K.toReflexiveKanComplex ρ M = interpret K.toReflexiveKanComplex ρ N := by
  induction h generalizing ρ with
  | beta M N =>
    exact beta_sound K M N ρ
  | appL _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | appR _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | lam _ ih =>
    simp only [interpret]
    congr 1
    funext f
    exact ih (fun n => if n = 0 then f else ρ (n - 1))
theorem etaStep_sound (K : ExtensionalKanComplex) (M N : Term) (h : EtaStep M N) (ρ : Valuation K.toReflexiveKanComplex) : interpret K.toReflexiveKanComplex ρ M = interpret K.toReflexiveKanComplex ρ N := by
  induction h generalizing ρ with
  | eta M hfv =>
    have h_not_free : Term.hasFreeVar 0 M = false := by
      simp at hfv
      exact hfv
    simp only [interpret, ReflexiveKanComplex.app]
    have key : ∀ f, interpret K.toReflexiveKanComplex (fun n => if n = 0 then f else ρ (n - 1)) M =
                   interpret K.toReflexiveKanComplex ρ (Term.shift (-1) 0 M) := by
      intro f
      exact interpret_unshift K.toReflexiveKanComplex M ρ f h_not_free
    have inner_eq : (fun f => K.F (interpret K.toReflexiveKanComplex (fun n => if n = 0 then f else ρ (n - 1)) M)
                                   (if True then f else ρ (0 - 1))) =
                    K.F (interpret K.toReflexiveKanComplex ρ (Term.shift (-1) 0 M)) := by
      funext f
      simp only [ite_true, key]
    rw [inner_eq]
    exact (K.epsilon (interpret K.toReflexiveKanComplex ρ (Term.shift (-1) 0 M))).symm
  | appL _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | appR _ ih =>
    simp only [interpret, ReflexiveKanComplex.app]
    rw [ih]
  | lam _ ih =>
    simp only [interpret]
    congr 1
    funext f
    exact ih (fun n => if n = 0 then f else ρ (n - 1))
theorem betaEtaStep_sound (K : ExtensionalKanComplex) (M N : Term) (h : BetaEtaStep M N) (ρ : Valuation K.toReflexiveKanComplex) : interpret K.toReflexiveKanComplex ρ M = interpret K.toReflexiveKanComplex ρ N := by
  cases h with
  | beta hb => exact betaStep_sound K M N hb ρ
  | eta he => exact etaStep_sound K M N he ρ
noncomputable def betaEtaStep_in_Theory1 (K : ExtensionalKanComplex) (M N : Term) (h : BetaEtaStep M N) : Theory1 K M N :=
  Theory1.ofTheoryEq K (fun ρ => betaEtaStep_sound K M N h ρ)
noncomputable def betaEtaStepInv_in_Theory1 (K : ExtensionalKanComplex) (M N : Term) (h : BetaEtaStep N M) : Theory1 K M N :=
  Theory1.ofTheoryEq K (fun ρ => (betaEtaStep_sound K N M h ρ).symm)
noncomputable def reductionSeq_in_Theory1 (K : ExtensionalKanComplex) {M N : Term} : ReductionSeq M N → Theory1 K M N
  | .refl M => fun ρ => K.reflPath (interpret K.toReflexiveKanComplex ρ M)
  | .step s rest => fun ρ =>
      Theory1.comp K (betaEtaStep_in_Theory1 K _ _ s) (reductionSeq_in_Theory1 K rest) ρ
  | .stepInv s rest => fun ρ =>
      Theory1.comp K (betaEtaStepInv_in_Theory1 K _ _ s) (reductionSeq_in_Theory1 K rest) ρ
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
open Term HigherTerms
def KanComplex.pentagonInnerRightReflHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 0 :=
  { missing_le := by omega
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
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)) = K.face 1 0 (K.face 2 1 (K.pentagonInnerRightReflSimplex p q r s)) := by
              symm
              simpa using (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).simplex := by
            rw [h1]
      _ = (K.reflPath e).simplex := (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).face0
  · have h2 : K.face 2 2 (K.pentagonInnerRightReflSimplex p q r s) = (K.pentagonRightBackTriangle p q r s).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)) = K.face 1 0 (K.face 2 2 (K.pentagonInnerRightReflSimplex p q r s)) := by
              symm
              simpa using (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 0 (K.pentagonRightBackTriangle p q r s).simplex := by
            rw [h2]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.pentagonRightBackTriangle p q r s).face0
  · have h3 : K.face 2 3 (K.pentagonInnerRightReflSimplex p q r s) = (K.pentagonInnerBackTriangle p q r s).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)) = K.face 1 0 (K.face 2 3 (K.pentagonInnerRightReflSimplex p q r s)) := by
              symm
              simpa using (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s) (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 1 0 (K.pentagonInnerBackTriangle p q r s).simplex := by
            rw [h3]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.pentagonInnerBackTriangle p q r s).face0
structure FrontSeedCoherentExtensionalKanComplex extends ExtensionalKanComplex where
  pentagonInnerRightFrontReflPath3 : ∀ {a b c d e : toExtensionalKanComplex.toReflexiveKanComplex.Obj} (p : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace a b) (q : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace b c)
      (r : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace c d)
      (s : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace d e),
      toExtensionalKanComplex.toReflexiveKanComplex.Path3 (KanComplex.pentagonInnerRightFrontPath2 toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex p q r s)
        (toExtensionalKanComplex.toReflexiveKanComplex.reflPath2 (toExtensionalKanComplex.toReflexiveKanComplex.compPath q (toExtensionalKanComplex.toReflexiveKanComplex.compPath r s)))
  wlwrPath3 : ∀ {a b c d : toExtensionalKanComplex.toReflexiveKanComplex.Obj} (α : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace a b)
      {β γ : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace b c}
      (η : toExtensionalKanComplex.toReflexiveKanComplex.Path2 β γ)
      (δ : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace c d),
      toExtensionalKanComplex.toReflexiveKanComplex.Path3 (toExtensionalKanComplex.toReflexiveKanComplex.whiskerRightPath2 (toExtensionalKanComplex.toReflexiveKanComplex.whiskerLeftPath2 α η) δ)
        (toExtensionalKanComplex.toReflexiveKanComplex.transPath2 (toExtensionalKanComplex.toReflexiveKanComplex.associatorPath2 α β δ) (toExtensionalKanComplex.toReflexiveKanComplex.transPath2 (toExtensionalKanComplex.toReflexiveKanComplex.whiskerLeftPath2 α
              (toExtensionalKanComplex.toReflexiveKanComplex.whiskerRightPath2 η δ))
            (toExtensionalKanComplex.toReflexiveKanComplex.symmPath2 (toExtensionalKanComplex.toReflexiveKanComplex.associatorPath2 α γ δ))))
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan

open Term HigherTerms

/-- The front-seed forgetful projection admits a section on all extensional
Kan lambda models, without changing any of their underlying data. -/
theorem frontSeedCompletion_exists (K : ExtensionalKanComplex) :
    ∃ L : FrontSeedCoherentExtensionalKanComplex, L.toExtensionalKanComplex = K := by sorry

/-- Theorem 6.8(ii) on the original model, with no front-seed hypothesis. -/
theorem reductionSeq_pentagon_without_front_seeds
    (K : ExtensionalKanComplex)
    {L M N P Q : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N)
    (r : ReductionSeq N P) (s : ReductionSeq P Q) :
    Nonempty (Theory3 K
      (Theory2.trans K
        (Theory2.associator K
          (Theory1.comp K
            (reductionSeq_in_Theory1 K p)
            (reductionSeq_in_Theory1 K q))
          (reductionSeq_in_Theory1 K r)
          (reductionSeq_in_Theory1 K s))
        (Theory2.associator K
          (reductionSeq_in_Theory1 K p)
          (reductionSeq_in_Theory1 K q)
          (Theory1.comp K
            (reductionSeq_in_Theory1 K r)
            (reductionSeq_in_Theory1 K s))))
      (Theory2.trans K
        (Theory2.trans K
          (Theory2.whiskerRight K
            (Theory2.associator K
              (reductionSeq_in_Theory1 K p)
              (reductionSeq_in_Theory1 K q)
              (reductionSeq_in_Theory1 K r))
            (reductionSeq_in_Theory1 K s))
          (Theory2.associator K
            (reductionSeq_in_Theory1 K p)
            (Theory1.comp K
              (reductionSeq_in_Theory1 K q)
              (reductionSeq_in_Theory1 K r))
            (reductionSeq_in_Theory1 K s)))
        (Theory2.whiskerLeft K
          (reductionSeq_in_Theory1 K p)
          (Theory2.associator K
            (reductionSeq_in_Theory1 K q)
            (reductionSeq_in_Theory1 K r)
            (reductionSeq_in_Theory1 K s))))) := by sorry


end HigherLambdaModel.Lambda.ExtensionalKan
