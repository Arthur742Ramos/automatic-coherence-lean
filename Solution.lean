module

public import Lean

@[expose] public section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace HigherLambdaModel.Lambda
universe u
/-- Untyped λ-terms using de Bruijn indices.
- `var n` represents the variable bound by the n-th enclosing λ (0-indexed)
- `app M N` represents application M N
- `lam M` represents λ-abstraction; the variable is implicit (index 0 in M)
-/
inductive Term : Type where
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Term → Term
  deriving Repr, DecidableEq, Inhabited
namespace Term
scoped infixl:70 " @ " => Term.app
scoped prefix:65 "ƛ " => Term.lam
/-- Shift free variables in a term.
    `shift d c M` adds d to all free variables with index ≥ c.
    This is needed when moving terms under binders. -/
def shift (d : Int) (c : Nat) : Term → Term
  | var n => if n < c then var n else var (Int.toNat (n + d))
  | app M N => app (shift d c M) (shift d c N)
  | lam M => lam (shift d (c + 1) M)
/-- Increment all free variables by 1 (for going under a binder) -/
abbrev shift1 : Term → Term := shift 1 0
/-- Substitute term N for variable index j in term M.
    `subst j N M` replaces var j with N in M, adjusting indices appropriately. -/
def subst (j : Nat) (N : Term) : Term → Term
  | var n =>
      if n = j then N
      else if n > j then var (n - 1)
      else var n
  | app M₁ M₂ => app (subst j N M₁) (subst j N M₂)
  | lam M => lam (subst (j + 1) (shift1 N) M)
/-- Substitute for variable 0 (the most common case) -/
abbrev subst0 (N : Term) (M : Term) : Term := subst 0 N M
scoped notation:max M "[" N "]" => subst0 N M
/-- Check if a variable index appears free in a term -/
def hasFreeVar (n : Nat) : Term → Bool
  | var m => m = n
  | app M N => hasFreeVar n M || hasFreeVar n N
  | lam M => hasFreeVar (n + 1) M
end Term
end HigherLambdaModel.Lambda
namespace HigherLambdaModel.Lambda
open Term
/-- A single β-reduction step: (λM)N →β M[N].
    We track both the source and target to form explicit "arrows". -/
inductive BetaStep : Term → Term → Prop where
  /-- β-redex at the root: (λM)N →β M[N/x] -/
  | beta : ∀ M N, BetaStep (app (lam M) N) (M[N])
  /-- β-reduction in the function part of an application -/
  | appL : ∀ {M M' N}, BetaStep M M' → BetaStep (app M N) (app M' N)
  /-- β-reduction in the argument part of an application -/
  | appR : ∀ {M N N'}, BetaStep N N' → BetaStep (app M N) (app M N')
  /-- β-reduction under a λ-abstraction -/
  | lam : ∀ {M M'}, BetaStep M M' → BetaStep (Term.lam M) (Term.lam M')
/-- A single η-reduction step: λx.Mx →η M when x ∉ FV(M).
    Formulated using de Bruijn: (lam (M · var 0)) →η M when 0 ∉ FV(M). -/
inductive EtaStep : Term → Term → Prop where
  /-- η-redex at the root -/
  | eta : ∀ M, ¬hasFreeVar 0 M = true → EtaStep (Term.lam (app M (var 0))) (shift (-1) 0 M)
  /-- η-reduction in the function part of an application -/
  | appL : ∀ {M M' N}, EtaStep M M' → EtaStep (app M N) (app M' N)
  /-- η-reduction in the argument part of an application -/
  | appR : ∀ {M N N'}, EtaStep N N' → EtaStep (app M N) (app M N')
  /-- η-reduction under a λ-abstraction -/
  | lam : ∀ {M M'}, EtaStep M M' → EtaStep (Term.lam M) (Term.lam M')
/-- Combined βη-reduction: either a β-step or an η-step -/
inductive BetaEtaStep : Term → Term → Prop where
  | beta : ∀ {M N}, BetaStep M N → BetaEtaStep M N
  | eta : ∀ {M N}, EtaStep M N → BetaEtaStep M N
namespace BetaStepWitness
end BetaStepWitness
namespace EtaStepWitness
end EtaStepWitness
namespace BetaEtaStepWitness
end BetaEtaStepWitness
namespace BetaStep
end BetaStep
namespace BetaEtaClosure
end BetaEtaClosure
namespace BetaEtaConv
end BetaEtaConv
scoped infix:50 " →βη " => BetaEtaStep
end HigherLambdaModel.Lambda
namespace HigherLambdaModel.Lambda.HigherTerms
open Term
/-- An explicit βη conversion path from `M` to `N`.
This is a type-valued presentation of `BetaEtaConv`: each constructor records
one forward or backward βη step, so inverses can be defined by path reversal. -/
inductive ReductionSeq : Term → Term → Type where
  | refl (M : Term) : ReductionSeq M M
  | step {M N P : Term} : BetaEtaStep M N → ReductionSeq N P → ReductionSeq M P
  | stepInv {M N P : Term} : BetaEtaStep N M → ReductionSeq N P → ReductionSeq M P
namespace ReductionSeq
end ReductionSeq
namespace Homotopy2
end Homotopy2
namespace StructuralHomotopy2
end StructuralHomotopy2
namespace Homotopy3
end Homotopy3
namespace StructuralHomotopy3
end StructuralHomotopy3
namespace Homotopy3Deriv
end Homotopy3Deriv
namespace Homotopy3
end Homotopy3
namespace HigherDeriv
end HigherDeriv
namespace Cell
end Cell
end HigherLambdaModel.Lambda.HigherTerms
namespace HigherLambdaModel.Lambda.ExtensionalKan
open Term HigherTerms
/-- A simplicial set presented by face and degeneracy operators satisfying the
standard simplicial identities. Indices are modeled by natural numbers; the
laws only refer to the in-range cases. -/
structure SimplicialSet where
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
abbrev SimplicialSet.Obj (S : SimplicialSet) : Type := S.Simplex 0
/-- An `n`-horn missing the `missing`-th face. The compatibility condition is
the usual simplicial horn boundary condition. -/
structure Horn (S : SimplicialSet) (n missing : Nat) where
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
/-- A Kan complex is a simplicial set in which every horn has a chosen filler. -/
structure KanComplex extends SimplicialSet where
  fill : ∀ {n missing : Nat}, Horn toSimplicialSet n missing → Simplex (n + 1)
  fill_spec : ∀ {n missing : Nat} (Λ : Horn toSimplicialSet n missing)
      {i : Nat} (_hi : i ≤ n + 1) (hmi : i ≠ missing),
      face n i (fill Λ) = Λ.facet i hmi
/-- A path from `a` to `b` is a 1-simplex with the prescribed endpoints. We
use the standard simplicial convention that `d₁` is the source and `d₀` the
target. -/
structure KanComplex.PathSpace (K : KanComplex) (a b : K.Obj) where
  simplex : K.Simplex 1
  source : K.face 0 1 simplex = a
  target : K.face 0 0 simplex = b
/-- The reflexive path at `a`, given by the degenerate edge on `a`. -/
def KanComplex.reflPath (K : KanComplex) (a : K.Obj) : K.PathSpace a a where
  simplex := K.degen 0 0 a
  source := K.face_degen0_succ a
  target := K.face_degen0_eq a
/-- A 2-simplex with prescribed three boundary edges. This records the actual
chosen triangle witnessing the composite of two edges or any other simplicial
2-cell with general boundary. -/
structure KanComplex.Triangle (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (m : K.PathSpace a c) (q : K.PathSpace b c) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = q.simplex
  face1 : K.face 1 1 simplex = m.simplex
  face2 : K.face 1 2 simplex = p.simplex
/-- A 3-simplex with prescribed four boundary triangles. This records the
chosen tetrahedron witnessing a compatibility between 2-cells. -/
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
/-- A semantic 2-cell between parallel paths is a 2-simplex whose two nonzero
faces are the given paths and whose remaining face is the reflexive edge at the
common target. This is the standard left-homotopy boundary convention in a Kan
complex. -/
structure KanComplex.Path2 (K : KanComplex) {a b : K.Obj}
    (p q : K.PathSpace a b) where
  simplex : K.Simplex 2
  face0 : K.face 1 0 simplex = (K.reflPath b).simplex
  face1 : K.face 1 1 simplex = q.simplex
  face2 : K.face 1 2 simplex = p.simplex
/-- Every path 2-cell determines a triangle with degenerate third side. -/
def KanComplex.Path2.toTriangle (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Triangle p q (K.reflPath b) where
  simplex := α.simplex
  face0 := α.face0
  face1 := α.face1
  face2 := α.face2
/-- Reflexivity of semantic 2-cells by degenerating a 1-simplex. -/
def KanComplex.reflPath2 (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) : K.Path2 p p := by
  refine
    { simplex := K.degen 1 1 p.simplex
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · calc
      K.face 1 0 (K.degen 1 1 p.simplex)
          = K.degen 0 0 (K.face 0 0 p.simplex) := by
              simpa using (K.face_degen_lt 0 p.simplex (i := 0) (j := 1) (by omega) (by omega))
      _ = K.degen 0 0 b := by rw [p.target]
      _ = (K.reflPath b).simplex := rfl
  · simpa using (K.face_degen_eq 0 p.simplex (i := 1) (by omega))
  · simpa using (K.face_degen_succ 0 p.simplex (i := 1) (by omega))
/-- A semantic 3-cell between parallel semantic 2-cells. The boundary follows
the same left-homotopy convention as `Path2`: `d₁` and `d₂` are the target and
source 2-cells, `d₀` is the fully degenerate 2-cell at the common target, and
`d₃` is the degenerate 2-cell on the common source path. -/
structure KanComplex.Path3 (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (α β : K.Path2 p q) where
  simplex : K.Simplex 3
  face0 : K.face 2 0 simplex = (K.reflPath2 (K.reflPath b)).simplex
  face1 : K.face 2 1 simplex = β.simplex
  face2 : K.face 2 2 simplex = α.simplex
  face3 : K.face 2 3 simplex = (K.reflPath2 p).simplex
/-- Every path 3-cell determines a tetrahedron with degenerate outer faces. -/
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
/-- A tetrahedron with the degenerate outer faces of a `Path3` can be read
back as a semantic 3-cell. -/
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
  simpa using (K.degen_degen 0 b (i := 0) (j := 0) (by omega) (by omega))
/-- Reflexivity of semantic 3-cells by degenerating a semantic 2-cell. -/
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
              simpa using (K.face_degen_lt 1 α.simplex (i := 0) (j := 1) (by omega) (by omega))
      _ = K.degen 1 0 (K.reflPath b).simplex := by rw [α.face0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := K.reflPath2_reflPath_simplex b
  · simpa using (K.face_degen_eq 1 α.simplex (i := 1) (by omega))
  · simpa using (K.face_degen_succ 1 α.simplex (i := 1) (by omega))
  · calc
      K.face 2 3 (K.degen 2 1 α.simplex)
          = K.degen 1 1 (K.face 1 2 α.simplex) := by
              simpa using (K.face_degen_gt 1 α.simplex (i := 3) (j := 1) (by omega) (by omega))
      _ = K.degen 1 1 p.simplex := by rw [α.face2]
      _ = (K.reflPath2 p).simplex := rfl
/-- Vertical composition of semantic 3-cells, obtained by filling a 4-horn. -/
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
          simpa using θ.face0.trans ε.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using η.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using ρ.face0.trans ε.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using η.face1.trans θ.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using ρ.face1.trans θ.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using ρ.face3.trans η.face3.symm }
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
              simpa using (K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := ε.face1
  · have h1 : K.face 3 1 (K.fill Λ) = θ.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 θ.simplex := by rw [h1]
      _ = γ.simplex := θ.face1
  · have h3 : K.face 3 3 (K.fill Λ) = η.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 η.simplex := by rw [h3]
      _ = α.simplex := η.face2
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ) (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p).simplex := ρ.face2
/-- Symmetry of semantic 3-cells, obtained by filling a 4-horn. -/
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
          simpa using ρ.face0.trans ε.face1.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using η.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using rp.face0.trans ε.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using η.face2.trans ρ.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using rp.face2.trans ρ.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using rp.face3.trans η.face3.symm }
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
              simpa using (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := ε.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h2]
      _ = α.simplex := ρ.face1
  · have h3 : K.face 3 3 (K.fill Λ) = η.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 η.simplex := by rw [h3]
      _ = β.simplex := η.face1
  · have h4 : K.face 3 4 (K.fill Λ) = rp.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ) (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 rp.simplex := by rw [h4]
      _ = (K.reflPath2 p).simplex := rp.face1
/-- The degenerate triangle at the source of a path. -/
def KanComplex.sourceDegenerateTriangle (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) : K.Triangle (K.reflPath a) p p := by
  refine
    { simplex := K.degen 1 0 p.simplex
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · simpa using (K.face_degen_eq 0 p.simplex (i := 0) (by omega))
  · simpa using (K.face_degen_succ 0 p.simplex (i := 0) (by omega))
  · calc
      K.face 1 2 (K.degen 1 0 p.simplex)
          = K.degen 0 0 (K.face 0 1 p.simplex) := by
              simpa using (K.face_degen_gt 0 p.simplex (i := 2) (j := 0) (by omega) (by omega))
      _ = K.degen 0 0 a := by rw [p.source]
      _ = (K.reflPath a).simplex := rfl
def KanComplex.compHorn (K : KanComplex) {a b c : K.Obj}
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
def KanComplex.compSimplex (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) : K.Simplex 2 :=
  K.fill (K.compHorn p q)
/-- Compose two semantic paths by filling the inner horn with faces `q` and `p`
and taking the missing middle face as the composite edge. -/
def KanComplex.compPath (K : KanComplex) {a b c : K.Obj}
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
              simpa [KanComplex.compSimplex] using
                (K.face_face 0 (K.compSimplex p q) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 0 1 p.simplex := by rw [h2]
      _ = a := p.source
  · have h0 : K.face 1 0 (K.compSimplex p q) = q.simplex := by
      simpa [KanComplex.compSimplex, Λ] using!
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 0 0 (K.face 1 1 (K.compSimplex p q))
          = K.face 0 0 (K.face 1 0 (K.compSimplex p q)) := by
              simpa [KanComplex.compSimplex] using
                (K.face_face 0 (K.compSimplex p q) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 0 0 q.simplex := by rw [h0]
      _ = c := q.target
/-- The chosen 2-simplex used to compose `p` and `q`. This makes the horn
filler underlying `compPath` available as explicit data for later coherence
arguments. -/
def KanComplex.compTriangle (K : KanComplex) {a b c : K.Obj}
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
/-- Vertical composition of semantic 2-cells, obtained by filling a 3-horn. -/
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
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 ε.simplex := by rw [h0]
      _ = (K.reflPath b).simplex := ε.face1
  · have h1 : K.face 2 1 (K.fill Λ) = β.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 β.simplex := by rw [h1]
      _ = r.simplex := β.face1
  · have h3 : K.face 2 3 (K.fill Λ) = α.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ))
          = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 α.simplex := by rw [h3]
      _ = p.simplex := α.face2
/-- The horn filler used to define `transPath2` is itself a boundary-aware
tetrahedron. It keeps the target factor and source factor as explicit faces,
while its second outer face is the chosen composite 2-cell. -/
def KanComplex.transFillerTetrahedron (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} (α : K.Path2 p q) (β : K.Path2 q r) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      β.toTriangle
      (K.transPath2 α β).toTriangle
      α.toTriangle := by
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
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 1) (by omega) (by omega)
  · change K.face 2 2 (K.fill Λ) = (K.transPath2 α β).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)
/-- Symmetry of semantic 2-cells, obtained by filling a 3-horn. -/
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
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.fill Λ))
          = K.face 1 0 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 ε.simplex := by rw [h0]
      _ = (K.reflPath b).simplex := ε.face0
  · have h2 : K.face 2 2 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 ρ.simplex := by rw [h2]
      _ = p.simplex := ρ.face1
  · have h3 : K.face 2 3 (K.fill Λ) = α.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 α.simplex := by rw [h3]
      _ = q.simplex := α.face1
/-- The tetrahedron filled in the definition of `symmPath2`. -/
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
          simpa using ρ.face0.trans ε.face1.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using α.face0.trans ε.face2.symm
        · rcases h23 with ⟨rfl, rfl⟩
          simpa using α.face2.trans ρ.face2.symm }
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
/-- Two triangles with the same outer boundary induce a semantic 2-cell
between their middle edges. -/
def KanComplex.trianglePath2 (K : KanComplex) {a b c : K.Obj}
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
              simpa using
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
              simpa using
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
              simpa using
                (K.face_face 1 (K.triangleComparisonSimplex τ₁ τ₂)
                  (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 τ₁.simplex := by rw [h3]
      _ = m.simplex := τ₁.face1
/-- The actual tetrahedron whose middle face is the comparison 2-cell between
two triangles with the same outer boundary. -/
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
  · simpa [KanComplex.triangleComparisonSimplex, KanComplex.triangleComparisonHorn, Λ] using
      (K.fill_spec Λ (i := 2) (by omega) (by omega))
  · simpa [KanComplex.triangleComparisonSimplex, KanComplex.triangleComparisonHorn, Λ] using
      (K.fill_spec Λ (i := 3) (by omega) (by omega))
/-- Degenerating a triangle along its middle face produces a tetrahedron whose
middle face is the reflexive 2-cell on that middle edge. -/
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
              simpa using (K.face_degen_lt 1 τ.simplex (i := 0) (j := 2) (by omega) (by omega))
      _ = K.degen 1 1 q.simplex := by rw [τ.face0]
      _ = (K.reflPath2 q).toTriangle.simplex := rfl
  · calc
      K.face 2 1 (K.degen 2 2 τ.simplex)
          = K.degen 1 1 (K.face 1 1 τ.simplex) := by
              simpa using (K.face_degen_lt 1 τ.simplex (i := 1) (j := 2) (by omega) (by omega))
      _ = K.degen 1 1 m.simplex := by rw [τ.face1]
      _ = (K.reflPath2 m).toTriangle.simplex := rfl
  · simpa using (K.face_degen_eq 1 τ.simplex (i := 2) (by omega))
  · simpa using (K.face_degen_succ 1 τ.simplex (i := 2) (by omega))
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
        simpa using ω₂.face0.trans ε.face1.symm
      · rcases hrest with h03 | hrest
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face2.symm
        · rcases hrest with h04 | hrest
          · rcases h04 with ⟨rfl, rfl⟩
            simpa using ρ.face0.trans ε.face3.symm
          · rcases hrest with h23 | hrest
            · rcases h23 with ⟨rfl, rfl⟩
              simpa using ω₁.face2.trans ω₂.face2.symm
            · rcases hrest with h24 | h34
              · rcases h24 with ⟨rfl, rfl⟩
                simpa using ρ.face2.trans ω₂.face3.symm
              · rcases h34 with ⟨rfl, rfl⟩
                simpa using ρ.face3.trans ω₁.face3.symm }
def KanComplex.tetrahedronPath3Simplex (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c} {p02 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α β : K.Path2 p02 p03}
    {τ2 : K.Triangle p01 p03 p13} {τ3 : K.Triangle p01 p02 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ3)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ3) : K.Simplex 4 :=
  K.fill (K.tetrahedronPath3Horn ω₁ ω₂)
/-- Two tetrahedra with the same outer boundary and a front face coming from a
semantic 2-cell induce a semantic 3-cell between their middle faces. -/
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
              simpa using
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
              simpa using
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
              simpa using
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
              simpa using
                (K.face_face 2 (K.tetrahedronPath3Simplex ω₁ ω₂)
                  (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p02).simplex := ρ.face1
/-- Two tetrahedra with the same middle and outer boundary induce a semantic
3-cell between their front faces. -/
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
          simpa using ω₂.face1.trans ε.face1.symm
        · rcases hrest with h13 | hrest
          · rcases h13 with ⟨rfl, rfl⟩
            simpa using ω₁.face1.trans ε.face2.symm
          · rcases hrest with h14 | hrest
            · rcases h14 with ⟨rfl, rfl⟩
              simpa using ρ.face1.trans ε.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using ω₁.face2.trans ω₂.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using ρ.face2.trans ω₂.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using ρ.face3.trans ω₁.face3.symm }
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
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h1]
      _ = (K.reflPath2 (K.reflPath c)).simplex := ε.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 0 ω₂.simplex := by rw [h2]
      _ = γ₂.simplex := ω₂.face0
  · have h3 : K.face 3 3 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 0 ω₁.simplex := by rw [h3]
      _ = γ₁.simplex := ω₁.face0
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 0 (K.fill Λ))
          = K.face 2 0 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 3) (by omega) (by omega))
      _ = K.face 2 0 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p12).simplex := ρ.face0
/-- A semantic 3-cell between the front faces of two tetrahedra with identical
remaining boundary induces a semantic 3-cell between their middle faces. -/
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
          simpa using ω₂.face0.trans κ.toTetrahedron.face1.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ω₁.face0.trans κ.toTetrahedron.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using ρ.face0.trans κ.toTetrahedron.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using ω₁.face2.trans ω₂.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using ρ.face2.trans ω₂.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using ρ.face3.trans ω₁.face3.symm }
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
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 κ.toTetrahedron.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath c)).simplex := κ.toTetrahedron.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω₂.simplex := by rw [h2]
      _ = β.simplex := ω₂.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h3]
      _ = α.simplex := ω₁.face1
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h4]
      _ = (K.reflPath2 p02).simplex := ρ.face1
/-- Replace the middle face of a tetrahedron along a semantic 3-cell while
keeping the front and outer faces fixed. -/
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
          simpa using Κ.toTetrahedron.face0.trans ε.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ω.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using ρ.face0.trans ε.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using ω.face1.trans Κ.toTetrahedron.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using ρ.face1.trans Κ.toTetrahedron.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using ρ.face3.trans ω.face3.symm }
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
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ = γ.toTriangle.simplex := ε.face1
  · have h1 : K.face 3 1 (K.fill Λ) = Κ.toTetrahedron.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 Κ.toTetrahedron.simplex := by rw [h1]
      _ = β.toTriangle.simplex := Κ.toTetrahedron.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω.simplex := by rw [h3]
      _ = τ2.simplex := ω.face2
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h4]
      _ = τ3.simplex := ρ.face2
def KanComplex.tetrahedronComparisonHorn (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c}
    {p021 p022 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α : K.Path2 p021 p03} {β : K.Path2 p022 p03}
    {δ : K.Path2 p021 p022}
    {τ2 : K.Triangle p01 p03 p13}
    {τ31 : K.Triangle p01 p021 p12} {τ32 : K.Triangle p01 p022 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ31)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ32)
    (κ : K.Tetrahedron (K.reflPath2 p12).toTriangle δ.toTriangle τ32 τ31) :
    Horn K.toSimplicialSet 3 1 :=
  let ε := (K.reflPath3 γ).toTetrahedron
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then ε.simplex
      else if h2 : i = 2 then ω₂.simplex
      else if h3 : i = 3 then ω₁.simplex
      else κ.simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases :
          (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
            (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
        omega
      rcases hij_cases with h02 | hrest
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using ω₂.face0.trans ε.face1.symm
      · rcases hrest with h03 | hrest
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face2.symm
        · rcases hrest with h04 | hrest
          · rcases h04 with ⟨rfl, rfl⟩
            simpa using κ.face0.trans ε.face3.symm
          · rcases hrest with h23 | hrest
            · rcases h23 with ⟨rfl, rfl⟩
              simpa using ω₁.face2.trans ω₂.face2.symm
            · rcases hrest with h24 | h34
              · rcases h24 with ⟨rfl, rfl⟩
                simpa using κ.face2.trans ω₂.face3.symm
              · rcases h34 with ⟨rfl, rfl⟩
                simpa using κ.face3.trans ω₁.face3.symm }
def KanComplex.tetrahedronComparisonSimplex (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c}
    {p021 p022 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α : K.Path2 p021 p03} {β : K.Path2 p022 p03}
    {δ : K.Path2 p021 p022}
    {τ2 : K.Triangle p01 p03 p13}
    {τ31 : K.Triangle p01 p021 p12} {τ32 : K.Triangle p01 p022 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ31)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ32)
    (κ : K.Tetrahedron (K.reflPath2 p12).toTriangle δ.toTriangle τ32 τ31) :
    K.Simplex 4 :=
  K.fill (K.tetrahedronComparisonHorn ω₁ ω₂ κ)
/-- A 4-simplex comparison between two tetrahedra with the same front face and
same second outer face, but possibly different last outer faces linked by a
comparison 2-cell, yields a new boundary-aware tetrahedron comparing their
middle 2-cells. -/
def KanComplex.tetrahedronComparisonTetrahedron (K : KanComplex) {a b c : K.Obj}
    {p01 : K.PathSpace a b} {p12 p13 : K.PathSpace b c}
    {p021 p022 p03 : K.PathSpace a c}
    {γ : K.Path2 p12 p13} {α : K.Path2 p021 p03} {β : K.Path2 p022 p03}
    {δ : K.Path2 p021 p022}
    {τ2 : K.Triangle p01 p03 p13}
    {τ31 : K.Triangle p01 p021 p12} {τ32 : K.Triangle p01 p022 p12}
    (ω₁ : K.Tetrahedron γ.toTriangle α.toTriangle τ2 τ31)
    (ω₂ : K.Tetrahedron γ.toTriangle β.toTriangle τ2 τ32)
    (κ : K.Tetrahedron (K.reflPath2 p12).toTriangle δ.toTriangle τ32 τ31) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath c)).toTriangle
      β.toTriangle
      α.toTriangle
      δ.toTriangle := by
  let Λ := K.tetrahedronComparisonHorn ω₁ ω₂ κ
  let ε := (K.reflPath3 γ).toTetrahedron
  refine
    { simplex := K.face 3 1 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 1 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ))
          = K.face 2 0 (K.face 3 0 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)) := by
              simpa using
                (K.face_face 2 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)
                  (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath c)).simplex := ε.face0
  · have h2 : K.face 3 2 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ))
          = K.face 2 1 (K.face 3 2 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)) := by
              symm
              simpa using
                (K.face_face 2 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)
                  (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω₂.simplex := by rw [h2]
      _ = β.simplex := ω₂.face1
  · have h3 : K.face 3 3 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ) = ω₁.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 1 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ))
          = K.face 2 1 (K.face 3 3 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)) := by
              symm
              simpa using
                (K.face_face 2 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)
                  (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h3]
      _ = α.simplex := ω₁.face1
  · have h4 : K.face 3 4 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ))
          = K.face 2 1 (K.face 3 4 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)) := by
              symm
              simpa using
                (K.face_face 2 (K.tetrahedronComparisonSimplex ω₁ ω₂ κ)
                  (i := 1) (j := 3) (by omega) (by omega))
       _ = K.face 2 1 κ.simplex := by rw [h4]
       _ = δ.simplex := κ.face1
/-- A semantic 3-cell between the last faces of two tetrahedra with identical
front and middle faces induces a semantic 3-cell between their second outer
faces. This is the face-2 analogue of `tetrahedronComparisonTetrahedron`,
specialized to the degenerate front boundary that appears in `trans` fillers. -/
def KanComplex.tetrahedronFace2Path3 (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} {θ : K.Path2 q r}
    {η₁ η₂ : K.Path2 p q} {μ₁ μ₂ : K.Path2 p r}
    (κ : K.Path3 η₁ η₂)
    (ω₁ : K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      θ.toTriangle
      μ₁.toTriangle
      η₁.toTriangle)
    (ω₂ : K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      θ.toTriangle
      μ₂.toTriangle
      η₂.toTriangle) :
    K.Path3 μ₁ μ₂ := by
  let ε := (K.reflPath3 (K.reflPath2 (K.reflPath b))).toTetrahedron
  let Λ : Horn K.toSimplicialSet 3 3 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₂.simplex
        else if h2 : i = 2 then ω₁.simplex
        else κ.toTetrahedron.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₂.face0.trans ε.face0.symm
        · rcases hrest with h02 | hrest
          · rcases h02 with ⟨rfl, rfl⟩
            simpa using ω₁.face0.trans ε.face1.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.toTetrahedron.face0.trans ε.face3.symm
            · rcases hrest with h12 | hrest
              · rcases h12 with ⟨rfl, rfl⟩
                simpa using ω₁.face1.trans ω₂.face1.symm
              · rcases hrest with h14 | h24
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.toTetrahedron.face1.trans ω₂.face3.symm
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using κ.toTetrahedron.face2.trans ω₁.face3.symm }
  refine
    { simplex := K.face 3 3 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 0 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := ε.face2
  · have h1 : K.face 3 1 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 1 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h1]
      _ = μ₂.simplex := ω₂.face2
  · have h2 : K.face 3 2 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 2 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₁.simplex := by rw [h2]
      _ = μ₁.simplex := ω₁.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.toTetrahedron.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 3 (K.fill Λ))
          = K.face 2 3 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 3) (j := 3) (by omega) (by omega))
       _ = K.face 2 3 κ.toTetrahedron.simplex := by rw [h4]
       _ = (K.reflPath2 p).simplex := κ.toTetrahedron.face3
/-- Dually, a semantic 3-cell between the second outer faces of two tetrahedra
with identical front and middle faces induces a semantic 3-cell between their
last faces. This is the face-3 converse to `tetrahedronFace2Path3` for the same
degenerate front boundary. -/
def KanComplex.tetrahedronFace3Path3 (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} {θ : K.Path2 q r}
    {η₁ η₂ : K.Path2 p q} {μ₁ μ₂ : K.Path2 p r}
    (κ : K.Path3 μ₁ μ₂)
    (ω₁ : K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      θ.toTriangle
      μ₁.toTriangle
      η₁.toTriangle)
    (ω₂ : K.Tetrahedron
      (K.reflPath2 (K.reflPath b)).toTriangle
      θ.toTriangle
      μ₂.toTriangle
      η₂.toTriangle) :
    K.Path3 η₁ η₂ := by
  let ε := (K.reflPath3 (K.reflPath2 (K.reflPath b))).toTetrahedron
  let Λ : Horn K.toSimplicialSet 3 4 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₂.simplex
        else if h2 : i = 2 then ω₁.simplex
        else κ.toTetrahedron.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
              (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₂.face0.trans ε.face0.symm
        · rcases hrest with h02 | hrest
          · rcases h02 with ⟨rfl, rfl⟩
            simpa using ω₁.face0.trans ε.face1.symm
          · rcases hrest with h03 | hrest
            · rcases h03 with ⟨rfl, rfl⟩
              simpa using κ.toTetrahedron.face0.trans ε.face2.symm
            · rcases hrest with h12 | hrest
              · rcases h12 with ⟨rfl, rfl⟩
                simpa using ω₁.face1.trans ω₂.face1.symm
              · rcases hrest with h13 | h23
                · rcases h13 with ⟨rfl, rfl⟩
                  simpa using κ.toTetrahedron.face1.trans ω₂.face2.symm
                · rcases h23 with ⟨rfl, rfl⟩
                  simpa using κ.toTetrahedron.face2.trans ω₁.face2.symm }
  refine
    { simplex := K.face 3 4 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 4 (K.fill Λ))
          = K.face 2 3 (K.face 3 0 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.reflPath b)).simplex := ε.face3
  · have h1 : K.face 3 1 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 4 (K.fill Λ))
          = K.face 2 3 (K.face 3 1 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 ω₂.simplex := by rw [h1]
      _ = η₂.simplex := ω₂.face3
  · have h2 : K.face 3 2 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 4 (K.fill Λ))
          = K.face 2 3 (K.face 3 2 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 ω₁.simplex := by rw [h2]
      _ = η₁.simplex := ω₁.face3
  · have h3 : K.face 3 3 (K.fill Λ) = κ.toTetrahedron.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 4 (K.fill Λ))
          = K.face 2 3 (K.face 3 3 (K.fill Λ)) := by
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 3) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 κ.toTetrahedron.simplex := by rw [h3]
      _ = (K.reflPath2 p).simplex := κ.toTetrahedron.face3
/-- Vertical composition of semantic 2-cells is congruent in its left argument
up to semantic 3-cells. -/
def KanComplex.transCongrLeftPath3 (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} {η₁ η₂ : K.Path2 p q}
    (Κ : K.Path3 η₁ η₂) (θ : K.Path2 q r) :
    K.Path3 (K.transPath2 η₁ θ) (K.transPath2 η₂ θ) :=
  K.tetrahedronFace2Path3 Κ
    (K.transFillerTetrahedron η₁ θ)
    (K.transFillerTetrahedron η₂ θ)
/-- Vertical composition of semantic 2-cells is congruent in its right argument
up to semantic 3-cells. -/
def KanComplex.transCongrRightPath3 (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} (η : K.Path2 p q)
    {θ₁ θ₂ : K.Path2 q r} (Κ : K.Path3 θ₁ θ₂) :
    K.Path3 (K.transPath2 η θ₁) (K.transPath2 η θ₂) :=
  K.tetrahedronFace2Path3 (K.reflPath3 η)
    (K.tetrahedronReplaceFace1 Κ (K.transFillerTetrahedron η θ₁))
    (K.transFillerTetrahedron η θ₂)
/-- The auxiliary triangle whose comparison with the chosen composition
triangle yields the semantic associator 2-cell. -/
def KanComplex.assocTriangle (K : KanComplex) {a b c d : K.Obj}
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
          simpa using (K.compTriangle (K.compPath p q) r).face0.trans
            (K.compTriangle q r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face0.trans
            (K.compTriangle q r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face1.trans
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
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q r).simplex := by rw [h0]
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle (K.compPath p q) r).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle (K.compPath p q) r).simplex := by rw [h1]
      _ = (K.compPath (K.compPath p q) r).simplex := (K.compTriangle (K.compPath p q) r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p q).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ))
          = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 (K.compTriangle p q).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p q).face2
/-- Associativity of semantic path composition, as a semantic 2-cell. -/
def KanComplex.associatorPath2 (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) :
    K.Path2 (K.compPath (K.compPath p q) r) (K.compPath p (K.compPath q r)) :=
  K.trianglePath2 (K.assocTriangle p q r) (K.compTriangle p (K.compPath q r))
/-- The tetrahedron whose middle face is the associator 2-cell. -/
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
/-- The auxiliary triangle whose comparison with the chosen composition
triangle yields right whiskering of a semantic 2-cell. -/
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
          simpa using (K.compTriangle p r).face0.trans
            (K.sourceDegenerateTriangle r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using αinv.face0.trans (K.sourceDegenerateTriangle r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using αinv.face1.trans (K.compTriangle p r).face2.symm }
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
              simpa using (K.face_face 1 (K.fill Λ) (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.sourceDegenerateTriangle r).simplex := by rw [h0]
      _ = r.simplex := (K.sourceDegenerateTriangle r).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.compTriangle p r).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle p r).simplex := by rw [h1]
      _ = (K.compPath p r).simplex := (K.compTriangle p r).face1
  · have h3 : K.face 2 3 (K.fill Λ) = αinv.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ))
          = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ) (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 αinv.simplex := by rw [h3]
      _ = q.simplex := αinv.face2
/-- Right whiskering of semantic 2-cells by a semantic 1-path. -/
def KanComplex.whiskerRightPath2 (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Path2 (K.compPath p r) (K.compPath q r) :=
  K.trianglePath2 (K.whiskerRightTriangle α r) (K.compTriangle q r)
/-- The tetrahedron whose middle face compares right whiskering against the
chosen composition triangle. -/
def KanComplex.whiskerRightTetrahedron (K : KanComplex) {a b c : K.Obj}
    {p q : K.PathSpace a b} (α : K.Path2 p q) (r : K.PathSpace b c) :
    K.Tetrahedron
      (K.reflPath2 r).toTriangle
      (K.whiskerRightPath2 α r).toTriangle
      (K.compTriangle q r)
      (K.whiskerRightTriangle α r) :=
  K.triangleComparisonTetrahedron (K.whiskerRightTriangle α r) (K.compTriangle q r)
def KanComplex.whiskerLeftHorn (K : KanComplex) {x a b : K.Obj}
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
        simpa using (K.compTriangle r q).face0.trans α.face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle r p).face0.trans α.face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle r p).face2.trans (K.compTriangle r q).face2.symm }
def KanComplex.whiskerLeftSimplex (K : KanComplex) {x a b : K.Obj}
    (r : K.PathSpace x a) {p q : K.PathSpace a b} (α : K.Path2 p q) :
    K.Simplex 3 :=
  K.fill (K.whiskerLeftHorn r α)
/-- Left whiskering of semantic 2-cells by a semantic 1-path, obtained by
filling the tetrahedron whose other faces are the original 2-cell and the two
composition triangles. -/
def KanComplex.whiskerLeftPath2 (K : KanComplex) {x a b : K.Obj}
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
              simpa using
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
              simpa using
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
              simpa using
                (K.face_face 1 (K.whiskerLeftSimplex r α)
                  (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle r p).simplex := by rw [h3]
      _ = (K.compPath r p).simplex := (K.compTriangle r p).face1
/-- The tetrahedron filled in the definition of left whiskering. -/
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
  · simpa [KanComplex.whiskerLeftSimplex, KanComplex.whiskerLeftHorn, Λ] using
      (K.fill_spec Λ (i := 2) (by omega) (by omega))
  · simpa [KanComplex.whiskerLeftSimplex, KanComplex.whiskerLeftHorn, Λ] using
      (K.fill_spec Λ (i := 3) (by omega) (by omega))
/-- The horn filler used to define `whiskerRightTriangle` is itself a
boundary-aware tetrahedron whose final face is the symmetric 2-cell. -/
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
          simpa using (K.compTriangle p r).face0.trans
            (K.sourceDegenerateTriangle r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using αinv.face0.trans (K.sourceDegenerateTriangle r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using αinv.face1.trans (K.compTriangle p r).face2.symm }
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
/-- The raw tetrahedron filled to define `assocTriangle`. -/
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
          simpa using (K.compTriangle (K.compPath p q) r).face0.trans
            (K.compTriangle q r).face0.symm
        · rcases h03 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face0.trans
            (K.compTriangle q r).face2.symm
        · rcases h13 with ⟨rfl, rfl⟩
          simpa using (K.compTriangle p q).face1.trans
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
/-- Composing `q` on the left with the chosen composition triangle for `(r, s)`
produces the triangle whose outer edges are `q · r` and `s`. -/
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
        simpa using (K.compTriangle q (K.compPath r s)).face0.trans
          (K.compTriangle r s).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle q r).face0.trans
          (K.compTriangle r s).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle q r).face2.trans
          (K.compTriangle q (K.compPath r s)).face2.symm }
/-- The left-whiskered composition triangle whose edges are `q · r`,
`q · (r · s)`, and `s`. -/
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
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.compTriangle r s).simplex := by rw [h0]
      _ = s.simplex := (K.compTriangle r s).face0
  · have h2 : K.face 2 2 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := by rw [h2]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle q r).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q r).simplex := by rw [h3]
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
/-- The raw tetrahedron filled to define `whiskerLeftCompTriangle`. -/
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
/-- The right-back triangle for pentagon coherence: it keeps the left edge `p`
fixed, uses the fully right-associated tail `q · (r · s)` as the outer edge,
and lands at the fully left-associated composite `((p · q) · r) · s`. -/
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
        simpa using (K.assocTriangle (K.compPath p q) r s).face0.trans
          (K.compTriangle q (K.compPath r s)).face0.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p q).face0.trans
          (K.compTriangle q (K.compPath r s)).face2.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p q).face1.trans
          (K.assocTriangle (K.compPath p q) r s).face2.symm }
/-- The triangle on the back face of the pentagon comparison: it compares the
fully right-associated tail `q · (r · s)` against the fully left-associated
composite `((p · q) · r) · s` while keeping the left edge `p` explicit. -/
def KanComplex.pentagonRightBackTriangle (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Triangle
      p
      (K.compPath (K.compPath (K.compPath p q) r) s)
      (K.compPath q (K.compPath r s)) := by
  let Λ := K.pentagonRightBackHorn p q r s
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := by rw [h0]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h1 : K.face 2 1 (K.fill Λ) = (K.assocTriangle (K.compPath p q) r s).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.assocTriangle (K.compPath p q) r s).simplex := by rw [h1]
      _ = (K.compPath (K.compPath (K.compPath p q) r) s).simplex :=
        (K.assocTriangle (K.compPath p q) r s).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p q).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ))
          = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 (K.compTriangle p q).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p q).face2
/-- The raw tetrahedron filled to define `pentagonRightBackTriangle`. -/
def KanComplex.pentagonRightBackFillerTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.compTriangle q (K.compPath r s))
      (K.assocTriangle (K.compPath p q) r s)
      (K.pentagonRightBackTriangle p q r s)
      (K.compTriangle p q) := by
  let Λ := K.pentagonRightBackHorn p q r s
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 1) (by omega) (by omega)
  · change K.face 2 2 (K.fill Λ) = (K.pentagonRightBackTriangle p q r s).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)
def KanComplex.pentagonInnerBackHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 2 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then (K.whiskerLeftCompTriangle q r s).simplex
      else if h1 : i = 1 then
        (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex
      else (K.compTriangle p (K.compPath q r)).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
        omega
      rcases hij_cases with h01 | h03 | h13
      · rcases h01 with ⟨rfl, rfl⟩
        simpa using
          (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face0.trans
            (K.whiskerLeftCompTriangle q r s).face0.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using
          (K.compTriangle p (K.compPath q r)).face0.trans
            (K.whiskerLeftCompTriangle q r s).face2.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using
          (K.compTriangle p (K.compPath q r)).face1.trans
            (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face2.symm }
/-- Auxiliary back triangle for the corrected pentagon step-1 geometry. It has the
same outer boundary as `pentagonRightBackTriangle`, but is obtained directly from
the whiskered front and right faces. -/
def KanComplex.pentagonInnerBackTriangle (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Triangle
      p
      (K.compPath (K.compPath (K.compPath p q) r) s)
      (K.compPath q (K.compPath r s)) := by
  let Λ := K.pentagonInnerBackHorn p q r s
  refine
    { simplex := K.face 2 2 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.fill Λ) = (K.whiskerLeftCompTriangle q r s).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 0 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.whiskerLeftCompTriangle q r s).simplex := by rw [h0]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.whiskerLeftCompTriangle q r s).face1
  · have h1 :
      K.face 2 1 (K.fill Λ) =
        (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 2 (K.fill Λ))
          = K.face 1 1 (K.face 2 1 (K.fill Λ)) := by
              simpa using (K.face_face 1 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex := by
            rw [h1]
      _ = (K.compPath (K.compPath (K.compPath p q) r) s).simplex :=
            (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle p (K.compPath q r)).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 2 (K.fill Λ))
          = K.face 1 2 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 1 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 1 2 (K.compTriangle p (K.compPath q r)).simplex := by rw [h3]
      _ = p.simplex := (K.compTriangle p (K.compPath q r)).face2
/-- The raw tetrahedron filled to define `pentagonInnerBackTriangle`. -/
def KanComplex.pentagonInnerBackFillerTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.whiskerLeftCompTriangle q r s)
      (K.whiskerRightTriangle (K.associatorPath2 p q r) s)
      (K.pentagonInnerBackTriangle p q r s)
      (K.compTriangle p (K.compPath q r)) := by
  let Λ := K.pentagonInnerBackHorn p q r s
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 1) (by omega) (by omega)
  · change K.face 2 2 (K.fill Λ) = (K.pentagonInnerBackTriangle p q r s).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)
/-- Comparison tetrahedron between the directly whiskered back triangle and the
canonical right-back triangle already used in the pentagon route. -/
def KanComplex.pentagonInnerBackComparisonTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.trianglePath2
        (K.pentagonInnerBackTriangle p q r s)
        (K.pentagonRightBackTriangle p q r s)).toTriangle
      (K.pentagonRightBackTriangle p q r s)
      (K.pentagonInnerBackTriangle p q r s) :=
  K.triangleComparisonTetrahedron
    (K.pentagonInnerBackTriangle p q r s)
    (K.pentagonRightBackTriangle p q r s)
/-- Boundary-aware back-face comparison for the pentagon law: it packages the
left-side associator `((p · q), r, s)` against the triangle on the right route
whose outer edge is `q · (r · s)`. -/
def KanComplex.pentagonBackComparisonTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.associatorPath2 (K.compPath p q) r s).toTriangle
      (K.assocTriangle p q (K.compPath r s))
      (K.pentagonRightBackTriangle p q r s) := by
  let ε := K.reflTriangleTetrahedron (K.compTriangle q (K.compPath r s))
  let ω₁ := K.associatorTetrahedron (K.compPath p q) r s
  let ω₂ := K.assocTriangleFillerTetrahedron p q (K.compPath r s)
  let κ := K.pentagonRightBackFillerTetrahedron p q r s
  let Λ : Horn K.toSimplicialSet 3 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₁.simplex
        else if h3 : i = 3 then ω₂.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ω₂.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using ω₂.face1.trans ω₁.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω₁.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using κ.face3.trans ω₂.face3.symm }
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
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle.simplex := ε.face1
  · have h1 : K.face 3 1 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h1]
      _ = (K.associatorPath2 (K.compPath p q) r s).toTriangle.simplex := ω₁.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h3]
      _ = (K.assocTriangle p q (K.compPath r s)).simplex := ω₂.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = (K.pentagonRightBackTriangle p q r s).simplex := κ.face2
/-- Front bridge for pentagon coherence: it compares the reflexive front face on
`q · (r · s)` with the actual associator `(q, r, s)`, while exposing the
triangle comparison between the two outer triangles as the last face. -/
def KanComplex.pentagonFrontBridgeTetrahedron (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath e)).toTriangle
      (K.associatorPath2 q r s).toTriangle
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.trianglePath2
        (K.compTriangle q (K.compPath r s))
        (K.assocTriangle q r s)).toTriangle :=
  K.tetrahedronComparisonTetrahedron
    (K.reflTriangleTetrahedron (K.compTriangle q (K.compPath r s)))
    (K.associatorTetrahedron q r s)
    (K.triangleComparisonTetrahedron
      (K.compTriangle q (K.compPath r s))
      (K.assocTriangle q r s))
/-- The front 2-cell obtained by comparing the directly whiskered composition
triangle against the ordinary composition triangle on `(q · r, s)`. -/
def KanComplex.pentagonWhiskerFrontPath2 (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Path2
      (K.compPath q (K.compPath r s))
      (K.compPath (K.compPath q r) s) :=
  K.trianglePath2
    (K.whiskerLeftCompTriangle q r s)
    (K.compTriangle (K.compPath q r) s)
/-- A front-boundary tetrahedron comparing the whiskered front pentagon face with
the reverse triangle comparison attached to the associator on `(q, r, s)`. -/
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
          simpa using ω₂.face0.trans ε.face1.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ω₁.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using ρ.face0.trans ε.face3.symm
            · rcases hrest with h23 | hrest
              · rcases h23 with ⟨rfl, rfl⟩
                simpa using ω₁.face2.trans ω₂.face2.symm
              · rcases hrest with h24 | h34
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using ρ.face2.trans ω₂.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using ρ.face3.trans ω₁.face3.symm }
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
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 2 0 ε.simplex := by rw [h0]
      _ = (K.reflPath2 s).toTriangle.simplex := ε.face0
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 2 (K.fill Λ)) := by
              symm
              simpa using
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
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h3]
      _ = (K.compTriangle (K.compPath q r) s).simplex := ω₁.face1
  · have h4 : K.face 3 4 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 1 (K.fill Λ))
          = K.face 2 1 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 2 (K.fill Λ) (i := 1) (j := 3) (by omega) (by omega))
      _ = K.face 2 1 ρ.simplex := by rw [h4]
      _ = (K.whiskerLeftCompTriangle q r s).simplex := ρ.face1
/-- The directly whiskered front pentagon 2-cell is 3-homotopic to the reverse
front comparison built from the chosen associator triangle. -/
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
/-- The reflexive 2-cell on `p` is connected to its chosen symmetry by a
normalized tetrahedron. -/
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
/-- Auxiliary tetrahedron for symmetry of triangle comparisons: it fixes the two
outer triangles and replaces the front reflexive face by its chosen symmetry. -/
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
          simpa using ω.face0.trans σ.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ρ.face0.trans σ.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans σ.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using ρ.face1.trans ω.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using κ.face3.trans ρ.face3.symm }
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
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 σ.simplex := by rw [h0]
      _ = (K.symmPath2 (K.reflPath2 q)).toTriangle.simplex := σ.face1
  · have h1 : K.face 3 1 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω.simplex := by rw [h1]
      _ = (K.symmPath2 (K.trianglePath2 τ₁ τ₂)).toTriangle.simplex := ω.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h3]
      _ = τ₁.simplex := ρ.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = τ₂.simplex := κ.face2
/-- Boundary-aware tetrahedron relating comparison with the first and last
triangle directly to the composite of the two intermediate comparison 2-cells. -/
def KanComplex.trianglePath2TransBoundaryTetrahedron (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b} {l m n : K.PathSpace a c}
    {q : K.PathSpace b c}
    (τ₁ : K.Triangle p l q) (τ₂ : K.Triangle p m q) (τ₃ : K.Triangle p n q) :
    K.Tetrahedron
      (K.reflPath2 q).toTriangle
      (K.transPath2 (K.trianglePath2 τ₁ τ₂) (K.trianglePath2 τ₂ τ₃)).toTriangle
      τ₃
      τ₁ := by
  let ε := K.reflTriangleTetrahedron ((K.reflPath2 q).toTriangle)
  let ω₁ :=
    K.transFillerTetrahedron
      (K.trianglePath2 τ₁ τ₂)
      (K.trianglePath2 τ₂ τ₃)
  let ω₂ := K.triangleComparisonTetrahedron τ₂ τ₃
  let κ := K.triangleComparisonTetrahedron τ₁ τ₂
  let Λ : Horn K.toSimplicialSet 3 3 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₁.simplex
        else if h2 : i = 2 then ω₂.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face0.symm
        · rcases hrest with h02 | hrest
          · rcases h02 with ⟨rfl, rfl⟩
            simpa using ω₂.face0.trans ε.face1.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h12 | hrest
              · rcases h12 with ⟨rfl, rfl⟩
                simpa using ω₂.face1.trans ω₁.face1.symm
              · rcases hrest with h14 | h24
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω₁.face3.symm
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using κ.face2.trans ω₂.face3.symm }
  refine
    { simplex := K.face 3 3 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 0 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ε.simplex := by rw [h0]
      _ = (K.reflPath2 q).toTriangle.simplex := ε.face2
  · have h1 : K.face 3 1 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₁.simplex := by rw [h1]
      _ = (K.transPath2 (K.trianglePath2 τ₁ τ₂) (K.trianglePath2 τ₂ τ₃)).toTriangle.simplex := ω₁.face2
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 2 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h2]
      _ = τ₃.simplex := ω₂.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 3 (K.fill Λ))
          = K.face 2 3 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 3) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 κ.simplex := by rw [h4]
      _ = τ₁.simplex := κ.face3
/-- Triangle comparison is compatible with vertical composition along a common
boundary triangle, up to a semantic 3-cell. -/
def KanComplex.trianglePath2TransPath3 (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b} {l m n : K.PathSpace a c}
    {q : K.PathSpace b c}
    (τ₁ : K.Triangle p l q) (τ₂ : K.Triangle p m q) (τ₃ : K.Triangle p n q) :
    K.Path3
      (K.trianglePath2 τ₁ τ₃)
      (K.transPath2 (K.trianglePath2 τ₁ τ₂) (K.trianglePath2 τ₂ τ₃)) :=
  K.tetrahedronPath3
    (K.triangleComparisonTetrahedron τ₁ τ₃)
    (K.trianglePath2TransBoundaryTetrahedron τ₁ τ₂ τ₃)
/-- Reversing the order of a triangle comparison computes the symmetry of the
original comparison 2-cell, up to a semantic 3-cell. -/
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
/-- Re-extending the comparison between `α.toTriangle` and a target triangle back
along `α` recovers that target 2-cell. -/
def KanComplex.transFromTriangleComparisonPath3 (K : KanComplex)
    {a b : K.Obj} {p q r : K.PathSpace a b}
    (α : K.Path2 p q) (β : K.Path2 p r) :
    K.Path3
      (K.transPath2 α (K.trianglePath2 α.toTriangle β.toTriangle))
      β :=
  K.tetrahedronFace2Path3
    (K.reflPath3 α)
    (K.transFillerTetrahedron α (K.trianglePath2 α.toTriangle β.toTriangle))
    (K.triangleComparisonTetrahedron α.toTriangle β.toTriangle)
/-- The scratch pentagon front face `χ` is the symmetry of the ordinary
associator `(q, r, s)` up to a semantic 3-cell. -/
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
/-- The direct pentagon whisker-front path already contracts to the symmetric
associator via the canonical front-triangle comparison. -/
def KanComplex.pentagonWhiskerFrontSymmAssociatorPath3 (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Path3
      (K.pentagonWhiskerFrontPath2 q r s)
      (K.symmPath2 (K.associatorPath2 q r s)) := by
  exact K.transPath3
    (K.pentagonWhiskerFrontComparisonPath3 q r s)
    (K.pentagonFrontSymmAssociatorPath3 q r s)
/-- Midpoint horn for the source-side square comparing
`(α ◁ η) ▷ δ` against `α ◁ (η ▷ δ)`. -/
def KanComplex.whiskerLeftWhiskerRightMidHorn (K : KanComplex)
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
        simpa using (K.compTriangle α (K.compPath γ δ)).face0.trans
          (K.whiskerRightPath2 η δ).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.assocTriangle α β δ).face0.trans
          (K.whiskerRightPath2 η δ).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.assocTriangle α β δ).face2.trans
          (K.compTriangle α (K.compPath γ δ)).face2.symm }
/-- Midpoint 2-cell whose left comparison is already constructive; the remaining
obstruction for `whiskerLeftWhiskerRight` is its right comparison against the
right-whiskered route. -/
def KanComplex.whiskerLeftWhiskerRightMidPath2 (K : KanComplex)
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
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.whiskerRightPath2 η δ).simplex := by rw [h0]
      _ = (K.reflPath d).simplex := (K.whiskerRightPath2 η δ).face0
  · have h2 : K.face 2 2 (K.fill Λ) = (K.compTriangle α (K.compPath γ δ)).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle α (K.compPath γ δ)).simplex := by rw [h2]
      _ = (K.compPath α (K.compPath γ δ)).simplex := (K.compTriangle α (K.compPath γ δ)).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.assocTriangle α β δ).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.assocTriangle α β δ).simplex := by rw [h3]
      _ = (K.compPath (K.compPath α β) δ).simplex := (K.assocTriangle α β δ).face1
/-- The midpoint horn itself, packaged as a tetrahedron. -/
def KanComplex.whiskerLeftWhiskerRightMidFillerTetrahedron (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron
      (K.whiskerRightPath2 η δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
      (K.compTriangle α (K.compPath γ δ))
      (K.assocTriangle α β δ) := by
  let Λ := K.whiskerLeftWhiskerRightMidHorn α η δ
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
/-- Boundary-aware tetrahedron encoding the already-proved left half of the source
square for `whiskerLeftWhiskerRight`. -/
def KanComplex.whiskerLeftWhiskerRightMidLeftComparisonTetrahedron
    (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath d)).toTriangle
      (K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ)).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
      (K.associatorPath2 α β δ).toTriangle :=
  K.tetrahedronComparisonTetrahedron
    (K.whiskerLeftWhiskerRightMidFillerTetrahedron α η δ)
    (K.whiskerLeftTetrahedron α (K.whiskerRightPath2 η δ))
    (K.associatorTetrahedron α β δ)
/-- The left half of the midpoint decomposition is constructive; only the right half
remains open. -/
def KanComplex.whiskerLeftWhiskerRightMidLeftPath3 (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Path3
      (K.trianglePath2
        (K.associatorPath2 α β δ).toTriangle
        (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle)
      (K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ)) :=
  K.tetrahedronPath3
    (K.triangleComparisonTetrahedron
      (K.associatorPath2 α β δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle)
    (K.whiskerLeftWhiskerRightMidLeftComparisonTetrahedron α η δ)
/-- Once the midpoint/right comparison is identified, the reduced triangle
comparison for `whiskerLeftWhiskerRight` follows by composing it with the
constructive left half. -/
def KanComplex.whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison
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
      (K.trianglePath2
        (K.associatorPath2 α β δ).toTriangle
        (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
      (K.transPath2
        (K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ))
        (K.symmPath2 (K.associatorPath2 α γ δ))) := by
  let Aβ := K.associatorPath2 α β δ
  let M := K.whiskerLeftWhiskerRightMidPath2 α η δ
  let W := K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ
  let L := K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ)
  exact K.transPath3
    (K.trianglePath2TransPath3 Aβ.toTriangle M.toTriangle W.toTriangle)
    (K.transPath3
      (K.transCongrRightPath3
        (K.trianglePath2 Aβ.toTriangle M.toTriangle)
        hRight)
      (K.transCongrLeftPath3
        (K.whiskerLeftWhiskerRightMidLeftPath3 α η δ)
        (K.symmPath2 (K.associatorPath2 α γ δ))))
/-- A WLWR boundary tetrahedron with symmetric-associator middle face already
determines the exact midpoint/front seed witness against the direct pentagon
whisker-front path. -/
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
  simpa [M, W] using
    (K.tetrahedronPath3
      (K.triangleComparisonTetrahedron M.toTriangle W.toTriangle)
      Ω')
/-- Once the reduced triangle comparison for right whiskering a left whisker is
identified, the full associator/interchange comparison follows by re-extending
along the left associator at `(α, β, δ)`. -/
def KanComplex.whiskerLeftWhiskerRightPath3FromTriangleComparison
    (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d)
    (hTri :
      K.Path3
        (K.trianglePath2
          (K.associatorPath2 α β δ).toTriangle
          (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
        (K.transPath2
          (K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ))
          (K.symmPath2 (K.associatorPath2 α γ δ)))) :
    K.Path3
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ)
      (K.transPath2
        (K.associatorPath2 α β δ)
        (K.transPath2
          (K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ))
          (K.symmPath2 (K.associatorPath2 α γ δ)))) := by
  let Aβ := K.associatorPath2 α β δ
  let W := K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ
  exact K.transPath3
    (K.symmPath3 (K.transFromTriangleComparisonPath3 Aβ W))
    (K.transCongrRightPath3 Aβ hTri)
/-- If the WLWR midpoint/right triangle comparison is identified with the direct
pentagon whisker-front path on `(α, γ, δ)`, the full reduced triangle
comparison follows by composing with the canonical whisker-front-to-symmetric
associator bridge and then reusing the constructive midpoint-left half. -/
def KanComplex.whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront
    (K : KanComplex)
    {a b c d : K.Obj} (α : K.PathSpace a b)
    {β γ : K.PathSpace b c} (η : K.Path2 β γ) (δ : K.PathSpace c d)
    (hMidFront :
      K.Path3
        (K.trianglePath2
          (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
          (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
        (K.pentagonWhiskerFrontPath2 α γ δ)) :
    K.Path3
      (K.trianglePath2
        (K.associatorPath2 α β δ).toTriangle
        (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
      (K.transPath2
        (K.whiskerLeftPath2 α (K.whiskerRightPath2 η δ))
        (K.symmPath2 (K.associatorPath2 α γ δ))) := by
  have hRight :
      K.Path3
        (K.trianglePath2
          (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle
          (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle)
        (K.symmPath2 (K.associatorPath2 α γ δ)) := by
    exact K.transPath3
      hMidFront
      (K.pentagonWhiskerFrontSymmAssociatorPath3 α γ δ)
  exact K.whiskerLeftWhiskerRightTriangleComparisonFromMidpointRightComparison
    α η δ hRight
/-- The front-normalized pentagon step-1 tetrahedron: it replaces the whiskered
front comparison by the ordinary front comparison while keeping the same
whiskered middle face and inner back face. -/
def KanComplex.pentagonStep1BoundaryCoreTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.trianglePath2
        (K.compTriangle q (K.compPath r s))
        (K.assocTriangle q r s)).toTriangle
      (K.whiskerRightPath2 (K.associatorPath2 p q r) s).toTriangle
      (K.assocTriangle p (K.compPath q r) s)
      (K.pentagonInnerBackTriangle p q r s) := by
  let ε := K.pentagonFrontComparisonTetrahedron q r s
  let ω₁ := K.whiskerRightTetrahedron (K.associatorPath2 p q r) s
  let ω₂ := K.assocTriangleFillerTetrahedron p (K.compPath q r) s
  let κ := K.pentagonInnerBackFillerTetrahedron p q r s
  let Λ : Horn K.toSimplicialSet 3 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₁.simplex
        else if h3 : i = 3 then ω₂.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ω₂.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using ω₂.face1.trans ω₁.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω₁.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using κ.face3.trans ω₂.face3.symm }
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
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ =
        (K.trianglePath2
          (K.compTriangle q (K.compPath r s))
          (K.assocTriangle q r s)).toTriangle.simplex := ε.face1
  · have h1 : K.face 3 1 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω₁.simplex := by rw [h1]
      _ = (K.whiskerRightPath2 (K.associatorPath2 p q r) s).toTriangle.simplex := ω₁.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h3]
      _ = (K.assocTriangle p (K.compPath q r) s).simplex := ω₂.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = (K.pentagonInnerBackTriangle p q r s).simplex := κ.face2
/-- Boundary-aware step-1/2 tetrahedron with the normalized front face and the
inner back face still explicit. -/
def KanComplex.pentagonStep12BoundaryCoreTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.trianglePath2
        (K.compTriangle q (K.compPath r s))
        (K.assocTriangle q r s)).toTriangle
      (K.transPath2
        (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
        (K.associatorPath2 p (K.compPath q r) s)).toTriangle
      (K.compTriangle p (K.compPath (K.compPath q r) s))
      (K.pentagonInnerBackTriangle p q r s) := by
  let ε := K.reflTriangleTetrahedron
    ((K.trianglePath2
      (K.compTriangle q (K.compPath r s))
      (K.assocTriangle q r s)).toTriangle)
  let ω₁ := K.transFillerTetrahedron
    (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
    (K.associatorPath2 p (K.compPath q r) s)
  let ω₂ := K.associatorTetrahedron p (K.compPath q r) s
  let κ := K.pentagonStep1BoundaryCoreTetrahedron p q r s
  let Λ : Horn K.toSimplicialSet 3 3 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₁.simplex
        else if h2 : i = 2 then ω₂.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face0.symm
        · rcases hrest with h02 | hrest
          · rcases h02 with ⟨rfl, rfl⟩
            simpa using ω₂.face0.trans ε.face1.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h12 | hrest
              · rcases h12 with ⟨rfl, rfl⟩
                simpa using ω₂.face1.trans ω₁.face1.symm
              · rcases hrest with h14 | h24
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω₁.face3.symm
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using κ.face2.trans ω₂.face3.symm }
  refine
    { simplex := K.face 3 3 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 0 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ε.simplex := by rw [h0]
      _ =
        (K.trianglePath2
          (K.compTriangle q (K.compPath r s))
          (K.assocTriangle q r s)).toTriangle.simplex := ε.face2
  · have h1 : K.face 3 1 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₁.simplex := by rw [h1]
      _ =
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s)).toTriangle.simplex := ω₁.face2
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 2 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h2]
      _ = (K.compTriangle p (K.compPath (K.compPath q r) s)).simplex := ω₂.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 3 (K.fill Λ))
          = K.face 2 3 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 3) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 κ.simplex := by rw [h4]
      _ = (K.pentagonInnerBackTriangle p q r s).simplex := κ.face3
/-- Boundary-aware step-1/2/3 tetrahedron: the front is now normalized all the
way to the reflexive 2-cell on `q · (r · s)`, and the only remaining noncanonical
face is the directly whiskered inner back triangle. -/
def KanComplex.pentagonStep123BoundaryCoreTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.transPath2
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s))).toTriangle
      (K.compTriangle p (K.compPath q (K.compPath r s)))
      (K.pentagonInnerBackTriangle p q r s) := by
  let ε := K.pentagonFrontBridgeTetrahedron q r s
  let ω₁ := K.transFillerTetrahedron
    (K.transPath2
      (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
      (K.associatorPath2 p (K.compPath q r) s))
    (K.whiskerLeftPath2 p (K.associatorPath2 q r s))
  let ω₂ := K.whiskerLeftTetrahedron p (K.associatorPath2 q r s)
  let κ := K.pentagonStep12BoundaryCoreTetrahedron p q r s
  let Λ : Horn K.toSimplicialSet 3 3 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₁.simplex
        else if h2 : i = 2 then ω₂.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face0.symm
        · rcases hrest with h02 | hrest
          · rcases h02 with ⟨rfl, rfl⟩
            simpa using ω₂.face0.trans ε.face1.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h12 | hrest
              · rcases h12 with ⟨rfl, rfl⟩
                simpa using ω₂.face1.trans ω₁.face1.symm
              · rcases hrest with h14 | h24
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω₁.face3.symm
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using κ.face2.trans ω₂.face3.symm }
  refine
    { simplex := K.face 3 3 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 0 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle.simplex := ε.face2
  · have h1 : K.face 3 1 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₁.simplex := by rw [h1]
      _ =
        (K.transPath2
          (K.transPath2
            (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
            (K.associatorPath2 p (K.compPath q r) s))
          (K.whiskerLeftPath2 p (K.associatorPath2 q r s))).toTriangle.simplex := ω₁.face2
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 2 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h2]
      _ = (K.compTriangle p (K.compPath q (K.compPath r s))).simplex := ω₂.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 3 (K.fill Λ))
          = K.face 2 3 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 3) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 κ.simplex := by rw [h4]
      _ = (K.pentagonInnerBackTriangle p q r s).simplex := κ.face3
/-- Canonical right boundary for the left-associated composite side of the
pentagon: it already has the reflexive front and chosen right-back face, but it
stops before comparing against the whiskered-right route. -/
def KanComplex.pentagonRightBoundaryCoreTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.transPath2
        (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s))).toTriangle
      (K.compTriangle p (K.compPath q (K.compPath r s)))
      (K.pentagonRightBackTriangle p q r s) := by
  let ε := K.reflTriangleTetrahedron
    ((K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle)
  let ω₁ := K.transFillerTetrahedron
    (K.associatorPath2 (K.compPath p q) r s)
    (K.associatorPath2 p q (K.compPath r s))
  let ω₂ := K.associatorTetrahedron p q (K.compPath r s)
  let κ := K.pentagonBackComparisonTetrahedron p q r s
  let Λ : Horn K.toSimplicialSet 3 3 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then ω₁.simplex
        else if h2 : i = 2 then ω₂.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using ω₁.face0.trans ε.face0.symm
        · rcases hrest with h02 | hrest
          · rcases h02 with ⟨rfl, rfl⟩
            simpa using ω₂.face0.trans ε.face1.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h12 | hrest
              · rcases h12 with ⟨rfl, rfl⟩
                simpa using ω₂.face1.trans ω₁.face1.symm
              · rcases hrest with h14 | h24
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω₁.face3.symm
                · rcases h24 with ⟨rfl, rfl⟩
                  simpa using κ.face2.trans ω₂.face3.symm }
  refine
    { simplex := K.face 3 3 (K.fill Λ)
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · have h0 : K.face 3 0 (K.fill Λ) = ε.simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 2 0 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 0 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle.simplex := ε.face2
  · have h1 : K.face 3 1 (K.fill Λ) = ω₁.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₁.simplex := by rw [h1]
      _ =
        (K.transPath2
          (K.associatorPath2 (K.compPath p q) r s)
          (K.associatorPath2 p q (K.compPath r s))).toTriangle.simplex := ω₁.face2
  · have h2 : K.face 3 2 (K.fill Λ) = ω₂.simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 3 (K.fill Λ))
          = K.face 2 2 (K.face 3 2 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω₂.simplex := by rw [h2]
      _ = (K.compTriangle p (K.compPath q (K.compPath r s))).simplex := ω₂.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 3 (K.fill Λ))
          = K.face 2 3 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 3) (j := 3) (by omega) (by omega))
      _ = K.face 2 3 κ.simplex := by rw [h4]
      _ = (K.pentagonRightBackTriangle p q r s).simplex := κ.face3
def FunctorSpace (K : KanComplex) : Type := K.Obj → K.Obj
/-- A reflexive Kan complex (Definition 2.7) is a Kan complex K equipped with:
    - F : K → [K → K] (evaluation/application map)
    - G : [K → K] → K (abstraction map)
    - η-law: F(G(f))(x) = f(x) for all functions f and objects x
    This captures the idea that K has enough structure to interpret λ-abstraction
    and application, with the η-law ensuring that abstracting and then applying
    gives back the original function. -/
structure ReflexiveKanComplex extends KanComplex where
  F : toKanComplex.Obj → FunctorSpace toKanComplex
  G : FunctorSpace toKanComplex → toKanComplex.Obj
  eta : ∀ (f : FunctorSpace toKanComplex) (x : toKanComplex.Obj), F (G f) x = f x
/-- An extensional Kan complex adds the ε-law to a reflexive Kan complex:
    ε: x = G(F(x)) for all objects x
    This ensures that every object can be recovered from its "function behavior",
    making the model fully extensional. Together with η, this gives us:
    - η: F(G(f)) = f (functions are determined by their graphs)
    - ε: G(F(x)) = x (objects are determined by their function behavior)
    In such models, β-reduction and η-reduction are both sound. -/
structure ExtensionalKanComplex extends ReflexiveKanComplex where
  epsilon : ∀ (x : toReflexiveKanComplex.Obj), x = G (F x)
namespace StrictExtensionalKanComplex
end StrictExtensionalKanComplex
def ReflexiveKanComplex.app (K : ReflexiveKanComplex) (a b : K.Obj) : K.Obj :=
  K.F a b
scoped infixl:70 " ·ₖ " => ReflexiveKanComplex.app
/-- A valuation assigns an object in K to each de Bruijn index.
    ρ(n) gives the interpretation of the variable with index n. -/
def Valuation (K : ReflexiveKanComplex) := Nat → K.Obj
/-- The interpretation function ⟦-⟧ : Term → (Valuation K → K.Obj) (Definition 2.8).
    This gives the denotational semantics of λ-terms in a reflexive Kan complex:
    - ⟦var n⟧ρ = ρ(n)              (variables look up in the valuation)
    - ⟦M N⟧ρ = F(⟦M⟧ρ)(⟦N⟧ρ)       (application uses the F map)
    - ⟦λM⟧ρ = G(f ↦ ⟦M⟧ρ[f/0])    (abstraction uses the G map)
    The key property is that β-reduction is sound when K is reflexive (using η-law),
    and η-reduction is sound when K is extensional (using ε-law). -/
noncomputable def interpret (K : ReflexiveKanComplex) (ρ : Valuation K) : Term → K.Obj
  | Term.var n => ρ n
  | Term.app M N => K.app (interpret K ρ M) (interpret K ρ N)
  | Term.lam M => K.G (fun f => interpret K (fun n => if n = 0 then f else ρ (n - 1)) M)
def Valuation.update {K : ReflexiveKanComplex} (ρ : Valuation K) (v : K.Obj) : Valuation K :=
  fun n => if n = 0 then v else ρ (n - 1)
/-- Helper: (n : Nat) + (1 : Int) converted back to Nat equals n + 1 -/
theorem nat_add_one_toNat (n : Nat) : (↑n + (1 : Int)).toNat = n + 1 := by
  have h : (↑n : Int) + 1 = ↑(n + 1) := by omega
  rw [h]
  exact Int.toNat_natCast (n + 1)
/-- General shift lemma: shifting and adjusting valuation preserves interpretation -/
theorem interpret_shift_aux (K : ReflexiveKanComplex) (M : Term) :
    ∀ (ρ₁ ρ₂ : Valuation K) (c : Nat),
    (∀ n, n < c → ρ₁ n = ρ₂ n) →
    (∀ n, n ≥ c → ρ₁ (n + 1) = ρ₂ n) →
    interpret K ρ₁ (Term.shift 1 c M) = interpret K ρ₂ M := by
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
/-- Shifting by 1 at cutoff 0 with extended valuation -/
theorem interpret_shift1 (K : ReflexiveKanComplex) (N : Term) (ρ : Valuation K) (f : K.Obj) :
    interpret K (fun n => if n = 0 then f else ρ (n - 1)) (Term.shift1 N) =
    interpret K ρ N := by
  apply interpret_shift_aux
  · intro n hn; omega
  · intro n _
    cases n with
    | zero => rfl
    | succ n =>
      have h1 : n + 1 + 1 ≠ 0 := by omega
      have h2 : n + 1 + 1 - 1 = n + 1 := by omega
      simp only [h1, ↓reduceIte, h2]
/-- Generalized substitution lemma -/
theorem interpret_subst_aux (K : ReflexiveKanComplex) (M : Term) :
    ∀ (N : Term) (ρ : Valuation K) (j : Nat),
    interpret K ρ (Term.subst j N M) =
    interpret K (fun n => if n = j then interpret K ρ N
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
/-- The main substitution lemma (fundamental for soundness):
    ⟦M[N/0]⟧ρ = ⟦M⟧(ρ[⟦N⟧ρ/0])
    This states that interpreting a substituted term M[N/0] is the same as
    interpreting M in an updated valuation where variable 0 maps to ⟦N⟧ρ.
    This lemma is critical for proving β-soundness, as it shows that the
    semantic effect of substitution matches the syntactic operation. The
    proof requires careful tracking of de Bruijn indices through shifting
    and substitution operations. -/
theorem interpret_subst (K : ReflexiveKanComplex) (M N : Term) (ρ : Valuation K) :
    interpret K ρ (M[N]) = interpret K (ρ.update (interpret K ρ N)) M := by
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
/-- Helper: (n : Nat) + (-1 : Int) converted to Nat when n ≥ 1 -/
theorem nat_sub_one_toNat (n : Nat) (h : n ≥ 1) : (↑n + (-1 : Int)).toNat = n - 1 := by
  have h' : (↑n : Int) + (-1) = ↑(n - 1) := by omega
  rw [h']
  exact Int.toNat_natCast (n - 1)
/-- General unshift lemma: unshifting and adjusting valuation preserves interpretation
    when the variable at cutoff is not free -/
theorem interpret_unshift_aux (K : ReflexiveKanComplex) (M : Term) :
    ∀ (ρ₁ ρ₂ : Valuation K) (c : Nat),
    (∀ n, n < c → ρ₁ n = ρ₂ n) →
    (∀ n, n > c → ρ₁ n = ρ₂ (n - 1)) →
    Term.hasFreeVar c M = false →
    interpret K ρ₁ M = interpret K ρ₂ (Term.shift (-1) c M) := by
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
/-- Unshift lemma for terms without free var 0:
    If var 0 doesn't appear free in M, then interpreting M under an extended
    valuation equals interpreting the unshifted term under the original valuation -/
theorem interpret_unshift (K : ReflexiveKanComplex) (M : Term) (ρ : Valuation K) (f : K.Obj)
    (h : Term.hasFreeVar 0 M = false) :
    interpret K (fun n => if n = 0 then f else ρ (n - 1)) M =
    interpret K ρ (Term.shift (-1) 0 M) := by
  apply interpret_unshift_aux
  · intro n hn; omega
  · intro n hn
    have h1 : n ≠ 0 := by omega
    simp only [h1, ↓reduceIte]
  · exact h
def TheoryEq (K : ExtensionalKanComplex) (M N : Term) : Prop :=
  ∀ (ρ : Valuation K.toReflexiveKanComplex), interpret K.toReflexiveKanComplex ρ M = interpret K.toReflexiveKanComplex ρ N
scoped notation:50 M " =ₖ[" K "] " N => TheoryEq K M N
/-- A proof-relevant semantic 1-conversion between interpreted terms in an
extensional Kan complex. Unlike `TheoryEq`, this keeps an explicit 1-simplex
in the model's path space. -/
def Theory1 (K : ExtensionalKanComplex) (M N : Term) : Sort _ :=
  ∀ (ρ : Valuation K.toReflexiveKanComplex),
    K.PathSpace
      (interpret K.toReflexiveKanComplex ρ M)
      (interpret K.toReflexiveKanComplex ρ N)
/-- Composition of proof-relevant semantic 1-conversions in a fixed model. -/
noncomputable def Theory1.comp (K : ExtensionalKanComplex) {L M N : Term}
    (α : Theory1 K L M) (β : Theory1 K M N) : Theory1 K L N :=
  fun ρ => K.compPath (α ρ) (β ρ)
/-- Equality of interpretations induces a proof-relevant semantic 1-conversion. -/
noncomputable def Theory1.ofTheoryEq (K : ExtensionalKanComplex) {M N : Term}
    (h : TheoryEq K M N) : Theory1 K M N := by
  intro ρ
  let x := interpret K.toReflexiveKanComplex ρ M
  let y := interpret K.toReflexiveKanComplex ρ N
  have hxy : x = y := h ρ
  exact
    { simplex := K.degen 0 0 x
      source := K.face_degen0_succ x
      target := by simpa [hxy] using K.face_degen0_eq x }
/-- A proof-relevant semantic 2-conversion between parallel semantic
1-conversions in a fixed extensional Kan complex, represented by actual
2-simplices with the expected boundary. -/
def Theory2 (K : ExtensionalKanComplex) {M N : Term}
    (α β : Theory1 K M N) : Sort _ :=
  ∀ (ρ : Valuation K.toReflexiveKanComplex), K.Path2 (α ρ) (β ρ)
/-- Reflexivity of semantic 2-conversions. -/
noncomputable def Theory2.refl (K : ExtensionalKanComplex) {M N : Term}
    (α : Theory1 K M N) : Theory2 K α α :=
  fun ρ => K.reflPath2 (α ρ)
/-- Vertical composition of semantic 2-conversions in a fixed model. -/
noncomputable def Theory2.trans (K : ExtensionalKanComplex) {M N : Term}
    {α β γ : Theory1 K M N} :
    Theory2 K α β → Theory2 K β γ → Theory2 K α γ
  | η₁, η₂ => fun ρ => K.transPath2 (η₁ ρ) (η₂ ρ)
/-- Left whiskering of semantic 2-conversions by a semantic 1-conversion. -/
noncomputable def Theory2.whiskerLeft (K : ExtensionalKanComplex) {L M N : Term}
    (α : Theory1 K L M) {β γ : Theory1 K M N} :
    Theory2 K β γ → Theory2 K (Theory1.comp K α β) (Theory1.comp K α γ)
  | η => fun ρ => K.whiskerLeftPath2 (α ρ) (η ρ)
/-- Right whiskering of semantic 2-conversions by a semantic 1-conversion. -/
noncomputable def Theory2.whiskerRight (K : ExtensionalKanComplex) {L M N : Term}
    {α β : Theory1 K L M} (η : Theory2 K α β) (γ : Theory1 K M N) :
    Theory2 K (Theory1.comp K α γ) (Theory1.comp K β γ) :=
  fun ρ => K.whiskerRightPath2 (η ρ) (γ ρ)
/-- Associator for semantic 1-cell composition. -/
noncomputable def Theory2.associator (K : ExtensionalKanComplex) {L M N P : Term}
    (α : Theory1 K L M) (β : Theory1 K M N) (γ : Theory1 K N P) :
    Theory2 K (Theory1.comp K (Theory1.comp K α β) γ)
      (Theory1.comp K α (Theory1.comp K β γ)) :=
  fun ρ => K.associatorPath2 (α ρ) (β ρ) (γ ρ)
/-- A proof-relevant semantic 3-conversion between parallel semantic
2-conversions in a fixed extensional Kan complex, represented by actual
3-simplices with the expected reflexive outer faces. -/
def Theory3 (K : ExtensionalKanComplex) {M N : Term}
    {α β : Theory1 K M N} (η θ : Theory2 K α β) : Sort _ :=
  ∀ (ρ : Valuation K.toReflexiveKanComplex), K.Path3 (η ρ) (θ ρ)
/-- β-reduction is already sound in a reflexive Kan complex; extensionality is
not needed for the β-law itself. -/
theorem beta_sound_reflexive
    (K : ReflexiveKanComplex) (M N : Term) (ρ : Valuation K) :
    interpret K ρ (Term.app (Term.lam M) N) =
    interpret K ρ (M[N]) := by
  let f : FunctorSpace K.toKanComplex := fun v => interpret K (ρ.update v) M
  change K.F (K.G f) (interpret K ρ N) = interpret K ρ (M[N])
  exact (K.eta f (interpret K ρ N)).trans (interpret_subst K M N ρ).symm
/-- β-reduction is sound in extensional Kan complexes (Remark 2.1):
    ⟦(λM)N⟧ρ = ⟦M[N/0]⟧ρ
    This fundamental theorem shows that the β-reduction rule (λx.M)N →β M[N/x]
    preserves meaning in any extensional Kan complex. The proof uses:
    1. The η-law of the reflexive Kan complex: F(G(f)) = f
    2. The substitution lemma: interpret_subst
    This is the semantic justification for β-reduction in homotopic λ-models. -/
theorem beta_sound (K : ExtensionalKanComplex) (M N : Term) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ (Term.app (Term.lam M) N) =
    interpret K.toReflexiveKanComplex ρ (M[N]) := by
  exact beta_sound_reflexive K.toReflexiveKanComplex M N ρ
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
open Term HigherTerms
/-- Soundness of a single β-step in an extensional Kan complex. -/
theorem betaStep_sound
    (K : ExtensionalKanComplex) (M N : Term)
    (h : BetaStep M N) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ M =
    interpret K.toReflexiveKanComplex ρ N := by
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
/-- Soundness of a single η-step in an extensional Kan complex. -/
theorem etaStep_sound
    (K : ExtensionalKanComplex) (M N : Term)
    (h : EtaStep M N) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ M =
    interpret K.toReflexiveKanComplex ρ N := by
  induction h generalizing ρ with
  | eta M hfv =>
    have h_not_free : Term.hasFreeVar 0 M = false := by
      simp at hfv
      exact hfv
    simp only [interpret, ReflexiveKanComplex.app]
    have key : ∀ f, interpret K.toReflexiveKanComplex
                      (fun n => if n = 0 then f else ρ (n - 1)) M =
                   interpret K.toReflexiveKanComplex ρ (Term.shift (-1) 0 M) := by
      intro f
      exact interpret_unshift K.toReflexiveKanComplex M ρ f h_not_free
    have inner_eq : (fun f => K.F (interpret K.toReflexiveKanComplex
                                     (fun n => if n = 0 then f else ρ (n - 1)) M)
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
/-- Soundness of a single βη-step in an extensional Kan complex. -/
theorem betaEtaStep_sound
    (K : ExtensionalKanComplex) (M N : Term)
    (h : BetaEtaStep M N) (ρ : Valuation K.toReflexiveKanComplex) :
    interpret K.toReflexiveKanComplex ρ M =
    interpret K.toReflexiveKanComplex ρ N := by
  cases h with
  | beta hb => exact betaStep_sound K M N hb ρ
  | eta he => exact etaStep_sound K M N he ρ
/-- A single forward βη-step induces a semantic 1-conversion. At present this
basic edge is still obtained from equality soundness and is therefore
degenerate; nontrivial path structure enters when longer paths are composed via
`KanComplex.compPath`. -/
noncomputable def betaEtaStep_in_Theory1
    (K : ExtensionalKanComplex) (M N : Term) (h : BetaEtaStep M N) :
    Theory1 K M N :=
  Theory1.ofTheoryEq K (fun ρ => betaEtaStep_sound K M N h ρ)
/-- A single backward βη-step induces a semantic 1-conversion in the reverse
direction. -/
noncomputable def betaEtaStepInv_in_Theory1
    (K : ExtensionalKanComplex) (M N : Term) (h : BetaEtaStep N M) :
    Theory1 K M N :=
  Theory1.ofTheoryEq K (fun ρ => (betaEtaStep_sound K N M h ρ).symm)
/-- Structural semantic path interpretation of an explicit βη path. Single
steps still interpret to degenerate edges, but longer paths are composed using
the Kan-complex horn-filling operation and therefore need not collapse through
proof irrelevance. -/
noncomputable def reductionSeq_in_Theory1
    (K : ExtensionalKanComplex) {M N : Term} :
    ReductionSeq M N → Theory1 K M N
  | .refl M => fun ρ => K.reflPath (interpret K.toReflexiveKanComplex ρ M)
  | .step s rest => fun ρ =>
      Theory1.comp K (betaEtaStep_in_Theory1 K _ _ s) (reductionSeq_in_Theory1 K rest) ρ
  | .stepInv s rest => fun ρ =>
      Theory1.comp K (betaEtaStepInv_in_Theory1 K _ _ s) (reductionSeq_in_Theory1 K rest) ρ
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
open Term HigherTerms
/-- The raw horn for the pentagon right-hand-side route: a 2-horn missing face 1
whose remaining faces are the degenerate front triangle on `q · (r · s)`,
the composition triangle, and the pentagon right-back triangle. -/
def KanComplex.pentagonRHSRawHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 1 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then (K.reflPath2 (K.compPath q (K.compPath r s))).simplex
      else if h2 : i = 2 then (K.compTriangle p (K.compPath q (K.compPath r s))).simplex
      else (K.pentagonRightBackTriangle p q r s).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h02 | h03 | h23
      · rcases h02 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p (K.compPath q (K.compPath r s))).face0.trans
          (K.reflPath2 (K.compPath q (K.compPath r s))).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.pentagonRightBackTriangle p q r s).face0.trans
          (K.reflPath2 (K.compPath q (K.compPath r s))).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.pentagonRightBackTriangle p q r s).face2.trans
          (K.compTriangle p (K.compPath q (K.compPath r s))).face2.symm }
def KanComplex.pentagonRHSRawSimplex (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : K.Simplex 3 :=
  K.fill (K.pentagonRHSRawHorn p q r s)
/-- The raw Path2 extracted from the pentagon RHS horn fill. -/
def KanComplex.pentagonRHSRawPath2 (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Path2
      (K.compPath (K.compPath (K.compPath p q) r) s)
      (K.compPath p (K.compPath q (K.compPath r s))) := by
  let Λ := K.pentagonRHSRawHorn p q r s
  refine
    { simplex := K.face 2 1 (K.pentagonRHSRawSimplex p q r s)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h0 : K.face 2 0 (K.pentagonRHSRawSimplex p q r s) =
        (K.reflPath2 (K.compPath q (K.compPath r s))).simplex :=
      K.fill_spec Λ (i := 0) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 1 (K.pentagonRHSRawSimplex p q r s))
          = K.face 1 0 (K.face 2 0 (K.pentagonRHSRawSimplex p q r s)) := by
              simpa using
                (K.face_face 1 (K.pentagonRHSRawSimplex p q r s)
                  (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.reflPath2 (K.compPath q (K.compPath r s))).simplex := by rw [h0]
      _ = (K.reflPath e).simplex := (K.reflPath2 (K.compPath q (K.compPath r s))).face0
  · have h2 : K.face 2 2 (K.pentagonRHSRawSimplex p q r s) =
        (K.compTriangle p (K.compPath q (K.compPath r s))).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.pentagonRHSRawSimplex p q r s))
          = K.face 1 1 (K.face 2 2 (K.pentagonRHSRawSimplex p q r s)) := by
              symm
              simpa using
                (K.face_face 1 (K.pentagonRHSRawSimplex p q r s)
                  (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle p (K.compPath q (K.compPath r s))).simplex := by rw [h2]
      _ = (K.compPath p (K.compPath q (K.compPath r s))).simplex :=
            (K.compTriangle p (K.compPath q (K.compPath r s))).face1
  · have h3 : K.face 2 3 (K.pentagonRHSRawSimplex p q r s) =
        (K.pentagonRightBackTriangle p q r s).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.pentagonRHSRawSimplex p q r s))
          = K.face 1 1 (K.face 2 3 (K.pentagonRHSRawSimplex p q r s)) := by
              symm
              simpa using
                (K.face_face 1 (K.pentagonRHSRawSimplex p q r s)
                  (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.pentagonRightBackTriangle p q r s).simplex := by rw [h3]
      _ = (K.compPath (K.compPath (K.compPath p q) r) s).simplex :=
            (K.pentagonRightBackTriangle p q r s).face1
/-- The boundary-aware tetrahedron from the pentagon RHS horn fill. -/
def KanComplex.pentagonRHSRawTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.pentagonRHSRawPath2 p q r s).toTriangle
      (K.compTriangle p (K.compPath q (K.compPath r s)))
      (K.pentagonRightBackTriangle p q r s) := by
  let Λ := K.pentagonRHSRawHorn p q r s
  refine
    { simplex := K.pentagonRHSRawSimplex p q r s
      face0 := ?_
      face1 := rfl
      face2 := ?_
      face3 := ?_ }
  · simpa [KanComplex.pentagonRHSRawSimplex, Λ] using!
      (K.fill_spec Λ (i := 0) (by omega) (by omega))
  · simpa [KanComplex.pentagonRHSRawSimplex, Λ] using!
      (K.fill_spec Λ (i := 2) (by omega) (by omega))
  · simpa [KanComplex.pentagonRHSRawSimplex, Λ] using!
      (K.fill_spec Λ (i := 3) (by omega) (by omega))
/-- Contracting the loop comparing the two pentagon back triangles is enough to
normalize the back-face comparison to a reflexive middle face. -/
def KanComplex.pentagonBackComparisonFromLoopContraction (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (Κ :
      K.Path3
        (K.trianglePath2
          (K.pentagonInnerBackTriangle p q r s)
          (K.pentagonRightBackTriangle p q r s))
        (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).toTriangle
      (K.pentagonRightBackTriangle p q r s)
      (K.pentagonInnerBackTriangle p q r s) :=
  K.tetrahedronReplaceFace1 Κ
    (K.pentagonInnerBackComparisonTetrahedron p q r s)
def KanComplex.pentagonInnerRightReflHorn (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 0 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h1 : i = 1 then
        (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).simplex
      else if h2 : i = 2 then
        (K.pentagonRightBackTriangle p q r s).simplex
      else
        (K.pentagonInnerBackTriangle p q r s).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        omega
      rcases hij_cases with h12 | h13 | h23
      · rcases h12 with ⟨rfl, rfl⟩
        simpa using
          (K.pentagonRightBackTriangle p q r s).face1.trans
            (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).face1.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using
          (K.pentagonInnerBackTriangle p q r s).face1.trans
            (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using
          (K.pentagonInnerBackTriangle p q r s).face2.trans
            (K.pentagonRightBackTriangle p q r s).face2.symm }
/-- The raw Horn[2,0]-filler behind the remaining pentagon back comparison. -/
def KanComplex.pentagonInnerRightReflSimplex (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : K.Simplex 3 :=
  K.fill (K.pentagonInnerRightReflHorn p q r s)
/-- The unresolved front face of the Horn[2,0]-filler whose other faces are
the reflexive back edge, the canonical right-back triangle, and the inner-back
triangle. Proving that this front face contracts to `reflPath2` is the
remaining semantic pentagon blocker. -/
def KanComplex.pentagonInnerRightFrontPath2 (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Path2
      (K.compPath q (K.compPath r s))
      (K.compPath q (K.compPath r s)) := by
  let Λ := K.pentagonInnerRightReflHorn p q r s
  refine
    { simplex := K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s)
      face0 := ?_
      face1 := ?_
      face2 := ?_ }
  · have h1 :
        K.face 2 1 (K.pentagonInnerRightReflSimplex p q r s) =
          (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 1 0 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s))
          = K.face 1 0 (K.face 2 1 (K.pentagonInnerRightReflSimplex p q r s)) := by
              symm
              simpa using
                (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s)
                  (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).simplex := by
            rw [h1]
      _ = (K.reflPath e).simplex := (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).face0
  · have h2 :
        K.face 2 2 (K.pentagonInnerRightReflSimplex p q r s) =
          (K.pentagonRightBackTriangle p q r s).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s))
          = K.face 1 0 (K.face 2 2 (K.pentagonInnerRightReflSimplex p q r s)) := by
              symm
              simpa using
                (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s)
                  (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 1 0 (K.pentagonRightBackTriangle p q r s).simplex := by
            rw [h2]
      _ = (K.compPath q (K.compPath r s)).simplex :=
            (K.pentagonRightBackTriangle p q r s).face0
  · have h3 :
        K.face 2 3 (K.pentagonInnerRightReflSimplex p q r s) =
          (K.pentagonInnerBackTriangle p q r s).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 0 (K.pentagonInnerRightReflSimplex p q r s))
          = K.face 1 0 (K.face 2 3 (K.pentagonInnerRightReflSimplex p q r s)) := by
              symm
              simpa using
                (K.face_face 1 (K.pentagonInnerRightReflSimplex p q r s)
                  (i := 0) (j := 2) (by omega) (by omega))
      _ = K.face 1 0 (K.pentagonInnerBackTriangle p q r s).simplex := by
            rw [h3]
      _ = (K.compPath q (K.compPath r s)).simplex :=
            (K.pentagonInnerBackTriangle p q r s).face0
/-- The Horn[2,0]-filler already provides the desired back, right, and inner
faces for the missing pentagon tetrahedron; only its front face still needs to
be contracted to the reflexive 2-cell on `q · (r · s)`. -/
def KanComplex.pentagonInnerRightReflCandidateTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.pentagonInnerRightFrontPath2 p q r s).toTriangle
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).toTriangle
      (K.pentagonRightBackTriangle p q r s)
      (K.pentagonInnerBackTriangle p q r s) := by
  let Λ := K.pentagonInnerRightReflHorn p q r s
  refine
    { simplex := K.pentagonInnerRightReflSimplex p q r s
      face0 := rfl
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa [KanComplex.pentagonInnerRightReflSimplex, Λ] using!
      (K.fill_spec Λ (i := 1) (by omega) (by omega))
  · simpa [KanComplex.pentagonInnerRightReflSimplex, Λ] using!
      (K.fill_spec Λ (i := 2) (by omega) (by omega))
  · simpa [KanComplex.pentagonInnerRightReflSimplex, Λ] using!
      (K.fill_spec Λ (i := 3) (by omega) (by omega))
/-- A contraction of the unresolved front face suffices to remove the remaining
pentagon axiom. -/
def KanComplex.pentagonBackComparisonReflPath3OfFrontPath3 (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (frontContract :
      K.Path3
        (K.pentagonInnerRightFrontPath2 p q r s)
        (K.reflPath2 (K.compPath q (K.compPath r s)))) :
    K.Path3
      (K.trianglePath2
        (K.pentagonInnerBackTriangle p q r s)
        (K.pentagonRightBackTriangle p q r s))
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)) :=
  K.symmPath3 <|
    K.tetrahedronFrontPath3 frontContract
      (K.pentagonInnerRightReflCandidateTetrahedron p q r s)
      (K.pentagonInnerBackComparisonTetrahedron p q r s)
/-- Conversely, a contraction of the back-triangle comparison loop determines
the remaining reduced front-face contraction. -/
def KanComplex.pentagonInnerRightFrontReflPath3OfBackPath3
    (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (backContract :
      K.Path3
        (K.trianglePath2
          (K.pentagonInnerBackTriangle p q r s)
          (K.pentagonRightBackTriangle p q r s))
        (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))) :
    K.Path3
      (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s))) :=
  K.tetrahedronFace0Path3
    (K.pentagonInnerRightReflCandidateTetrahedron p q r s)
    (K.pentagonBackComparisonFromLoopContraction p q r s backContract)
/-- The target 3-fold composite on the right side of the pentagon identity,
connected to the horn-fill raw path by `tetrahedronPath3`. Both tetrahedra
share the same boundary except face 1, so `tetrahedronPath3` extracts the
bridge Path3 between the two face 1 cells.
Current state:
* The normalized-front comparison layer is already implemented via
  `pentagonFrontComparisonTetrahedron`,
  `pentagonWhiskerFrontComparisonPath3`,
  `pentagonStep1BoundaryCoreTetrahedron`, and
  `pentagonStep12BoundaryCoreTetrahedron`.
* The full triple-composite right-hand route also has a boundary-aware
  tetrahedron `pentagonStep123BoundaryCoreTetrahedron`.
* So the remaining gap is now strictly smaller than before: the full boundary
  tetrahedron is no longer postulated directly. It is reconstructed from a
  smaller back-only 3-cell `pentagonBackComparisonReflPath3`, which contracts
  the comparison between `pentagonInnerBackTriangle p q r s` and
  `pentagonRightBackTriangle p q r s` to reflexivity on the common back edge.
-/
noncomputable def KanComplex.pentagonBoundaryTetrahedronFromMiddleComparison (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (middleComparison :
      K.Tetrahedron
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
          (K.pentagonRightBackTriangle p q r s)).toTriangle) :
    K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.transPath2
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s))).toTriangle
      (K.compTriangle p (K.compPath q (K.compPath r s)))
      (K.pentagonRightBackTriangle p q r s) := by
  let ε := K.reflTriangleTetrahedron
    ((K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle)
  let ω := K.pentagonStep123BoundaryCoreTetrahedron p q r s
  let κ := K.pentagonInnerBackComparisonTetrahedron p q r s
  let Λ : Horn K.toSimplicialSet 3 2 :=
    { missing_le := by omega
      facet := fun i _ =>
        if h0 : i = 0 then ε.simplex
        else if h1 : i = 1 then middleComparison.simplex
        else if h3 : i = 3 then ω.simplex
        else κ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have hij_cases :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
              (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
          omega
        rcases hij_cases with h01 | hrest
        · rcases h01 with ⟨rfl, rfl⟩
          simpa using middleComparison.face0.trans ε.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ω.face0.trans ε.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans ε.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using ω.face1.trans middleComparison.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans middleComparison.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using κ.face3.trans ω.face3.symm
      }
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
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ε.simplex := by rw [h0]
      _ = (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle.simplex := ε.face1
  · have h1 : K.face 3 1 (K.fill Λ) = middleComparison.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 middleComparison.simplex := by rw [h1]
      _ = (K.transPath2
            (K.transPath2
              (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
              (K.associatorPath2 p (K.compPath q r) s))
            (K.whiskerLeftPath2 p (K.associatorPath2 q r s))).toTriangle.simplex :=
          middleComparison.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ω.simplex := by rw [h3]
      _ = (K.compTriangle p (K.compPath q (K.compPath r s))).simplex := ω.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = (K.pentagonRightBackTriangle p q r s).simplex := κ.face2
/-- Comparing the raw RHS horn-fill tetrahedron against the normalized
step-1/2/3 boundary core keeps the back comparison explicit while isolating the
middle-face difference between the raw horn-fill route and the fully normalized
right-hand composite. -/
noncomputable def KanComplex.pentagonRawBigComparisonTetrahedron (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.reflPath2 (K.reflPath e)).toTriangle
      (K.pentagonRHSRawPath2 p q r s).toTriangle
      (K.transPath2
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s))).toTriangle
      (K.trianglePath2
        (K.pentagonInnerBackTriangle p q r s)
        (K.pentagonRightBackTriangle p q r s)).toTriangle :=
  K.tetrahedronComparisonTetrahedron
    (K.pentagonStep123BoundaryCoreTetrahedron p q r s)
    (K.pentagonRHSRawTetrahedron p q r s)
    (K.pentagonInnerBackComparisonTetrahedron p q r s)
/-- Even before the back comparison contracts, the two big comparison
tetrahedra already give a direct semantic 3-cell from the raw RHS horn-fill
route back to the left-associated pentagon route. This packages the remaining
gap as the comparison between two different left-to-raw proofs. -/
noncomputable def KanComplex.pentagonRawLeftComparisonPath3 (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Path3
      (K.pentagonRHSRawPath2 p q r s)
      (K.transPath2
        (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s))) :=
  K.tetrahedronPath3
    (K.pentagonRHSRawTetrahedron p q r s)
    (K.pentagonRightBoundaryCoreTetrahedron p q r s)
/-- The left-associated pentagon route also reaches the raw RHS horn-fill route
through the same back-comparison face that remains unresolved later on. -/
noncomputable def KanComplex.pentagonRawAlternativePath3 (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Path3
      (K.transPath2
        (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s)))
      (K.pentagonRHSRawPath2 p q r s) :=
  K.symmPath3 (K.pentagonRawLeftComparisonPath3 p q r s)
/-- If the back-triangle comparison contracts to reflexivity, then the raw RHS
comparison tetrahedron upgrades to the smaller back-normalization tetrahedron
used by `pentagonBoundaryTetrahedronFromMiddleComparison`. -/
noncomputable def KanComplex.pentagonBackNormalizationTetrahedronFromBackContract
    (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (backContract :
      K.Path3
        (K.trianglePath2
          (K.pentagonInnerBackTriangle p q r s)
          (K.pentagonRightBackTriangle p q r s))
        (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))) :
    K.Tetrahedron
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
        (K.pentagonRightBackTriangle p q r s)).toTriangle :=
  K.tetrahedronReplaceFace1
    (K.symmPath3
      (K.tetrahedronFace2Path3 backContract
        (K.pentagonRawBigComparisonTetrahedron p q r s)
        ((K.reflPath3 (K.pentagonRHSRawPath2 p q r s)).toTetrahedron)))
    (K.pentagonRawBigComparisonTetrahedron p q r s)
/-- A direct pentagon 3-cell on the canonical associator composites already forces
the reduced back-triangle comparison loop to contract. This shows the isolated
bare-Kan pentagon blocker is weaker than the full semantic pentagon coherence on
the same four composable 1-cells. -/
noncomputable def KanComplex.pentagonBackComparisonReflPath3OfMiddlePath3
    (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (middlePath :
      K.Path3
        (K.transPath2
          (K.transPath2
            (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
            (K.associatorPath2 p (K.compPath q r) s))
          (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))
        (K.pentagonRHSRawPath2 p q r s)) :
    K.Path3
      (K.trianglePath2
        (K.pentagonInnerBackTriangle p q r s)
        (K.pentagonRightBackTriangle p q r s))
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)) :=
  K.tetrahedronFace3Path3 middlePath
    (K.pentagonRawBigComparisonTetrahedron p q r s)
    ((K.reflPath3 (K.pentagonRHSRawPath2 p q r s)).toTetrahedron)
/-- Any direct semantic pentagon 3-cell on four composable 1-cells contracts the
reduced back-triangle comparison loop isolated above. -/
noncomputable def KanComplex.pentagonBackComparisonReflPath3OfPentagonPath3
    (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (pentagonPath :
      K.Path3
        (K.transPath2
          (K.associatorPath2 (K.compPath p q) r s)
          (K.associatorPath2 p q (K.compPath r s)))
        (K.transPath2
          (K.transPath2
            (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
            (K.associatorPath2 p (K.compPath q r) s))
          (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))) :
    K.Path3
      (K.trianglePath2
        (K.pentagonInnerBackTriangle p q r s)
        (K.pentagonRightBackTriangle p q r s))
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)) := by
  exact K.pentagonBackComparisonReflPath3OfMiddlePath3 p q r s
    (K.transPath3
      (K.symmPath3 pentagonPath)
      (K.pentagonRawAlternativePath3 p q r s))
/-- Consequently, any direct semantic pentagon 3-cell also determines the reduced
front-face contraction at the bare-Kan pentagon frontier. -/
noncomputable def KanComplex.pentagonInnerRightFrontReflPath3OfPentagonPath3
    (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (pentagonPath :
      K.Path3
        (K.transPath2
          (K.associatorPath2 (K.compPath p q) r s)
          (K.associatorPath2 p q (K.compPath r s)))
        (K.transPath2
          (K.transPath2
            (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
            (K.associatorPath2 p (K.compPath q r) s))
          (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))) :
    K.Path3
      (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s))) := by
  exact K.pentagonInnerRightFrontReflPath3OfBackPath3 p q r s
    (K.pentagonBackComparisonReflPath3OfPentagonPath3 p q r s pentagonPath)
/-- Conversely, contracting the reduced back-triangle comparison loop is already
enough to reconstruct the full direct semantic pentagon 3-cell. -/
noncomputable def KanComplex.pentagonPath3OfBackComparisonReflPath3
    (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (backContract :
      K.Path3
        (K.trianglePath2
          (K.pentagonInnerBackTriangle p q r s)
          (K.pentagonRightBackTriangle p q r s))
        (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s))) :
    K.Path3
      (K.transPath2
        (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s)))
      (K.transPath2
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s))) := by
  let middleComparison :=
    K.pentagonBackNormalizationTetrahedronFromBackContract p q r s backContract
  let boundary :=
    K.pentagonBoundaryTetrahedronFromMiddleComparison p q r s middleComparison
  exact K.symmPath3 <|
    K.tetrahedronPath3 boundary (K.pentagonRightBoundaryCoreTetrahedron p q r s)
/-- So the reduced front-face contraction at the bare-Kan pentagon frontier is
also enough to recover the full direct semantic pentagon 3-cell. -/
noncomputable def KanComplex.pentagonPath3OfInnerRightFrontReflPath3
    (K : KanComplex) {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (frontContract :
      K.Path3
        (K.pentagonInnerRightFrontPath2 p q r s)
        (K.reflPath2 (K.compPath q (K.compPath r s)))) :
    K.Path3
      (K.transPath2
        (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s)))
      (K.transPath2
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s))) := by
  exact K.pentagonPath3OfBackComparisonReflPath3 p q r s
    (K.pentagonBackComparisonReflPath3OfFrontPath3 p q r s frontContract)
/-- Pointwise lift of `KanComplex.pentagonPath3OfInnerRightFrontReflPath3`.
So the reduced front-face contraction is also equivalent to the full direct
semantic pentagon coherence. -/
noncomputable def Theory3.pentagonOfInnerRightFrontRefl
    (K : ExtensionalKanComplex) {L M N P Q : Term}
    (α : Theory1 K L M) (β : Theory1 K M N)
    (γ : Theory1 K N P) (δ : Theory1 K P Q)
    (frontPath :
      Theory3 K
        (fun ρ =>
          K.toReflexiveKanComplex.toKanComplex.pentagonInnerRightFrontPath2
            (α ρ) (β ρ) (γ ρ) (δ ρ))
        (Theory2.refl K
          (Theory1.comp K β (Theory1.comp K γ δ)))) :
    Theory3 K
      (Theory2.trans K
        (Theory2.associator K (Theory1.comp K α β) γ δ)
        (Theory2.associator K α β (Theory1.comp K γ δ)))
      (Theory2.trans K
        (Theory2.trans K
          (Theory2.whiskerRight K (Theory2.associator K α β γ) δ)
          (Theory2.associator K α (Theory1.comp K β γ) δ))
        (Theory2.whiskerLeft K α (Theory2.associator K β γ δ))) :=
  fun ρ =>
    K.toReflexiveKanComplex.toKanComplex.pentagonPath3OfInnerRightFrontReflPath3
      (α ρ) (β ρ) (γ ρ) (δ ρ) (frontPath ρ)
/-- A reduced coherent extensional Kan model packages the smallest pentagon datum
currently known to suffice for the recursive associator theorem: the inner-right
front contraction together with WLWR coherence. -/
structure FrontSeedCoherentExtensionalKanComplex extends ExtensionalKanComplex where
  pentagonInnerRightFrontReflPath3 :
    ∀ {a b c d e : toExtensionalKanComplex.toReflexiveKanComplex.Obj}
      (p : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace a b)
      (q : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace b c)
      (r : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace c d)
      (s : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace d e),
      toExtensionalKanComplex.toReflexiveKanComplex.Path3
        (KanComplex.pentagonInnerRightFrontPath2
          toExtensionalKanComplex.toReflexiveKanComplex.toKanComplex p q r s)
        (toExtensionalKanComplex.toReflexiveKanComplex.reflPath2
          (toExtensionalKanComplex.toReflexiveKanComplex.compPath q
            (toExtensionalKanComplex.toReflexiveKanComplex.compPath r s)))
  wlwrPath3 :
    ∀ {a b c d : toExtensionalKanComplex.toReflexiveKanComplex.Obj}
      (α : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace a b)
      {β γ : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace b c}
      (η : toExtensionalKanComplex.toReflexiveKanComplex.Path2 β γ)
      (δ : toExtensionalKanComplex.toReflexiveKanComplex.PathSpace c d),
      toExtensionalKanComplex.toReflexiveKanComplex.Path3
        (toExtensionalKanComplex.toReflexiveKanComplex.whiskerRightPath2
          (toExtensionalKanComplex.toReflexiveKanComplex.whiskerLeftPath2 α η) δ)
        (toExtensionalKanComplex.toReflexiveKanComplex.transPath2
          (toExtensionalKanComplex.toReflexiveKanComplex.associatorPath2 α β δ)
          (toExtensionalKanComplex.toReflexiveKanComplex.transPath2
            (toExtensionalKanComplex.toReflexiveKanComplex.whiskerLeftPath2 α
              (toExtensionalKanComplex.toReflexiveKanComplex.whiskerRightPath2 η δ))
            (toExtensionalKanComplex.toReflexiveKanComplex.symmPath2
              (toExtensionalKanComplex.toReflexiveKanComplex.associatorPath2 α γ δ))))
/-- Equivalently, the direct semantic pentagon on interpreted reduction
sequences already follows from the smaller front-face pentagon seed. -/
noncomputable def reductionSeq_pentagon_in_Theory3_ofPentagonInnerRightFrontRefl
    (K : ExtensionalKanComplex)
    (pentagonInnerRightFrontRefl :
      ∀ {a b c d e : K.toReflexiveKanComplex.Obj}
        (p : K.toReflexiveKanComplex.PathSpace a b)
        (q : K.toReflexiveKanComplex.PathSpace b c)
        (r : K.toReflexiveKanComplex.PathSpace c d)
        (s : K.toReflexiveKanComplex.PathSpace d e),
        K.toReflexiveKanComplex.Path3
          (K.toReflexiveKanComplex.toKanComplex.pentagonInnerRightFrontPath2 p q r s)
          (K.toReflexiveKanComplex.reflPath2
            (K.toReflexiveKanComplex.compPath q
              (K.toReflexiveKanComplex.compPath r s))))
    {L M N P Q : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N)
    (r : ReductionSeq N P) (s : ReductionSeq P Q) :
    Theory3 K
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
            (reductionSeq_in_Theory1 K s)))) := by
  exact Theory3.pentagonOfInnerRightFrontRefl K
    (reductionSeq_in_Theory1 K p)
    (reductionSeq_in_Theory1 K q)
    (reductionSeq_in_Theory1 K r)
    (reductionSeq_in_Theory1 K s)
    (fun ρ =>
      pentagonInnerRightFrontRefl
        ((reductionSeq_in_Theory1 K p) ρ)
        ((reductionSeq_in_Theory1 K q) ρ)
        ((reductionSeq_in_Theory1 K r) ρ)
        ((reductionSeq_in_Theory1 K s) ρ))
/-- The reduced front-seed coherence boundary already determines the full direct
semantic pentagon on interpreted reduction sequences. -/
noncomputable def FrontSeedCoherentExtensionalKanComplex.reductionSeq_pentagon_in_Theory3
    (K : FrontSeedCoherentExtensionalKanComplex)
    {L M N P Q : Term}
    (p : ReductionSeq L M) (q : ReductionSeq M N)
    (r : ReductionSeq N P) (s : ReductionSeq P Q) :
    Theory3 K.toExtensionalKanComplex
      (Theory2.trans K.toExtensionalKanComplex
        (Theory2.associator K.toExtensionalKanComplex
          (Theory1.comp K.toExtensionalKanComplex
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex p)
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex q))
          (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)
          (reductionSeq_in_Theory1 K.toExtensionalKanComplex s))
        (Theory2.associator K.toExtensionalKanComplex
          (reductionSeq_in_Theory1 K.toExtensionalKanComplex p)
          (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
          (Theory1.comp K.toExtensionalKanComplex
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex s))))
      (Theory2.trans K.toExtensionalKanComplex
        (Theory2.trans K.toExtensionalKanComplex
          (Theory2.whiskerRight K.toExtensionalKanComplex
            (Theory2.associator K.toExtensionalKanComplex
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex p)
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex r))
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex s))
          (Theory2.associator K.toExtensionalKanComplex
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex p)
            (Theory1.comp K.toExtensionalKanComplex
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
              (reductionSeq_in_Theory1 K.toExtensionalKanComplex r))
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex s)))
        (Theory2.whiskerLeft K.toExtensionalKanComplex
          (reductionSeq_in_Theory1 K.toExtensionalKanComplex p)
          (Theory2.associator K.toExtensionalKanComplex
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex q)
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex r)
            (reductionSeq_in_Theory1 K.toExtensionalKanComplex s)))) := by
  exact reductionSeq_pentagon_in_Theory3_ofPentagonInnerRightFrontRefl
    K.toExtensionalKanComplex K.pentagonInnerRightFrontReflPath3 p q r s
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan.FixedRecipe
/-- The short and long pentagon routes for the existing selected operations. -/
def PentagonWitness (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : Type :=
  K.Path3
    (K.transPath2
      (K.associatorPath2 (K.compPath p q) r s)
      (K.associatorPath2 p q (K.compPath r s)))
    (K.transPath2
      (K.transPath2
        (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
        (K.associatorPath2 p (K.compPath q r) s))
      (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))
/-- The mixed-whiskering comparison with the paper's parenthesization. -/
def MixedWitness (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) {q q' : K.PathSpace b c}
    (η : K.Path2 q q') (r : K.PathSpace c d) : Type :=
  K.Path3
    (K.whiskerRightPath2 (K.whiskerLeftPath2 p η) r)
    (K.transPath2
      (K.associatorPath2 p q r)
      (K.transPath2
        (K.whiskerLeftPath2 p (K.whiskerRightPath2 η r))
        (K.symmPath2 (K.associatorPath2 p q' r))))
/-- FS2 from an exact full pentagon at the bare Kan interface, without FS1,
FS2, extensionality, or a coherent-model class in the signature. -/
noncomputable def frontOfPentagon (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e)
    (pentagon : PentagonWitness K p q r s) :
    K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s))) :=
  K.pentagonInnerRightFrontReflPath3OfPentagonPath3 p q r s pentagon
/-- Input obligations for the source integration step. This does not identify
the types with the geometric interpretation; it states the exact witnesses
that a geometric reflection proof must deliver. -/
structure ReflectsFrontSeedRoutes (K : KanComplex) : Prop where
  mixed : ∀ {a b c d : K.Obj} (p : K.PathSpace a b)
    {q q' : K.PathSpace b c} (η : K.Path2 q q') (r : K.PathSpace c d),
    Nonempty (MixedWitness K p η r)
  pentagon : ∀ {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e),
    Nonempty (PentagonWitness K p q r s)
/-- Append the witnessed seeds without replacing any existing model data. -/
noncomputable def lift (K : ExtensionalKanComplex)
    (h : ReflectsFrontSeedRoutes K.toReflexiveKanComplex.toKanComplex) :
    FrontSeedCoherentExtensionalKanComplex where
  toExtensionalKanComplex := K
  pentagonInnerRightFrontReflPath3 := fun p q r s =>
    frontOfPentagon K.toReflexiveKanComplex.toKanComplex p q r s
      (Classical.choice (h.pentagon p q r s))
  wlwrPath3 := fun {_ _ _ _} p {_ _} η r => Classical.choice (h.mixed p η r)
end HigherLambdaModel.Lambda.ExtensionalKan.FixedRecipe
namespace HigherLambdaModel.Lambda.ExtensionalKan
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
        simpa using (K.compTriangle α (K.compPath γ δ)).face0.trans
          (K.whiskerRightPath2 η δ).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.assocTriangle α β δ).face0.trans
          (K.whiskerRightPath2 η δ).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.assocTriangle α β δ).face2.trans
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
/-- Reverse the last two parallel vertices of a tetrahedron. The two
outer faces are exact, and the supplied front-inversion cell lets a
degenerate front remain *literally* degenerate rather than a selected
symmetric representative. -/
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
          simpa using ω.face0.trans σ.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ρ.face0.trans σ.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans σ.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using ρ.face1.trans ω.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using κ.face3.trans ρ.face3.symm }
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
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 σ.simplex := by rw [h0]
      _ = ηinv.toTriangle.simplex := σ.face1
  · have h1 : K.face 3 1 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω.simplex := by rw [h1]
      _ = (K.symmPath2 θ).toTriangle.simplex := ω.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h3]
      _ = τ₁.simplex := ρ.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = τ₂.simplex := κ.face2
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
/-- Two actual fillers of the same native horn, whose missing facet is
not the last, admit one explicit next-dimensional prism simplex. Its
last two faces are the original fillers; every other prescribed face is
the last-vertex degeneracy of the common facet. No uniqueness hypothesis
is used and the fillers may come from different choices. -/
theorem KanComplex.compareHornFillers_lastPrism (K : KanComplex) {n missing : Nat}
    (hm : missing≤n) (x y : K.Simplex (n+1))
    (common : ∀ j, j≤n+1 → j≠missing → K.face n j x = K.face n j y) :
    ∃ z : K.Simplex (n+2),
      K.face (n+1) (n+1) z = x ∧
      K.face (n+1) (n+2) z = y ∧
      (∀ j, j≤n → j≠missing →
        K.face (n+1) j z = K.degen n n (K.face n j x)) := by
  let ff (j : Nat) : K.Simplex (n+1) :=
    if j=n+1 then x else if j=n+2 then y else K.degen n n (K.face n j x)
  let H : Horn K.toSimplicialSet (n+1) missing :=
    { missing_le := by omega
      facet := fun j _ => ff j
      compatibility := by
        intro i j hi hj hmi hmj hij
        change K.face n i (ff j) = K.face n (j-1) (ff i)
        rcases Nat.eq_or_lt_of_le hj with hj|hj
        · subst j
          by_cases hei : i=n+1
          · subst i
            simpa [ff] using (common (n+1) (by omega) (by omega)).symm
          · have hi' : i≤n := by omega
            have hi1 : i≠n+1 := by omega
            have hi2 : i≠n+2 := by omega
            simp only [ff, if_neg (by omega : n+2 ≠ n+1), if_neg hi1, if_neg hi2]
            have hd : K.face n (n+2-1) (K.degen n n (K.face n i x)) = K.face n i x := by
              cases n with
              | zero => exact K.face_degen0_succ _
              | succ n => exact K.face_degen_succ _ _ (by omega)
            rw [hd]
            exact (common i (by omega) hmi).symm
        · by_cases hej : j=n+1
          · subst j
            have hi1 : i≠n+1 := by omega
            have hi2 : i≠n+2 := by omega
            simp only [ff,if_pos rfl,if_neg hi1,if_neg hi2]
            symm
            cases n with
            | zero => exact K.face_degen0_eq _
            | succ n => exact K.face_degen_eq _ _ (by omega)
          · have hj' : j≤n := by omega
            have hj1 : j≠n+1 := by omega
            have hj2 : j≠n+2 := by omega
            have hi1 : i≠n+1 := by omega
            have hi2 : i≠n+2 := by omega
            simp only [ff,if_neg hi1,if_neg hi2,if_neg hj1,if_neg hj2]
            cases n with
            | zero => omega
            | succ n =>
              have h₁ := K.face_degen_lt n (K.face (n+1) j x) (i:=i) (j:=n+1)
                (by omega) (by omega)
              have h₂ := K.face_degen_lt n (K.face (n+1) i x) (i:=j-1) (j:=n+1)
                (by omega) (by omega)
              rw [h₁,h₂]
              apply congrArg (K.degen n (n+1-1))
              have hface := K.face_face n x (i:=i) (j:=j-1) (by omega) (by omega)
              have he : j-1+1=j := by omega
              rw [he] at hface
              exact hface }
  refine ⟨K.fill H,?_,?_,?_⟩
  · simpa [H,ff] using (K.fill_spec H (i:=n+1) (by omega) (by omega))
  · have hne : n+2≠n+1 := by omega
    simpa [H,ff,hne] using (K.fill_spec H (i:=n+2) (by omega) (by omega))
  · intro j hj h
    have h1 : j≠n+1 := by omega
    have h2 : j≠n+2 := by omega
    simpa [H,ff,h1,h2] using (K.fill_spec H (i:=j) (by omega) h)
/-- Every remaining face of the extracted comparison is the last
degeneracy of the corresponding shared boundary of the missing facets.
The dimension parameter here is positive, unlike the endpoint-only lemma. -/
theorem KanComplex.compareHornFillers_missingFacets_exact (K : KanComplex) {n missing : Nat}
    (hm : missing≤n+1) (x y : K.Simplex (n+2))
    (common : ∀ j, j≤n+2 → j≠missing → K.face (n+1) j x = K.face (n+1) j y) :
    ∃ T : K.Simplex (n+2),
      K.face (n+1) (n+1) T = K.face (n+1) missing x ∧
      K.face (n+1) (n+2) T = K.face (n+1) missing y ∧
      (∀ i, i≤n → K.face (n+1) i T = K.degen n n (K.face n i (K.face (n+1) missing x))) := by
  obtain ⟨z,hx,hy,h⟩ := K.compareHornFillers_lastPrism hm x y common
  refine ⟨K.face (n+2) missing z, ?_, ?_, ?_⟩
  · rw [←hx]
    exact (K.face_face (n+1) z (i:=missing) (j:=n+1) hm (by omega)).symm
  · rw [←hy]
    exact (K.face_face (n+1) z (i:=missing) (j:=n+2) (by omega) (by omega)).symm
  · intro i hi
    by_cases hil : i < missing
    · have hm0 : missing-1+1=missing := by omega
      have h₁ := K.face_face (n+1) z (i:=i) (j:=missing-1) (by omega) (by omega)
      have h₂ := K.face_face n x (i:=i) (j:=missing-1) (by omega) (by omega)
      rw [hm0] at h₁ h₂
      rw [h₁,h i (by omega) (by omega)]
      have hd := K.face_degen_lt n (K.face (n+1) i x) (i:=missing-1) (j:=n+1)
        (by omega) (by omega)
      rw [hd]
      exact congrArg (K.degen n n) h₂.symm
    · have h₁ := K.face_face (n+1) z (i:=missing) (j:=i) (by omega) (by omega)
      have h₂ := K.face_face n x (i:=missing) (j:=i) (by omega) (by omega)
      rw [←h₁,h (i+1) (by omega) (by omega)]
      have hd := K.face_degen_lt n (K.face (n+1) (i+1) x) (i:=missing) (j:=n+1)
        (by omega) (by omega)
      rw [hd]
      exact congrArg (K.degen n n) h₂
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
def KanComplex.whiskerLeftCompHornExact (K : KanComplex)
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
        simpa using (K.compTriangle q (K.compPath r s)).face0.trans
          (K.compTriangle r s).face1.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle q r).face0.trans
          (K.compTriangle r s).face2.symm
      · rcases h23 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle q r).face2.trans
          (K.compTriangle q (K.compPath r s)).face2.symm }
def KanComplex.whiskerLeftCompTriangleExact (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Triangle
      (K.compPath q r)
      (K.compPath q (K.compPath r s))
      s := by
  let Λ := K.whiskerLeftCompHornExact q r s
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
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 0) (j := 0) (by omega) (by omega))
      _ = K.face 1 0 (K.compTriangle r s).simplex := by rw [h0]
      _ = s.simplex := (K.compTriangle r s).face0
  · have h2 : K.face 2 2 (K.fill Λ) = (K.compTriangle q (K.compPath r s)).simplex :=
      K.fill_spec Λ (i := 2) (by omega) (by omega)
    calc
      K.face 1 1 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 2 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q (K.compPath r s)).simplex := by rw [h2]
      _ = (K.compPath q (K.compPath r s)).simplex := (K.compTriangle q (K.compPath r s)).face1
  · have h3 : K.face 2 3 (K.fill Λ) = (K.compTriangle q r).simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 1 2 (K.face 2 1 (K.fill Λ))
          = K.face 1 1 (K.face 2 3 (K.fill Λ)) := by
              symm
              simpa using
                (K.face_face 1 (K.fill Λ) (i := 1) (j := 2) (by omega) (by omega))
      _ = K.face 1 1 (K.compTriangle q r).simplex := by rw [h3]
      _ = (K.compPath q r).simplex := (K.compTriangle q r).face1
def KanComplex.whiskerLeftCompTriangleFillerTetrahedronExact (K : KanComplex)
    {b c d e : K.Obj} (q : K.PathSpace b c) (r : K.PathSpace c d)
    (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.compTriangle r s)
      (K.whiskerLeftCompTriangleExact q r s)
      (K.compTriangle q (K.compPath r s))
      (K.compTriangle q r) := by
  let Λ := K.whiskerLeftCompHornExact q r s
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · change K.face 2 1 (K.fill Λ) = (K.whiskerLeftCompTriangleExact q r s).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 2) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)
def KanComplex.pentagonRightBackHornExact (K : KanComplex)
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
        simpa using (K.assocTriangle (K.compPath p q) r s).face0.trans
          (K.compTriangle q (K.compPath r s)).face0.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p q).face0.trans
          (K.compTriangle q (K.compPath r s)).face2.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using (K.compTriangle p q).face1.trans
          (K.assocTriangle (K.compPath p q) r s).face2.symm }
def KanComplex.pentagonRightBackFillerTetrahedronExact (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.compTriangle q (K.compPath r s))
      (K.assocTriangle (K.compPath p q) r s)
      (K.pentagonRightBackTriangle p q r s)
      (K.compTriangle p q) := by
  let Λ := K.pentagonRightBackHornExact p q r s
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 1) (by omega) (by omega)
  · change K.face 2 2 (K.fill Λ) = (K.pentagonRightBackTriangle p q r s).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)
def KanComplex.pentagonInnerBackHornExact (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Horn K.toSimplicialSet 2 2 :=
  { missing_le := by omega
    facet := fun i _ =>
      if h0 : i = 0 then (K.whiskerLeftCompTriangleExact q r s).simplex
      else if h1 : i = 1 then
        (K.whiskerRightTriangle (K.associatorPath2 p q r) s).simplex
      else (K.compTriangle p (K.compPath q r)).simplex
    compatibility := by
      intro i j hi hj hmi hmj hij
      have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
        omega
      rcases hij_cases with h01 | h03 | h13
      · rcases h01 with ⟨rfl, rfl⟩
        simpa using
          (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face0.trans
            (K.whiskerLeftCompTriangleExact q r s).face0.symm
      · rcases h03 with ⟨rfl, rfl⟩
        simpa using
          (K.compTriangle p (K.compPath q r)).face0.trans
            (K.whiskerLeftCompTriangleExact q r s).face2.symm
      · rcases h13 with ⟨rfl, rfl⟩
        simpa using
          (K.compTriangle p (K.compPath q r)).face1.trans
            (K.whiskerRightTriangle (K.associatorPath2 p q r) s).face2.symm }
def KanComplex.pentagonInnerBackFillerTetrahedronExact (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron
      (K.whiskerLeftCompTriangleExact q r s)
      (K.whiskerRightTriangle (K.associatorPath2 p q r) s)
      (K.pentagonInnerBackTriangle p q r s)
      (K.compTriangle p (K.compPath q r)) := by
  let Λ := K.pentagonInnerBackHornExact p q r s
  refine
    { simplex := K.fill Λ
      face0 := ?_
      face1 := ?_
      face2 := ?_
      face3 := ?_ }
  · simpa using! K.fill_spec Λ (i := 0) (by omega) (by omega)
  · simpa using! K.fill_spec Λ (i := 1) (by omega) (by omega)
  · change K.face 2 2 (K.fill Λ) = (K.pentagonInnerBackTriangle p q r s).simplex
    rfl
  · simpa using! K.fill_spec Λ (i := 3) (by omega) (by omega)
def KanComplex.triangleComparisonInverseExact (K : KanComplex)
    {a b c : K.Obj} {p : K.PathSpace a b} {m n : K.PathSpace a c}
    {q : K.PathSpace b c} (τ₁ : K.Triangle p m q) (τ₂ : K.Triangle p n q) :
    K.Tetrahedron
      (K.reflPath2 q).toTriangle
      (K.symmPath2 (K.trianglePath2 τ₁ τ₂)).toTriangle
      τ₁
      τ₂ := by
  let σ := (K.reflPath3 (K.reflPath2 q)).toTetrahedron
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
          simpa using ω.face0.trans σ.face0.symm
        · rcases hrest with h03 | hrest
          · rcases h03 with ⟨rfl, rfl⟩
            simpa using ρ.face0.trans σ.face2.symm
          · rcases hrest with h04 | hrest
            · rcases h04 with ⟨rfl, rfl⟩
              simpa using κ.face0.trans σ.face3.symm
            · rcases hrest with h13 | hrest
              · rcases h13 with ⟨rfl, rfl⟩
                simpa using ρ.face1.trans ω.face2.symm
              · rcases hrest with h14 | h34
                · rcases h14 with ⟨rfl, rfl⟩
                  simpa using κ.face1.trans ω.face3.symm
                · rcases h34 with ⟨rfl, rfl⟩
                  simpa using κ.face3.trans ρ.face3.symm }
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
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 0) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 σ.simplex := by rw [h0]
      _ = (K.reflPath2 q).toTriangle.simplex := σ.face1
  · have h1 : K.face 3 1 (K.fill Λ) = ω.simplex :=
      K.fill_spec Λ (i := 1) (by omega) (by omega)
    calc
      K.face 2 1 (K.face 3 2 (K.fill Λ))
          = K.face 2 1 (K.face 3 1 (K.fill Λ)) := by
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 1) (j := 1) (by omega) (by omega))
      _ = K.face 2 1 ω.simplex := by rw [h1]
      _ = (K.symmPath2 (K.trianglePath2 τ₁ τ₂)).toTriangle.simplex := ω.face1
  · have h3 : K.face 3 3 (K.fill Λ) = ρ.simplex :=
      K.fill_spec Λ (i := 3) (by omega) (by omega)
    calc
      K.face 2 2 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 3 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 2) (by omega) (by omega))
      _ = K.face 2 2 ρ.simplex := by rw [h3]
      _ = τ₁.simplex := ρ.face2
  · have h4 : K.face 3 4 (K.fill Λ) = κ.simplex :=
      K.fill_spec Λ (i := 4) (by omega) (by omega)
    calc
      K.face 2 3 (K.face 3 2 (K.fill Λ))
          = K.face 2 2 (K.face 3 4 (K.fill Λ)) := by
              symm
              simpa using (K.face_face 2 (K.fill Λ)
                (i := 2) (j := 3) (by omega) (by omega))
      _ = K.face 2 2 κ.simplex := by rw [h4]
      _ = τ₂.simplex := κ.face2
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
def fillFour (K : KanComplex) (m : Nat) (hm : m≤4)
    (facets : Nat → K.Simplex 3)
    (compat : ∀ i j, i≤4 → j≤4 → i≠m → j≠m → i<j →
      K.face 2 i (facets j) = K.face 2 (j-1) (facets i)) :
    {w : K.Simplex 4 // ∀ j, j≤4 → j≠m → K.face 3 j w = facets j} := by
  let Λ : Horn K.toSimplicialSet 3 m :=
    ⟨hm,fun i _ => facets i,by
      intro i j hi hj hmi hmj hij
      exact compat i j hi hj hmi hmj hij⟩
  exact ⟨K.fill Λ,fun j hj h => K.fill_spec Λ (i:=j) hj h⟩
/-- Duplicate the middle vertex of a genuine triangle. -/
def duplicatedMiddle (K : KanComplex) {a b c : K.Obj}
    {p : K.PathSpace a b} {q : K.PathSpace b c} {r : K.PathSpace a c}
    (T : K.Triangle p r q) :
    K.Tetrahedron (K.sourceDegenerateTriangle q) T T (K.reflPath2 p).toTriangle := by
  refine ⟨K.degen 2 1 T.simplex,?_,?_,?_,?_⟩
  · rw [K.face_degen_lt 1 T.simplex (i:=0) (j:=1) (by omega) (by omega),T.face0]
    rfl
  · exact K.face_degen_eq 1 T.simplex (i:=1) (by omega)
  · exact K.face_degen_succ 1 T.simplex (i:=1) (by omega)
  · rw [K.face_degen_gt 1 T.simplex (i:=3) (j:=1) (by omega) (by omega),T.face2]
    rfl
/-- First native pentagon shell. It recovers the right-back face on the
left-associated prefix before transporting along the exact associator. -/
def KanComplex.pentagonTransportFirst (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron (K.whiskerLeftCompTriangleExact q r s)
      (K.compTriangle (K.compPath (K.compPath p q) r) s)
      (K.pentagonRightBackTriangle p q r s)
      (K.assocTriangle p q r) := by
  let A := K.whiskerLeftCompTriangleFillerTetrahedronExact q r s
  let B := K.assocTriangleFillerTetrahedron (K.compPath p q) r s
  let C := K.pentagonRightBackFillerTetrahedronExact p q r s
  let D := K.assocTriangleFillerTetrahedron p q r
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=3 then C.simplex else D.simplex
  let F := fillFour K 2 (by omega) f (by
    intro i j hi hj hn hnj hlt
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨
        (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face2.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face1.trans B.face2.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face3.trans C.face3.symm)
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
/-- Second native pentagon shell. Its result is another *actual filler*
for the exact original inner-back horn, but carrying the right-back
triangle as the omitted face. -/
def KanComplex.pentagonTransportSecond (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    K.Tetrahedron (K.whiskerLeftCompTriangleExact q r s)
      (K.whiskerRightTriangle (K.associatorPath2 p q r) s)
      (K.pentagonRightBackTriangle p q r s)
      (K.compTriangle p (K.compPath q r)) := by
  let A := duplicatedMiddle K (K.whiskerLeftCompTriangleExact q r s)
  let B := K.whiskerRightTriangleFillerTetrahedron (K.associatorPath2 p q r) s
  let C := K.pentagonTransportFirst p q r s
  let D := K.triangleComparisonInverseExact (K.assocTriangle p q r)
    (K.compTriangle p (K.compPath q r))
  let f (i : Nat) := if i=0 then A.simplex else if i=1 then B.simplex
    else if i=2 then C.simplex else D.simplex
  let F := fillFour K 3 (by omega) f (by
    intro i j hi hj hn hnj hlt
    have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=4) ∨
        (i=1 ∧ j=2) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=4) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face1.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face1.trans B.face1.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face2.trans C.face3.symm)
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
/-- Close the back comparison at the bare Kan interface: the prism
between the original and alternate inner-back horn fillers leaves both
shared edges exactly reflexive. -/
theorem KanComplex.pentagonReflexiveBackTetrahedron (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Tetrahedron
      (K.reflPath2 (K.compPath q (K.compPath r s))).toTriangle
      (K.reflPath2 (K.compPath (K.compPath (K.compPath p q) r) s)).toTriangle
      (K.pentagonRightBackTriangle p q r s)
      (K.pentagonInnerBackTriangle p q r s)) := by
  let A := K.pentagonTransportSecond p q r s
  let B := K.pentagonInnerBackFillerTetrahedronExact p q r s
  have common : ∀ j, j≤3 → j≠2 → K.face 2 j A.simplex = K.face 2 j B.simplex := by
    intro j hj hn
    have h : j=0 ∨ j=1 ∨ j=3 := by omega
    rcases h with rfl|rfl|rfl
    · exact A.face0.trans B.face0.symm
    · exact A.face1.trans B.face1.symm
    · exact A.face3.trans B.face3.symm
  obtain ⟨w,h2,h3,other⟩ := K.compareHornFillers_missingFacets_exact
    (n:=1) (missing:=2) (by omega) A.simplex B.simplex common
  refine ⟨⟨w,?_,?_,h2.trans A.face2,h3.trans B.face2⟩⟩
  · calc
      K.face 2 0 w = K.degen 1 1 (K.face 1 0 (K.face 2 2 A.simplex)) := other 0 (by omega)
      _ = _ := by rw [A.face2, (K.pentagonRightBackTriangle p q r s).face0]; rfl
  · calc
      K.face 2 1 w = K.degen 1 1 (K.face 1 1 (K.face 2 2 A.simplex)) := other 1 (by omega)
      _ = _ := by rw [A.face2, (K.pentagonRightBackTriangle p q r s).face1]; rfl
/-- The full exact selected semantic pentagon witness, in a bare native
Kan complex. No extensionality, geometry, strict filler uniqueness,
front-seed class, or assumed pentagon appears. -/
noncomputable def KanComplex.pentagonWitness_native (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) : FixedRecipe.PentagonWitness K p q r s :=
  let back := K.tetrahedronPath3 (K.pentagonInnerBackComparisonTetrahedron p q r s)
    (Classical.choice (K.pentagonReflexiveBackTetrahedron p q r s))
  K.pentagonPath3OfBackComparisonReflPath3 p q r s back
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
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
/-- Native mixed-whiskering prism with the original nested right-whisker triangles -/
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
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face1.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face1.trans B.face1.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face2.trans C.face3.symm)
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
/-- Apply both original right-whiskering comparisons to obtain the naturality tetrahedron -/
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
    · simpa [f] using B.face0.trans A.face0.symm
    · simpa [f] using C.face0.trans A.face2.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face1.trans B.face2.symm
    · simpa [f] using D.face1.trans B.face3.symm
    · simpa [f] using D.face3.trans C.face3.symm)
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
/-- Compare the exact midpoint tetrahedron with the right-whisker naturality tetrahedron -/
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
    · simpa [f] using B.face0.trans A.face1.symm
    · simpa [f] using C.face0.trans A.face2.symm
    · simpa [f] using D.face0.trans A.face3.symm
    · simpa [f] using C.face2.trans B.face2.symm
    · simpa [f] using D.face2.trans B.face3.symm
    · simpa [f] using D.face3.trans C.face3.symm)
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
/-- The exact missing right-half normalized boundary closes natively.
Reverse the final two vertices while forcing the front to stay the
literal doubly degenerate triangle, not a symmetric representative. -/
def KanComplex.mixedNormalizedBoundary_native (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) :
    K.Tetrahedron (K.reflPath2 (K.reflPath d)).toTriangle
      (K.symmPath2 (K.associatorPath2 α γ δ)).toTriangle
      (K.whiskerRightPath2 (K.whiskerLeftPath2 α η) δ).toTriangle
      (K.whiskerLeftWhiskerRightMidPath2 α η δ).toTriangle :=
  K.reverseParallelTetrahedron (K.mixedTransportThird α η δ)
    (K.reflPath3 (K.reflPath2 (K.reflPath d))).toTetrahedron
/-- The original fixed-filler mixed-whiskering source witness from bare
native Kan data alone. -/
def KanComplex.mixedWitness_native (K : KanComplex) {a b c d : K.Obj}
    (α : K.PathSpace a b) {β γ : K.PathSpace b c}
    (η : K.Path2 β γ) (δ : K.PathSpace c d) : FixedRecipe.MixedWitness K α η δ :=
  K.whiskerLeftWhiskerRightPath3FromTriangleComparison α η δ
    (K.whiskerLeftWhiskerRightTriangleComparisonFromPentagonWhiskerFront α η δ
      (K.whiskerLeftWhiskerRightMidFrontPath3FromBoundaryTetrahedron α η δ
        (K.mixedNormalizedBoundary_native α η δ)))
end HigherLambdaModel.Lambda.ExtensionalKan
namespace HigherLambdaModel.Lambda.ExtensionalKan
/-- Both exact source constructor-boundary obligations of Proposition
10.1 follow from the chosen horn fillers of the bare input. -/
theorem KanComplex.fixedRecipe_nativeWitnesses (K : KanComplex) :
    FixedRecipe.ReflectsFrontSeedRoutes K where
  mixed := fun {_ _ _ _} p {_ _} η r => ⟨K.mixedWitness_native p η r⟩
  pentagon p q r s := ⟨K.pentagonWitness_native p q r s⟩
/-- The genuine, assumption-free front-seed adapter on the original
native model, preserving all underlying simplicial and lambda data. -/
noncomputable def ExtensionalKanComplex.toFrontSeedCoherentNative (M : ExtensionalKanComplex) :
    FrontSeedCoherentExtensionalKanComplex :=
  FixedRecipe.lift M M.toReflexiveKanComplex.toKanComplex.fixedRecipe_nativeWitnesses
@[simp] theorem ExtensionalKanComplex.toFrontSeedCoherentNative_forget (M : ExtensionalKanComplex) :
    M.toFrontSeedCoherentNative.toExtensionalKanComplex = M := rfl
end HigherLambdaModel.Lambda.ExtensionalKan

namespace HigherLambdaModel.Lambda.ExtensionalKan

open Term HigherTerms

/-- The front-seed forgetful projection admits a section on all extensional
Kan lambda models, without changing any of their underlying data. -/
theorem frontSeedCompletion_exists (K : ExtensionalKanComplex) :
    ∃ L : FrontSeedCoherentExtensionalKanComplex, L.toExtensionalKanComplex = K :=
  ⟨K.toFrontSeedCoherentNative, K.toFrontSeedCoherentNative_forget⟩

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
            (reductionSeq_in_Theory1 K s))))) := by
  exact ⟨K.toFrontSeedCoherentNative.reductionSeq_pentagon_in_Theory3 p q r s⟩


end HigherLambdaModel.Lambda.ExtensionalKan

#print axioms HigherLambdaModel.Lambda.ExtensionalKan.frontSeedCompletion_exists
#print axioms HigherLambdaModel.Lambda.ExtensionalKan.reductionSeq_pentagon_without_front_seeds
