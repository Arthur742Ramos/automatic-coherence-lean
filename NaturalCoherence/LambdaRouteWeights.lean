import NaturalCoherence.LambdaKanBridge
import NaturalCoherence.GNerveGauge

/-!
# Reduction lists as edges of `N(G) × K(A, 2)` over the βη term model

`LambdaKanBridge.lean` links the term model to a Kan complex at the vertex level. The archived
interpreter sends every generating step to a degenerate edge, so in a `K(A, 2)` fibre the only
invariant of an actual reduction list is its length (`val_reductionSeq_in_eq`). Two lists of the
same length, such as the two routes of the balanced diamond, are never separated.

This file goes one level up. The fibres are `N(G) × K(A, 2)` (`GAKan b`, for an arbitrary group
`G`, coefficients `A` and composition labels `b`), whose edges carry group elements. Each forward
step `M → N` of an actual list is sent to the edge carrying `w M N` and each backward step to its
inverse, for an **arbitrary weight** `w : Term → Term → G`. The result is included in the
component of the disjoint union over the βη classes `TM` that holds `M`:

* `routeWeight w p`: the product of the weights along `p`. `routeWeight_concat`: it is
  multiplicative under concatenation.
* `fibrePath`: the edge of `GAKan b` carrying `routeWeight w p`. `fibrePath_refl` (the reflexive
  path), `fibrePath_concat` (the chosen composite of the two pieces).
* `routePath`: the included path in `WKan b = ⊔_{d ∈ TM} GAKan b`, from the vertex over `[M]` to
  itself, the vertex of `[N] = [M]` (`wVertex_eq`).
* **`nonempty_path2_routePath_iff`**: two interpreted lists with the same endpoints are joined by
  a `2`-cell of the total space iff their weights are equal.
* The archived length invariant is the special case `w = 1 ∈ ℤ`: `routeWeight_lengthWeight`
  gives the signed length (the length on forward lists).
* **Redex positions** (`redexWeight`, in the free group on `Bool`): the weight of a step is the
  word of the position of the outermost subterm where its endpoints differ (`false` = function
  side, `true` = argument side). The two routes of the balanced diamond have **the same length
  but different weights** (`Diamond.routeWeight_ne`). So their interpretations are parallel paths
  with no `2`-cell between them (`Diamond.not_path2`).

Scope: this interprets reduction lists, not terms. `WKan b` is not a λ-model, and the
interpretation does not extend to the archived `Homotopy2` cells. `Diamond.not_path2` shows that
the image of `Diamond.cell` would be a `2`-cell that does not exist. A weight that is constant on
diamonds (e.g. the length weight) avoids this, but then the diamond routes are not separated.
-/

namespace NaturalCoherence.LambdaKan

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan
open HigherLambdaModel.Lambda.HigherTerms
open NaturalCoherence.Lambda

/-! ### The classical composition constant -/

/-- The classical composition constant is forced only when `A` is trivial. For a nontrivial `A`,
every label is the label of some filler, and `classicalChoice A` is whichever one
`Classical.choice` returns. -/
theorem classicalChoice_eq_zero_of_subsingleton (A : Type) [AddCommGroup A] [Subsingleton A] :
    classicalChoice A = 0 :=
  Subsingleton.elim _ _

/-- Every constant is the composition label of the corresponding model `KA2c A c`. -/
theorem KA2c_compSimplex_val (A : Type) [AddCommGroup A] (c : A) :
    KA2c.val ((KA2c A c).compSimplex ((KA2c A c).reflPath (KA2Kan.vertex A))
      ((KA2c A c).reflPath (KA2Kan.vertex A))) = c :=
  KA2.val2_ofLabel c

/-! ### Weights of reduction lists -/

section Weights

variable {G : Type} [Group G] (w : Term → Term → G)

/-- The product of the step weights along an actual reduction list (backward steps inverted). -/
def routeWeight : {M N : Term} → ReductionSeq M N → G
  | _, _, .refl _ => 1
  | M, _, .step (N := N) _ rest => w M N * routeWeight rest
  | M, _, .stepInv (N := N) _ rest => (w N M)⁻¹ * routeWeight rest

@[simp] lemma routeWeight_refl (M : Term) : routeWeight w (.refl M) = 1 := rfl

/-- **Weights are multiplicative under concatenation.** -/
theorem routeWeight_concat {M N P : Term} (p : ReductionSeq M N) (q : ReductionSeq N P) :
    routeWeight w (ReductionSeq.concat p q) = routeWeight w p * routeWeight w q := by
  induction p with
  | refl _ => simp [ReductionSeq.concat, routeWeight]
  | step _ rest ih => simp only [ReductionSeq.concat, routeWeight, ih, mul_assoc]
  | stepInv _ rest ih => simp only [ReductionSeq.concat, routeWeight, ih, mul_assoc]

/-- The length weight: every step carries `1 ∈ ℤ`. -/
def lengthWeight : Term → Term → Multiplicative ℤ := fun _ _ => Multiplicative.ofAdd 1

/-- Forward steps minus backward steps. -/
def signedLength : {M N : Term} → ReductionSeq M N → ℤ
  | _, _, .refl _ => 0
  | _, _, .step _ rest => signedLength rest + 1
  | _, _, .stepInv _ rest => signedLength rest - 1

/-- **The length weight records the signed length**, which is the length on forward lists, the
invariant of the archived interpreter. -/
theorem routeWeight_lengthWeight {M N : Term} (p : ReductionSeq M N) :
    routeWeight lengthWeight p = Multiplicative.ofAdd (signedLength p) := by
  induction p with
  | refl _ => rfl
  | step _ rest ih =>
    rw [routeWeight, ih, signedLength, lengthWeight, ← ofAdd_add, add_comm]
  | stepInv _ rest ih =>
    rw [routeWeight, ih, signedLength, lengthWeight, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg,
      add_comm]

end Weights

/-! ### Edges of `N(G) × K(A, 2)` -/

section Edges

variable {G : Type} [Group G] {A : Type} [AddCommGroup A] (b : G → G → A)

/-- The vertex. -/
def gaVtx : (GAKan b).Obj := ((Cocycle1G.ofPot fun _ => 1), Cocycle2A.zero 1)

instance : Unique (GAKan b).Obj where
  default := gaVtx b
  uniq _ := Subsingleton.elim _ _

/-- The edge carrying `g`. -/
def gaEdge (g : G) : (GAKan b).PathSpace (gaVtx b) (gaVtx b) where
  simplex := (Cocycle1G.ofPot (fun q : Fin 2 => if q = 0 then 1 else g), Cocycle2A.zero 2)
  source := Subsingleton.elim _ _
  target := Subsingleton.elim _ _

@[simp]
lemma gv_gaEdge (g : G) : GAKan.gv b (gaEdge b g).simplex = g := by
  simp [GAKan.gv, gaEdge, Cocycle1G.ofPot]

end Edges

/-! ### The disjoint union over βη classes and the interpretation of lists -/

section Routes

variable {G : Type} [Group G] {A : Type} [AddCommGroup A] (b : G → G → A) (w : Term → Term → G)

/-- `⊔_{d ∈ TM} N(G) × K(A, 2)`, with composition labels `b` in every fibre. -/
noncomputable abbrev WKan : NKan := sigmaKan (fun _ : TM => GAKan b)

/-- The vertex over a βη class. -/
noncomputable def wVertex (d : TM) : (WKan b).Obj := ⟨d, gaVtx b⟩

/-- **Vertices are the βη classes.** -/
noncomputable def wVertexEquiv : (WKan b).Obj ≃ TM := vertexEquiv (K := fun _ : TM => GAKan b)

@[simp] lemma wVertexEquiv_wVertex (d : TM) : wVertexEquiv b (wVertex b d) = d := rfl

/-- The vertex of a list's target is that of its source. -/
theorem wVertex_eq {M N : Term} (p : ReductionSeq M N) :
    wVertex b (cls N) = wVertex b (cls M) := by
  rw [cls_eq_iff.2 (ReductionSeq.toBetaEtaConv p)]

/-- The interpretation of a list in the fibre: the edge carrying its weight. -/
def fibrePath {M N : Term} (p : ReductionSeq M N) :
    (GAKan b).PathSpace (gaVtx b) (gaVtx b) :=
  gaEdge b (routeWeight w p)

@[simp] lemma gv_fibrePath {M N : Term} (p : ReductionSeq M N) :
    GAKan.gv b (fibrePath b w p).simplex = routeWeight w p :=
  gv_gaEdge b _

/-- The empty list is the reflexive path. -/
theorem fibrePath_refl (M : Term) :
    fibrePath b w (.refl M) = (GAKan b).reflPath (gaVtx b) :=
  GAKan.path_ext (by rw [gv_fibrePath, GAKan.gv_reflPath, routeWeight_refl])

/-- **Concatenation is the chosen composite.** -/
theorem fibrePath_concat {M N P : Term} (p : ReductionSeq M N) (q : ReductionSeq N P) :
    fibrePath b w (ReductionSeq.concat p q) = (GAKan b).compPath (fibrePath b w p) (fibrePath b w q) :=
  GAKan.path_ext (by rw [gv_fibrePath, GAKan.gv_compPath, gv_fibrePath, gv_fibrePath,
    routeWeight_concat])

/-- The interpretation of a list in the total space: the fibre path, included over `[M]`. -/
noncomputable def routePath {M N : Term} (p : ReductionSeq M N) :
    (WKan b).PathSpace (wVertex b (cls M)) (wVertex b (cls M)) :=
  (ι (fun _ : TM => GAKan b) (cls M)).path (fibrePath b w p)

/-- **Two interpreted lists with the same endpoints are joined by a `2`-cell of the total space
iff their weights are equal.** -/
theorem nonempty_path2_routePath_iff {M N : Term} (p q : ReductionSeq M N) :
    Nonempty ((WKan b).Path2 (routePath b w p) (routePath b w q)) ↔
      routeWeight w p = routeWeight w q := by
  constructor
  · rintro ⟨ω⟩
    obtain ⟨α, _⟩ := path2_of_iota (K := fun _ : TM => GAKan b) (cls M) ω
    have h := GAKan.gv_path2 α
    rwa [gv_fibrePath, gv_fibrePath] at h
  · intro h
    exact ⟨(ι (fun _ : TM => GAKan b) (cls M)).path2
      (GAKan.mkPath2 _ _ (by rw [gv_fibrePath, gv_fibrePath, h]) 0)⟩

end Routes

/-! ### Redex positions -/

open Term

/-- The position of the outermost subterm where two terms differ, as a list of directions
(`false`: function side of an application, `true`: argument side; `λ` is transparent). -/
def diffPos : Term → Term → List Bool
  | app f a, app f' a' => if f = f' then true :: diffPos a a' else
      if a = a' then false :: diffPos f f' else []
  | lam t, lam t' => diffPos t t'
  | _, _ => []

/-- The word of a position in the free group on the two directions. -/
def posWord (l : List Bool) : FreeGroup Bool := (l.map FreeGroup.of).prod

/-- **The redex weight**: the word of the position where a step acts. -/
def redexWeight (X Y : Term) : FreeGroup Bool := posWord (diffPos X Y)

namespace Diamond

theorem redexWeight_s₁ : redexWeight M N₁ = FreeGroup.of false := by
  simp [redexWeight, diffPos, posWord, M, N₁, I]

theorem redexWeight_t₁ : redexWeight N₁ P = FreeGroup.of true := by
  simp [redexWeight, diffPos, posWord, N₁, P, I]

theorem redexWeight_s₂ : redexWeight M N₂ = FreeGroup.of true := by
  simp [redexWeight, diffPos, posWord, M, N₂, I]

theorem redexWeight_t₂ : redexWeight N₂ P = FreeGroup.of false := by
  simp [redexWeight, diffPos, posWord, N₂, P, I]

theorem routeWeight_route₁ :
    routeWeight redexWeight route₁ = FreeGroup.of false * FreeGroup.of true := by
  simp [route₁, routeWeight, redexWeight_s₁, redexWeight_t₁]

theorem routeWeight_route₂ :
    routeWeight redexWeight route₂ = FreeGroup.of true * FreeGroup.of false := by
  simp [route₂, routeWeight, redexWeight_s₂, redexWeight_t₂]

/-- **Same length, different weights**: the two routes of the balanced diamond (both of length
`2`, `route₁_length`, `route₂_length`) contract the left and the right redex in opposite orders,
and their redex weights `L·R` and `R·L` differ in the free group. -/
theorem routeWeight_ne : routeWeight redexWeight route₁ ≠ routeWeight redexWeight route₂ := by
  rw [routeWeight_route₁, routeWeight_route₂]
  intro h
  have := congrArg FreeGroup.toWord h
  simp [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.reduce] at this

/-- **The interpreted diamond routes are not joined by any `2`-cell**, in any
`⊔_{TM} N(G) × K(A, 2)` with `G` the free group on two directions. -/
theorem not_path2 {A : Type} [AddCommGroup A] (b : FreeGroup Bool → FreeGroup Bool → A) :
    IsEmpty ((WKan b).Path2 (routePath b redexWeight route₁) (routePath b redexWeight route₂)) :=
  ⟨fun ω => routeWeight_ne ((nonempty_path2_routePath_iff b redexWeight _ _).1 ⟨ω⟩)⟩

/-- With the length weight the two routes are joined by a `2`-cell (it is the archived
invariant). -/
theorem path2_lengthWeight {A : Type} [AddCommGroup A]
    (b : Multiplicative ℤ → Multiplicative ℤ → A) :
    Nonempty ((WKan b).Path2 (routePath b lengthWeight route₁) (routePath b lengthWeight route₂)) :=
  (nonempty_path2_routePath_iff b lengthWeight _ _).2 rfl

end Diamond

end NaturalCoherence.LambdaKan
