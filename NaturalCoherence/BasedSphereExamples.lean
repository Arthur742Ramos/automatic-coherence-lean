import NaturalCoherence.SphereUnitors
import NaturalCoherence.SphereNonContractible

/-!
# The sphere examples in the based-vertex subcomplexes `K(S²)` and `K(S³)`

For a topological space `T` and a point `t₀ ∈ T`, `K T t₀` is the based-vertex subcomplex
`Based.basedSubcomplex (pt t₀)` of the singular complex `Sing T` (simplices all of whose vertices
are `t₀`; definitionally `Geometric.basedSingular T t₀`). It is a Kan complex with one vertex, and
`Based.homotopyClassesEquiv` identifies its pointed classes in positive degree with those of
`Sing T`.

## 1. Restricted transport of the chosen-unitor computation (`SigmaChoice`)

Section 42 (`SphereUnitors.lean`) computes the chosen unitors of one chosen Kan structure on
`Sing S²`. Here the computation is stated once for every **`SigmaChoice`**: a chosen Kan complex
`C` with a simplicial map `φ : C.X ⟶ Sing S²`, a vertex `c ↦ south`, and a triangle `τ` of `C`
with degenerate faces at `c`, `τ ≫ φ = σ` (the quotient triangle), which is the chosen filler of
its own `(2, 1)`-horn. Nothing else about `C` is assumed: its other fillers (in particular all
`3`-dimensional ones) are arbitrary. The labels are read in `Sing S²` through `φ`
(`labelP α = pi2EquivS [φ α]`), and the boundary equation of section 42 is applied to the
`φ`-image of each `3`-simplex of `C` (`alt4`). Results: `compPath_e` (`e ⋆ e = e`),
`label_lam = -1`, `label_rho = -1`, `label_idCell = 0`, `label_eq_of_path3`, and no exact
`Path3` between either unitor and the identity `2`-cell.

Instances: `ofS2` (`C = chosenS2`, `φ = 𝟙`; its labels are definitionally section 42's labels,
`ofS2_labelP`), and `ofK`, the based example below.

## 2. The chosen example in `K(S²)` itself

`chosenK := overrideKan (ChosenKan.ofKanComplex K(S²)) hornEEK sigK`: the classical chosen
fillers of the Kan complex `K(S²)`, except the single degenerate `(2, 1)`-horn `(e, e)` at the
unique vertex, which is filled by `sigK`, the lift of the quotient triangle `σ` into `K(S²)`
(`Based.pullPt (sigma 1)`). Every other horn keeps its classical filler (`chosenK_fill_of_ne`).
The native horn of `(e, e)` is checked to be exactly the overridden horn (`compHorn_desc`), so
`e ⋆ e = e` in `K(S²)`. The chosen unitors of `chosenK` are **pointed simplices of `K(S²)`**
(`cellPtK`), and their classes in `HomotopyClasses K(S²) 2` are computed through the numerical
coordinate `degK = pi2EquivS ∘ Based.homotopyClassesEquiv`:
`degK [λ] = degK [ρ] = -1`, `degK [σ] = 1`, `degK [const] = 0`. The classical fillers of
`K(S²)` are chosen independently of those of `Sing S²`, so the `3`-simplices are not claimed to
agree with section 42's; only the labels are compared (`labelP_lamK_eq`).

## 3. Constant and quotient tetrahedra in `K(S³)`

`tetQ := pullPt (sigma 2)` and `tetC := pullPt const` are pointed `3`-simplices of `K(S³)` with
the same boundary; they are distinct, their classes differ, no `4`-simplex of `K(S³)` relates them
in either direction, and the pointed boundary `(tetQ, c, …, c)` of `Δ[4]` has no filler in
`K(S³)`. All from the existing obstruction `S3.class_ne_one` (sections 34/36) through
`Based.homotopyClassesEquiv`.

## Numerical degrees: what is and is not done

* `S²`: genuinely numerical. `degK` is the Hopf degree of section 40 (normalised `[σ] ↦ 1`),
  transported along `Based.homotopyClassesEquiv`; it is a bijection with `ℤ`, so the values
  `0` (constant triangle) and `1` (quotient triangle) are actual integer invariants, not booleans.
* `S³`: **only the boolean obstruction** (`[tetQ] ≠ [tetC]`). No numerical degree is defined for
  `S³`. A genuine one needs either `π₃ (S³) ≅ ℤ` or `H₃ (S³; ℤ) ≅ ℤ` together with a Hurewicz-type
  comparison, and neither is available: the repository's Hopf-degree route uses the circle
  bundle `S³ → S²` and has no analogue one dimension up, and the pinned Mathlib has simplicial
  homology (`SSet.homology`) and its homotopy invariance but no excision / Mayer–Vietoris and no
  computation of the homology of a sphere. We do not count `[tetQ] ≠ [tetC]` as "degree `1` vs
  `0`".
-/

open CategoryTheory Simplicial SSet TopCat
open HigherLambdaModel.Lambda

set_option autoImplicit false

noncomputable section

namespace NaturalCoherence

namespace BasedSphereExamples

open SphereUnitors ActualSpheres SphereTwoPi Geometric Based SingularLoops IntervalExample

/-- **`K(T)`**: the based-vertex subcomplex of `Sing T` at `t₀` (simplices all of whose vertices
are `t₀`). -/
abbrev K (T : TopCat.{0}) (t₀ : T) : SSet.{0} := (basedSubcomplex (pt t₀) : SSet.{0})

lemma K_eq_basedSingular (T : TopCat.{0}) (t₀ : T) : K T t₀ = basedSingular T t₀ := rfl

instance (T : TopCat.{0}) (t₀ : T) : KanComplex (K T t₀) := basedSubcomplex_kanComplex (pt t₀)

/-! ### Simplicial maps and the face/degeneracy operators -/

section Maps

variable {X Y : SSet.{0}} (φ : X ⟶ Y)

lemma app_δ {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    φ.app _ (X.δ i x) = Y.δ i (φ.app _ x) :=
  ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ i).op) x

lemma app_σ {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    φ.app _ (X.σ i x) = Y.σ i (φ.app _ x) :=
  ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.σ i).op) x

end Maps

/-! ### Restricted transport: chosen structures with `fill (e, e) = σ` over `Sing S²` -/

/-- A chosen Kan complex `C` over `Sing S²` (through `φ`), with a vertex `c` over the south pole
and a triangle `τ` over the quotient triangle `σ`, all of whose faces are degenerate at `c`, and
which is the chosen filler of its own `(2, 1)`-horn. Nothing is assumed about the other chosen
fillers of `C`. -/
structure SigmaChoice where
  /-- The chosen Kan complex. -/
  C : ChosenKan.{0}
  /-- The comparison map to `Sing S²`. -/
  φ : C.X ⟶ XS
  /-- The base vertex. -/
  c : C.X _⦋0⦌
  hc : φ.app _ c = a
  /-- The triangle over `σ`. -/
  τ : Δ[2] ⟶ C.X
  hτ : τ ≫ φ = sigMap
  hτδ : ∀ j : Fin 3, stdSimplex.δ j ≫ τ = const c
  hfill : C.fill (Λ[2, 1].ι ≫ τ) = τ

namespace SigmaChoice

variable (S : SigmaChoice)

/-- The native Kan complex of `S.C`. -/
abbrev N : NKan := S.C.toNKan

lemma face_val {n : ℕ} (i : Fin (n + 2)) (T : S.C.X _⦋n + 1⦌) :
    S.N.face n i.val T = S.C.X.δ i T := by
  show S.C.nface n i.val T = _
  exact S.C.nface_eq (by omega) T

lemma degen_val {n : ℕ} (i : Fin (n + 1)) (T : S.C.X _⦋n⦌) :
    S.N.degen n i.val T = S.C.X.σ i T := by
  show S.C.ndegen n i.val T = _
  exact S.C.ndegen_eq (by omega) T

/-- The degenerate loop at `c`. -/
def e : S.N.PathSpace S.c S.c := S.N.reflPath S.c

lemma e_simplex : S.e.simplex = S.C.X.σ 0 S.c := S.degen_val (0 : Fin 1) S.c

lemma degenEdge : SSet.yonedaEquiv.symm (S.C.X.σ 0 S.c) = const S.c := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, comp_const]

lemma δ_tau (j : Fin 3) : S.C.X.δ j (SSet.yonedaEquiv S.τ) = S.C.X.σ 0 S.c := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, S.hτδ j, ← S.degenEdge, Equiv.apply_symm_apply]

/-- **Horn selection.** The native composition horn of `(e, e)` is exactly the horn of `τ`. -/
theorem compHorn_desc :
    (S.C.hornFamily_isCompatible (S.N.compHorn S.e S.e)).desc = Λ[2, 1].ι ≫ S.τ := by
  apply horn.hom_ext'
  intro j hj
  rw [horn.IsCompatible.ι_desc]
  refine Eq.trans ?_ (horn.ι_ι_assoc (1 : Fin 3) j hj S.τ).symm
  refine Eq.trans ?_ (S.hτδ j).symm
  show SSet.yonedaEquiv.symm ((S.N.compHorn S.e S.e).facet j.val _) = SSet.const S.c
  simp only [ExtensionalKan.KanComplex.compHorn]
  split_ifs <;> exact (congrArg _ S.e_simplex).trans S.degenEdge

/-- The chosen composition triangle of `(e, e)` is `τ`. -/
theorem compSimplex_e : S.N.compSimplex S.e S.e = SSet.yonedaEquiv S.τ := by
  change SSet.yonedaEquiv (S.C.fill _) = _
  rw [compHorn_desc]
  exact congrArg _ S.hfill

/-- **`e ⋆ e = e`.** -/
theorem compPath_e : S.N.compPath S.e S.e = S.e := by
  apply NKan.pathSpace_ext
  change S.N.face 1 1 (S.N.compSimplex S.e S.e) = S.e.simplex
  rw [compSimplex_e]
  exact (S.face_val (1 : Fin 3) _).trans ((S.δ_tau 1).trans S.e_simplex.symm)

lemma compPath_e_simplex : (S.N.compPath S.e S.e).simplex = S.e.simplex := by rw [compPath_e]

/-! #### Labels through `φ` -/

lemma φ_degen : S.φ.app _ (S.C.X.σ 0 S.c) = XS.σ 0 a := by rw [app_σ, S.hc]

lemma φ_faces {s : S.C.X _⦋2⦌} (h : ∀ j : Fin 3, S.C.X.δ j s = S.C.X.σ 0 S.c) (j : Fin 3) :
    XS.δ j (S.φ.app _ s) = XS.σ 0 a := by
  rw [← app_δ, h j, S.φ_degen]

/-- The label of a triangle of `C` with degenerate faces: the normalised class (`[σ] ↦ 1`) of
its image in `Sing S²`. -/
def label (s : S.C.X _⦋2⦌) (h : ∀ j : Fin 3, S.C.X.δ j s = S.C.X.σ 0 S.c) : ℤ :=
  pi2EquivS (HomotopyClasses.mk (ptOf (S.φ.app _ s) (S.φ_faces h)))

lemma label_congr {s s' : S.C.X _⦋2⦌} (e : s = s')
    (h : ∀ j : Fin 3, S.C.X.δ j s = S.C.X.σ 0 S.c) (h' : ∀ j : Fin 3, S.C.X.δ j s' = S.C.X.σ 0 S.c) :
    S.label s h = S.label s' h' := by subst e; rfl

lemma label_degen (i : Fin 2) {s : S.C.X _⦋2⦌} (hs : s = S.C.X.σ i (S.C.X.σ 0 S.c))
    (h : ∀ j : Fin 3, S.C.X.δ j s = S.C.X.σ 0 S.c) : S.label s h = 0 :=
  class_degen i (by rw [hs, app_σ, S.φ_degen]) _

lemma label_tau (h : ∀ j : Fin 3, S.C.X.δ j (SSet.yonedaEquiv S.τ) = S.C.X.σ 0 S.c) :
    S.label (SSet.yonedaEquiv S.τ) h = 1 := by
  have e : S.φ.app _ (SSet.yonedaEquiv S.τ) = SSet.yonedaEquiv sigMap := by
    rw [← S.hτ]; rfl
  unfold label
  have : ptOf (S.φ.app _ (SSet.yonedaEquiv S.τ)) (S.φ_faces h) =
      ptOf (SSet.yonedaEquiv sigMap) (fun j => e ▸ S.φ_faces h j) := by
    congr 1
  rw [this]
  exact class_sigma _

/-- **The boundary equation, transported.** For a `3`-simplex of `C` whose native faces have
degenerate faces, the labels of its faces alternate to `0`. -/
lemma alt4 (T : S.C.X _⦋3⦌) {s0 s1 s2 s3 : S.C.X _⦋2⦌} (e0 : S.N.face 2 0 T = s0)
    (e1 : S.N.face 2 1 T = s1) (e2 : S.N.face 2 2 T = s2) (e3 : S.N.face 2 3 T = s3)
    (h0 : ∀ j : Fin 3, S.C.X.δ j s0 = S.C.X.σ 0 S.c) (h1 : ∀ j : Fin 3, S.C.X.δ j s1 = S.C.X.σ 0 S.c)
    (h2 : ∀ j : Fin 3, S.C.X.δ j s2 = S.C.X.σ 0 S.c) (h3 : ∀ j : Fin 3, S.C.X.δ j s3 = S.C.X.σ 0 S.c)
    {v0 v1 v2 v3 : ℤ} (c0 : S.label s0 h0 = v0) (c1 : S.label s1 h1 = v1)
    (c2 : S.label s2 h2 = v2) (c3 : S.label s3 h3 = v3) :
    v0 - v1 + v2 - v3 = 0 := by
  have hf : ∀ i, SSet.yonedaEquiv.symm (XS.δ i (S.φ.app _ T)) =
      (![ptOf _ (S.φ_faces h0), ptOf _ (S.φ_faces h1), ptOf _ (S.φ_faces h2),
        ptOf _ (S.φ_faces h3)] i).map := fun i => by
    rw [← app_δ, ← S.face_val i T]
    fin_cases i
    · exact congrArg (fun t => SSet.yonedaEquiv.symm (S.φ.app _ t)) e0
    · exact congrArg (fun t => SSet.yonedaEquiv.symm (S.φ.app _ t)) e1
    · exact congrArg (fun t => SSet.yonedaEquiv.symm (S.φ.app _ t)) e2
    · exact congrArg (fun t => SSet.yonedaEquiv.symm (S.φ.app _ t)) e3
  have := class_alternating (S.φ.app _ T) _ hf
  simp only [label] at c0 c1 c2 c3
  simpa [c0, c1, c2, c3] using this

lemma path2_faces {p q : S.N.PathSpace S.c S.c} (α : S.N.Path2 p q) (hp : p.simplex = S.e.simplex)
    (hq : q.simplex = S.e.simplex) (j : Fin 3) : S.C.X.δ j α.simplex = S.C.X.σ 0 S.c := by
  fin_cases j
  · exact (S.face_val (0 : Fin 3) _).symm.trans (α.face0.trans S.e_simplex)
  · exact (S.face_val (1 : Fin 3) _).symm.trans (α.face1.trans (hq.trans S.e_simplex))
  · exact (S.face_val (2 : Fin 3) _).symm.trans (α.face2.trans (hp.trans S.e_simplex))

lemma triangle_faces {p m q : S.N.PathSpace S.c S.c} (t : S.N.Triangle p m q)
    (hp : p.simplex = S.e.simplex) (hm : m.simplex = S.e.simplex) (hq : q.simplex = S.e.simplex)
    (j : Fin 3) : S.C.X.δ j t.simplex = S.C.X.σ 0 S.c := by
  fin_cases j
  · exact (S.face_val (0 : Fin 3) _).symm.trans (t.face0.trans (hq.trans S.e_simplex))
  · exact (S.face_val (1 : Fin 3) _).symm.trans (t.face1.trans (hm.trans S.e_simplex))
  · exact (S.face_val (2 : Fin 3) _).symm.trans (t.face2.trans (hp.trans S.e_simplex))

/-- The label of a native `2`-cell `e ⋆ e ⇒ e`. -/
def labelP (α : S.N.Path2 (S.N.compPath S.e S.e) S.e) : ℤ :=
  S.label α.simplex (S.path2_faces α S.compPath_e_simplex rfl)

lemma reflPath2_e_simplex : (S.N.reflPath2 S.e).simplex = S.C.X.σ 1 (S.C.X.σ 0 S.c) :=
  (S.degen_val (1 : Fin 2) S.e.simplex).trans (congrArg (fun t => S.C.X.σ 1 t) S.e_simplex)

lemma sourceDeg_e_simplex :
    (S.N.sourceDegenerateTriangle S.e).simplex = S.C.X.σ 0 (S.C.X.σ 0 S.c) :=
  (S.degen_val (0 : Fin 2) S.e.simplex).trans (congrArg (fun t => S.C.X.σ 0 t) S.e_simplex)

lemma reflPath2_compPath_simplex :
    (S.N.reflPath2 (S.N.compPath S.e S.e)).simplex = S.C.X.σ 1 (S.C.X.σ 0 S.c) := by
  change S.N.degen 1 1 (S.N.compPath S.e S.e).simplex = _
  rw [S.compPath_e_simplex]
  exact S.reflPath2_e_simplex

/-- The chosen left unitor `λ_e : e ⋆ e ⇒ e` of `C`. -/
def lam : S.N.Path2 (S.N.compPath S.e S.e) S.e := S.N.leftUnitorPath2 S.e

/-- The chosen right unitor `ρ_e : e ⋆ e ⇒ e` of `C`. -/
def rho : S.N.Path2 (S.N.compPath S.e S.e) S.e := S.N.rightUnitorPath2 S.e

/-- The identity `2`-cell `s₁ e : e ⋆ e ⇒ e`. -/
def idCell : S.N.Path2 (S.N.compPath S.e S.e) S.e where
  simplex := (S.N.reflPath2 S.e).simplex
  face0 := (S.N.reflPath2 S.e).face0
  face1 := (S.N.reflPath2 S.e).face1
  face2 := (S.N.reflPath2 S.e).face2.trans S.compPath_e_simplex.symm

lemma labelP_idCell : S.labelP S.idCell = 0 := S.label_degen 1 S.reflPath2_e_simplex _

/-- **The chosen left unitor has label `-1`.** -/
theorem labelP_lam : S.labelP S.lam = -1 := by
  let tet := S.N.leftUnitorTetrahedron S.e
  have h := S.alt4 tet.simplex tet.face0 tet.face1 tet.face2
    (tet.face3.trans S.compSimplex_e)
    (S.path2_faces (S.N.reflPath2 S.e) rfl rfl) (S.path2_faces S.lam S.compPath_e_simplex rfl)
    (S.triangle_faces (S.N.sourceDegenerateTriangle S.e) rfl rfl rfl) S.δ_tau
    (S.label_degen 1 S.reflPath2_e_simplex _) (rfl : _ = S.labelP S.lam)
    (S.label_degen 0 S.sourceDeg_e_simplex _) (S.label_tau _)
  omega

/-- **The chosen right unitor has label `-1`.** -/
theorem labelP_rho : S.labelP S.rho = -1 := by
  let tet := S.N.rightUnitorTetrahedron S.e
  have h := S.alt4 tet.simplex tet.face0 tet.face1 tet.face2
    (tet.face3.trans S.compSimplex_e)
    (S.path2_faces (S.N.reflPath2 S.e) rfl rfl) (S.path2_faces S.rho S.compPath_e_simplex rfl)
    (S.path2_faces (S.N.reflPath2 S.e) rfl rfl) S.δ_tau
    (S.label_degen 1 S.reflPath2_e_simplex _) (rfl : _ = S.labelP S.rho)
    (S.label_degen 1 S.reflPath2_e_simplex _) (S.label_tau _)
  omega

/-- A native `Path3 α β` forces `labelP α = labelP β`. -/
theorem labelP_eq_of_path3 {α β : S.N.Path2 (S.N.compPath S.e S.e) S.e} (η : S.N.Path3 α β) :
    S.labelP α = S.labelP β := by
  have h := S.alt4 η.simplex η.face0 η.face1 η.face2
    (η.face3.trans S.reflPath2_compPath_simplex)
    (S.path2_faces (S.N.reflPath2 S.e) rfl rfl) (S.path2_faces β S.compPath_e_simplex rfl)
    (S.path2_faces α S.compPath_e_simplex rfl)
    (fun j => by
      rw [← S.reflPath2_compPath_simplex]
      exact S.path2_faces (S.N.reflPath2 (S.N.compPath S.e S.e)) S.compPath_e_simplex
        S.compPath_e_simplex j)
    (S.label_degen 1 S.reflPath2_e_simplex _) (rfl : _ = S.labelP β) (rfl : _ = S.labelP α)
    (S.label_degen 1 rfl _)
  omega

/-- **No exact `Path3` between the chosen left unitor and the identity `2`-cell.** -/
theorem not_path3_lam : IsEmpty (S.N.Path3 S.lam S.idCell) ∧ IsEmpty (S.N.Path3 S.idCell S.lam) :=
  ⟨⟨fun η => by have := S.labelP_eq_of_path3 η; rw [labelP_lam, labelP_idCell] at this; omega⟩,
   ⟨fun η => by have := S.labelP_eq_of_path3 η; rw [labelP_lam, labelP_idCell] at this; omega⟩⟩

/-- **No exact `Path3` between the chosen right unitor and the identity `2`-cell.** -/
theorem not_path3_rho : IsEmpty (S.N.Path3 S.rho S.idCell) ∧ IsEmpty (S.N.Path3 S.idCell S.rho) :=
  ⟨⟨fun η => by have := S.labelP_eq_of_path3 η; rw [labelP_rho, labelP_idCell] at this; omega⟩,
   ⟨fun η => by have := S.labelP_eq_of_path3 η; rw [labelP_rho, labelP_idCell] at this; omega⟩⟩

/-- Cross-check: `labelP λ = labelP ρ` from the core recipe `reflUnitorsPath3` alone. -/
theorem labelP_lam_eq_labelP_rho : S.labelP S.lam = S.labelP S.rho :=
  S.labelP_eq_of_path3 (S.N.reflUnitorsPath3 S.c)

end SigmaChoice

/-! ### The instance `Sing S²` (section 42) -/

/-- Section 42's chosen structure `chosenS2` as a `SigmaChoice` (`φ = 𝟙`). -/
def ofS2 : SigmaChoice where
  C := chosenS2
  φ := 𝟙 _
  c := a
  hc := rfl
  τ := sigMap
  hτ := Category.comp_id _
  hτδ := (sigma 1).δ_map
  hfill := chosenS2_fill_hornEE

/-- The transported labels of `ofS2` are exactly section 42's labels. -/
theorem ofS2_labelP (α : ofS2.N.Path2 (ofS2.N.compPath ofS2.e ofS2.e) ofS2.e) :
    ofS2.labelP α = label α := rfl

/-! ### The chosen example in `K(S²)` -/

/-- `K(S²)`: the based-vertex subcomplex of `Sing S²` at the south pole. -/
abbrev KS : SSet.{0} := K (SphT 1) (SphereQuotient.south 1)

/-- The inclusion `K(S²) ⟶ Sing S²`. -/
abbrev ι : KS ⟶ XS := (basedSubcomplex a).ι

/-- The unique vertex of `K(S²)`. -/
abbrev aK : KS _⦋0⦌ := basePt a

/-- The quotient triangle `σ`, lifted into `K(S²)`. -/
def sigK : Δ[2] ⟶ KS := (pullPt (sigma 1)).map

lemma sigK_ι : sigK ≫ ι = sigMap := rfl

lemma δ_sigK (j : Fin 3) : stdSimplex.δ j ≫ sigK = const aK := (pullPt (sigma 1)).δ_map j

/-- The degenerate `(2, 1)`-horn `(e, e)` of `K(S²)`, read off from `sigK`. -/
def hornEEK : (Λ[2, 1] : SSet.{0}) ⟶ KS := Λ[2, 1].ι ≫ sigK

/-- **The chosen Kan structure on `K(S²)`**: the classical chosen fillers of the Kan complex
`K(S²)`, except that the degenerate horn `(e, e)` is filled by `sigK`. -/
def chosenK : ChosenKan.{0} :=
  overrideKan (ChosenKan.ofKanComplex KS) hornEEK sigK rfl

theorem chosenK_X : chosenK.X = KS := rfl

theorem chosenK_fill_hornEE : chosenK.fill hornEEK = sigK := overrideKan_fill_self _ _ _ _

/-- **Exactly one override**: every other horn keeps its classical filler. -/
theorem chosenK_fill_of_ne {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{0}) ⟶ KS)
    (hne : ¬ (n = 1 ∧ i.val = 1)) : chosenK.fill h = (ChosenKan.ofKanComplex KS).fill h := by
  match n, i, h with
  | 0, _, h => rfl
  | 1, ⟨0, _⟩, h => rfl
  | 1, ⟨1, _⟩, h => exact absurd ⟨rfl, rfl⟩ hne
  | 1, ⟨2, _⟩, h => rfl
  | n + 2, _, h => rfl

/-- In dimension `(2, 1)` too, only the horn `(e, e)` is overridden. -/
theorem chosenK_fill_of_ne_hornEE (h : (Λ[2, 1] : SSet.{0}) ⟶ KS) (hne : h ≠ hornEEK) :
    chosenK.fill h = (ChosenKan.ofKanComplex KS).fill h := by
  classical
  change (if h = hornEEK then sigK else (ChosenKan.ofKanComplex KS).fill h) = _
  exact ite_eq_right_iff.2 fun h' => absurd h' hne

/-- The based example as a `SigmaChoice` (`φ` the inclusion into `Sing S²`). -/
def ofK : SigmaChoice where
  C := chosenK
  φ := ι
  c := aK
  hc := rfl
  τ := sigK
  hτ := sigK_ι
  hτδ := δ_sigK
  hfill := chosenK_fill_hornEE

/-- The native Kan complex of `chosenK`. -/
abbrev NK : NKan := chosenK.toNKan

/-- The degenerate loop of `K(S²)`. -/
abbrev eK : NK.PathSpace aK aK := ofK.e

/-- **`e ⋆ e = e` in `K(S²)`.** -/
theorem compPath_eK : NK.compPath eK eK = eK := ofK.compPath_e

/-- The chosen composition triangle of `(e, e)` in `K(S²)` is `sigK`. -/
theorem compSimplex_eK : NK.compSimplex eK eK = SSet.yonedaEquiv sigK := ofK.compSimplex_e

/-- The chosen left and right unitors of `K(S²)` at `e`. -/
abbrev lamK : NK.Path2 (NK.compPath eK eK) eK := ofK.lam
abbrev rhoK : NK.Path2 (NK.compPath eK eK) eK := ofK.rho
abbrev idCellK : NK.Path2 (NK.compPath eK eK) eK := ofK.idCell

/-! #### The classes in `K(S²)` itself -/

/-- A triangle of `K(S²)` with degenerate faces, as a pointed simplex **of `K(S²)`**. -/
def ptOfK (s : KS _⦋2⦌) (h : ∀ j : Fin 3, KS.δ j s = KS.σ 0 aK) : KS.PtSimplex 2 aK :=
  ptSimplexOfδ (SSet.yonedaEquiv.symm s) fun j => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, h j]
    exact ofK.degenEdge

/-- The pointed simplex of `K(S²)` of a native `2`-cell `e ⋆ e ⇒ e` of `chosenK`. -/
def cellPtK (α : NK.Path2 (NK.compPath eK eK) eK) : KS.PtSimplex 2 aK :=
  ptOfK α.simplex (ofK.path2_faces α ofK.compPath_e_simplex rfl)

/-- **The numerical degree on `K(S²)`**: `Based.homotopyClassesEquiv` followed by the normalised
Hopf degree `pi2EquivS` of section 40 (`[σ] ↦ 1`). A bijection of pointed sets with `ℤ`. -/
def degK : HomotopyClasses KS 2 aK ≃ ℤ := (homotopyClassesEquiv a 1).trans pi2EquivS

lemma pushB_ptOfK (s : KS _⦋2⦌) (h : ∀ j : Fin 3, KS.δ j s = KS.σ 0 aK) :
    pushB (ptOfK s h) = ptOf (ι.app _ s) (ofK.φ_faces h) := by
  apply RelativeMorphism.ext
  exact (SSet.yonedaEquiv_symm_comp s ι).symm

lemma degK_ptOfK (s : KS _⦋2⦌) (h : ∀ j : Fin 3, KS.δ j s = KS.σ 0 aK) :
    degK (HomotopyClasses.mk (ptOfK s h)) = ofK.label s h := by
  change pi2EquivS (HomotopyClasses.mk (pushB (ptOfK s h))) = _
  rw [pushB_ptOfK]
  rfl

/-- The class of a `2`-cell in `K(S²)` has degree its transported label. -/
lemma degK_cellPtK (α : NK.Path2 (NK.compPath eK eK) eK) :
    degK (HomotopyClasses.mk (cellPtK α)) = ofK.labelP α := degK_ptOfK _ _

/-- **The actual chosen unitors of `K(S²)` have degree `-1`; the identity `2`-cell degree `0`.** -/
theorem degK_unitors :
    degK (HomotopyClasses.mk (cellPtK lamK)) = -1 ∧
      degK (HomotopyClasses.mk (cellPtK rhoK)) = -1 ∧
        degK (HomotopyClasses.mk (cellPtK idCellK)) = 0 :=
  ⟨(degK_cellPtK _).trans ofK.labelP_lam, (degK_cellPtK _).trans ofK.labelP_rho,
    (degK_cellPtK _).trans ofK.labelP_idCell⟩

lemma pullPt_const {T : TopCat.{0}} {t₀ : T} {n : ℕ} :
    pullPt (RelativeMorphism.const : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)) =
      RelativeMorphism.const := by
  apply RelativeMorphism.ext
  rw [← cancel_mono (basedSubcomplex (pt t₀)).ι]
  rfl

lemma homotopyClassesEquiv_one {T : TopCat.{0}} {t₀ : T} {n : ℕ} :
    homotopyClassesEquiv (pt t₀) n HomotopyClasses.one = HomotopyClasses.one := by
  rw [← Equiv.eq_symm_apply]
  change HomotopyClasses.one = HomotopyClasses.mk (pullPt RelativeMorphism.const)
  rw [pullPt_const]
  rfl

lemma homotopyClassesEquiv_mk_pullPt {T : TopCat.{0}} {t₀ : T} {n : ℕ}
    (f : (toSSet.obj T).PtSimplex (n + 1) (pt t₀)) :
    homotopyClassesEquiv (pt t₀) n (HomotopyClasses.mk (pullPt f)) = HomotopyClasses.mk f :=
  congrArg (Quot.mk _) (pushPt_pullPt f)

/-- **Degree `0` and degree `1` in `K(S²)`.** The constant triangle has degree `0`, the lifted
quotient triangle `sigK` degree `1` (Hopf degree, normalised). -/
theorem degK_const_sigma :
    degK HomotopyClasses.one = 0 ∧ degK (HomotopyClasses.mk (pullPt (sigma 1))) = 1 := by
  refine ⟨?_, ?_⟩
  · change pi2EquivS (homotopyClassesEquiv a 1 HomotopyClasses.one) = 0
    rw [homotopyClassesEquiv_one]
    exact pi2EquivS_one
  · change pi2EquivS (homotopyClassesEquiv a 1 (HomotopyClasses.mk (pullPt (sigma 1)))) = 1
    rw [homotopyClassesEquiv_mk_pullPt]
    exact pi2EquivS_sigma

/-- **In `K(S²)`, the two chosen unitors are in the same class, which is `degK⁻¹ (-1)`, is not
the base point and is not the class of `sigK`.** -/
theorem unitorsK_class :
    HomotopyClasses.mk (cellPtK lamK) = HomotopyClasses.mk (cellPtK rhoK) ∧
      HomotopyClasses.mk (cellPtK lamK) = degK.symm (-1) ∧
        HomotopyClasses.mk (cellPtK lamK) ≠ HomotopyClasses.one ∧
          HomotopyClasses.mk (cellPtK lamK) ≠ HomotopyClasses.mk (pullPt (sigma 1)) := by
  obtain ⟨hl, hr, -⟩ := degK_unitors
  obtain ⟨h0, h1⟩ := degK_const_sigma
  refine ⟨degK.injective (hl.trans hr.symm), (Equiv.eq_symm_apply _).2 hl, fun h => ?_,
    fun h => ?_⟩
  · rw [h, h0] at hl; exact absurd hl (by decide)
  · rw [h, h1] at hl; exact absurd hl (by decide)

/-- **No exact `Path3` in `K(S²)`** between either chosen unitor and the identity `2`-cell. -/
theorem not_path3K :
    IsEmpty (NK.Path3 lamK idCellK) ∧ IsEmpty (NK.Path3 idCellK lamK) ∧
      IsEmpty (NK.Path3 rhoK idCellK) ∧ IsEmpty (NK.Path3 idCellK rhoK) :=
  ⟨ofK.not_path3_lam.1, ofK.not_path3_lam.2, ofK.not_path3_rho.1, ofK.not_path3_rho.2⟩

/-- **Comparison with section 42.** The chosen unitors of `K(S²)` and of `Sing S²` have the same
label (`-1`). (The `2`-cells themselves are not compared: the classical `3`-dimensional fillers
of `K(S²)` and `Sing S²` are chosen independently.) -/
theorem labelP_lamK_eq : ofK.labelP lamK = label lam ∧ ofK.labelP rhoK = label rho :=
  ⟨ofK.labelP_lam.trans label_lam.symm, ofK.labelP_rho.trans label_rho.symm⟩

/-! ### Constant and quotient tetrahedra in `K(S³)` -/

/-- `K(S³)`: the based-vertex subcomplex of `Sing S³` at the south pole. -/
abbrev KS3 : SSet.{0} := K (SphT 2) (SphereQuotient.south 2)

/-- The unique vertex of `K(S³)`. -/
abbrev aK3 : KS3 _⦋0⦌ := basePt (pt (T := SphT 2) (SphereQuotient.south 2))

/-- The quotient tetrahedron `sigma 2`, lifted into `K(S³)`. -/
def tetQ : KS3.PtSimplex 3 aK3 := pullPt (sigma 2)

/-- The constant tetrahedron, lifted into `K(S³)` (it is the constant pointed simplex). -/
def tetC : KS3.PtSimplex 3 aK3 := pullPt RelativeMorphism.const

lemma tetC_eq : tetC = RelativeMorphism.const := pullPt_const

/-- The two tetrahedra of `K(S³)` have the same boundary. -/
theorem tet_same_boundary : ∂Δ[3].ι ≫ tetQ.map = ∂Δ[3].ι ≫ tetC.map := by
  rw [tetQ.comm, tetC.comm]

/-- The two tetrahedra of `K(S³)` are distinct. -/
theorem tet_ne : tetQ.map ≠ tetC.map := fun h =>
  S3.tetrahedra_ne (by
    have := congrArg (· ≫ (basedSubcomplex (pt (T := SphT 2) (SphereQuotient.south 2))).ι) h
    exact this)

/-- **Inequivalent relative boundary in `K(S³)`**: the classes of the two tetrahedra in
`HomotopyClasses K(S³) 3` differ (from `S3.class_ne_one` through `homotopyClassesEquiv`). -/
theorem tet_class_ne : HomotopyClasses.mk tetQ ≠ HomotopyClasses.mk tetC := fun h => by
  have := congrArg (homotopyClassesEquiv (pt (T := SphT 2) (SphereQuotient.south 2)) 2) h
  rw [tetQ, tetC, homotopyClassesEquiv_mk_pullPt, homotopyClassesEquiv_mk_pullPt] at this
  exact S3.class_ne_one this

/-- No `4`-simplex of `K(S³)` relates the two tetrahedra, in either direction. -/
theorem tet_not_relStruct₀ :
    IsEmpty (PtSimplex.RelStruct₀ tetQ tetC) ∧ IsEmpty (PtSimplex.RelStruct₀ tetC tetQ) :=
  ⟨⟨fun ρ => tet_class_ne (Quot.sound ⟨ρ⟩)⟩, ⟨fun ρ => tet_class_ne (Quot.sound ⟨ρ⟩).symm⟩⟩

/-- The pointed boundary `(tetQ, c, c, c, c)` of `Δ[4]` has no filler in `K(S³)`. -/
theorem tet_no_filler : ¬ ∃ τ : Δ[4] ⟶ KS3, ∂Δ[4].ι ≫ τ = NaturalCoherence.sphere tetQ := by
  rw [sphere_extends_iff]
  rintro ⟨ρ⟩
  rw [← tetC_eq] at ρ
  exact tet_not_relStruct₀.1.false ρ

/-- The analogous statements for triangles in `K(S²)`: `sigK` and the constant triangle have the
same boundary, and are separated by the numerical degree (`1` versus `0`). -/
theorem tri_K :
    ∂Δ[2].ι ≫ (pullPt (sigma 1)).map = ∂Δ[2].ι ≫ (RelativeMorphism.const : KS.PtSimplex 2 aK).map ∧
      degK (HomotopyClasses.mk (pullPt (sigma 1))) = 1 ∧ degK HomotopyClasses.one = 0 := by
  refine ⟨by rw [(pullPt (sigma 1)).comm, RelativeMorphism.const.comm], degK_const_sigma.2,
    degK_const_sigma.1⟩

end BasedSphereExamples

end NaturalCoherence
