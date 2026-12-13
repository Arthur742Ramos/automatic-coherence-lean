import NaturalCoherence.HomotopyDiagonal
import NaturalCoherence.Obstruction
import NaturalCoherence.CircleCover

/-!
# Maximal Kan cores of nerves with empty-or-contractible morphism spaces

A category all of whose hom-sets are empty or a single point is a preorder; we use Mathlib's
`nerve P` of a preorder `P` (simplices are chains `p₀ ≤ ⋯ ≤ pₙ`).

* `nerve_le_of_kan` (**Kan maps see only invertible arrows**): for any Kan complex `K` and any
  simplicial map `g : K ⟶ nerve P`, every edge `e` of `K` is sent to an arrow `p ≤ q` with also
  `q ≤ p`. Proof: fill the horn `Λ[2, 0]` with faces `(d₁, d₂) = (degenerate, e)` in `K`; the new
  face `d₀` maps to an arrow `q ≤ p`.
* `vertices_equiv_of_kan`: hence all vertices of the image of a simplex of `K` are pairwise
  equivalent (`pᵢ ≤ pⱼ` for all `i, j`).
* Posets (antisymmetric): `vertices_eq_of_kan`, every simplex of `K` goes to a **constant** chain,
  and `factor_of_kan`: every `g : K ⟶ nerve P` from a Kan complex factors (uniquely, since
  `discToNerve` is a monomorphism) through `discToNerve : disc P ⟶ nerve P`, the inclusion of the
  constant chains.
* `kanComplex_disc`: the discrete simplicial set `disc T` is a Kan complex.
* `discToNerve_injective`, so the image of `discToNerve` (the constant chains) is a Kan
  subcomplex isomorphic to `disc P` and contains the image of every map from a Kan complex:
  **the maximal Kan core of the nerve of a poset is its discrete set of objects**
  (`maximal_kan_core`).
* `not_kan_realizes_lt` (**conditional CHPO contradiction**): if `a < b` in a partial order (for
  instance the order of a nontrivial CHPO), no Kan complex `K` has an edge mapped by a simplicial
  map `K ⟶ nerve P` to the arrow `a ≤ b`. So any model in which the order of a CHPO is realized
  by edges of a Kan complex through a simplicial map to its nerve forces the order to be
  discrete on the realized arrows.

This is stated for the nerve of a preorder (morphism spaces empty or a point). Simplicial
categories with contractible (not discrete) morphism spaces, and marked simplicial sets, are not
treated.
-/

open CategoryTheory Simplicial SSet

universe u

namespace NaturalCoherence

namespace PosetCore

open HomotopyDiagonal

section Preorder

variable {P : Type u} [Preorder P]

lemma nerve_δ_obj {n : ℕ} (s : (nerve P) _⦋n + 1⦌) (j : Fin (n + 2)) (k : Fin (n + 1)) :
    ((nerve P).δ j s).obj k = s.obj (j.succAbove k) := rfl

lemma nerve_σ_obj {n : ℕ} (s : (nerve P) _⦋n⦌) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ((nerve P).σ j s).obj k = s.obj (j.predAbove k) := rfl

lemma nerve_ext {n : ℕ} {s t : (nerve P) _⦋n⦌} (h : ∀ k, s.obj k = t.obj k) : s = t :=
  ComposableArrows.ext h (fun _ _ => Subsingleton.elim _ _)

lemma nerve_mono {n : ℕ} (s : (nerve P) _⦋n⦌) {a b : Fin (n + 1)} (h : a ≤ b) :
    s.obj a ≤ s.obj b :=
  (s.map (homOfLE h)).le

variable {K : SSet.{u}} [KanComplex K] (g : K ⟶ nerve P)

omit [KanComplex K] in
lemma app_δ {n : ℕ} (j : Fin (n + 2)) (s : K _⦋n + 1⦌) :
    g.app _ (K.δ j s) = (nerve P).δ j (g.app _ s) :=
  NatTrans.naturality_apply g (SimplexCategory.δ j).op s

omit [KanComplex K] in
lemma app_σ {n : ℕ} (j : Fin (n + 1)) (s : K _⦋n⦌) :
    g.app _ (K.σ j s) = (nerve P).σ j (g.app _ s) :=
  NatTrans.naturality_apply g (SimplexCategory.σ j).op s

/-- **A Kan complex only sees invertible arrows of a preorder.** -/
theorem nerve_le_of_kan (e : K _⦋1⦌) : (g.app _ e).obj 1 ≤ (g.app _ e).obj 0 := by
  let a := K.δ 1 e
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ K) := fun j _ =>
    if j = 1 then yonedaEquiv.symm (K.σ 0 a) else yonedaEquiv.symm e
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      try first | exact absurd rfl hj | exact absurd rfl hk | exact absurd hjk (by decide)
    change stdSimplex.δ 1 ≫ yonedaEquiv.symm (K.σ 0 a) = stdSimplex.δ 1 ≫ yonedaEquiv.symm e
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ K (i := 0)) a
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  have face : ∀ (j : Fin 3) (hj : j ≠ 0), K.δ j (yonedaEquiv φ) = yonedaEquiv (f j hj) := by
    intro j hj
    rw [← hφ j hj, yonedaEquiv_δ_comp]
  have h2 := congrArg (g.app _) (face 2 (by decide))
  have h1 := congrArg (g.app _) (face 1 (by decide))
  simp only [f, Equiv.apply_symm_apply, show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false]
    at h1 h2
  rw [app_δ] at h1 h2
  have v1 : (g.app _ (yonedaEquiv φ)).obj 1 = (g.app _ e).obj 1 := by
    rw [← h2]; rfl
  have v2 : (g.app _ (yonedaEquiv φ)).obj 2 = (g.app _ e).obj 0 := by
    have := congrArg (fun s : (nerve P) _⦋1⦌ => s.obj 1) h1
    simp only [nerve_δ_obj] at this
    rw [show (1 : Fin 3).succAbove 1 = 2 from rfl] at this
    rw [this, app_σ, nerve_σ_obj, app_δ, nerve_δ_obj]
    rfl
  rw [← v1, ← v2]
  exact nerve_mono _ (by decide)

/-- **All vertices of the image of a simplex of a Kan complex are pairwise equivalent.** -/
theorem vertices_equiv_of_kan {n : ℕ} (s : K _⦋n⦌) (a b : Fin (n + 1)) :
    (g.app _ s).obj a ≤ (g.app _ s).obj b := by
  rcases le_total a b with h | h
  · exact nerve_mono _ h
  · let e : K _⦋1⦌ := K.map (SimplexCategory.mkOfLe b a h).op s
    have := nerve_le_of_kan g e
    have he : g.app _ e = (nerve P).map (SimplexCategory.mkOfLe b a h).op (g.app _ s) :=
      NatTrans.naturality_apply g (SimplexCategory.mkOfLe b a h).op s
    rw [he] at this
    exact this

end Preorder

section Poset

variable {P : Type u} [PartialOrder P] {K : SSet.{u}} [KanComplex K] (g : K ⟶ nerve P)

/-- For a poset, the image of every simplex of a Kan complex is a **constant** chain. -/
theorem vertices_eq_of_kan {n : ℕ} (s : K _⦋n⦌) (a b : Fin (n + 1)) :
    (g.app _ s).obj a = (g.app _ s).obj b :=
  le_antisymm (vertices_equiv_of_kan g s a b) (vertices_equiv_of_kan g s b a)

/-- **Conditional CHPO contradiction.** If `a < b`, no edge of a Kan complex is sent to the arrow
`a ≤ b` by a simplicial map into the nerve. -/
theorem not_kan_realizes_lt {a b : P} (hab : a < b) (e : K _⦋1⦌)
    (he0 : (g.app _ e).obj 0 = a) (he1 : (g.app _ e).obj 1 = b) : False := by
  have := vertices_eq_of_kan g e 0 1
  rw [he0, he1] at this
  exact hab.ne this

/-- The constant chains: the inclusion of the discrete simplicial set on `P`. -/
def discToNerve (P : Type u) [PartialOrder P] : disc P ⟶ nerve P where
  app m := ↾fun (p : P) => ((Functor.const (Fin (m.unop.len + 1))).obj p : (nerve P).obj m)
  naturality _ _ _ := by
    rfl

lemma discToNerve_obj {m : SimplexCategoryᵒᵖ} (p : (disc P).obj m) (k) :
    ((discToNerve P).app m p).obj k = p := rfl

/-- `discToNerve` is injective in every degree (a monomorphism). -/
theorem discToNerve_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((discToNerve P).app m) := fun p q h => by
  have := congrArg (fun s : (nerve P).obj m => s.obj 0) h
  exact this

/-- **Every map from a Kan complex to the nerve of a poset factors through the constant chains.** -/
theorem factor_of_kan : ∃ h : K ⟶ disc P, h ≫ discToNerve P = g := by
  refine ⟨{ app := fun m => ↾fun s => (g.app m s).obj 0, naturality := ?_ }, ?_⟩
  · intro m m' f
    ext s
    change (g.app m' (K.map f s)).obj 0 = (g.app m s).obj 0
    rw [NatTrans.naturality_apply]
    induction m using Opposite.rec with | op m =>
    induction m' using Opposite.rec with | op m' =>
    exact vertices_eq_of_kan g s _ _
  · ext m s
    induction m using Opposite.rec with | op m =>
    exact vertices_eq_of_kan g (n := m.len) s 0 _

end Poset

/-! ### The discrete simplicial set is Kan -/

lemma disc_δ {T : Type u} {n : ℕ} (j : Fin (n + 2)) (t : (disc T) _⦋n + 1⦌) :
    (disc T).δ j t = (t : T) := rfl

/-- **`disc T` is a Kan complex.** -/
instance kanComplex_disc (T : Type u) : KanComplex (disc T) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := by
    by_cases h : i = 0
    · exact ⟨Fin.last _, by rw [h]; exact (Fin.last_pos).ne'⟩
    · exact ⟨0, Ne.symm h⟩
  let t : T := SSet.yonedaEquiv (f j₀ hj₀)
  have hall : ∀ (j : Fin (n + 2)) (hj : j ≠ i), (SSet.yonedaEquiv (f j hj) : T) = t := by
    intro j hj
    cases n with
    | zero =>
      have : j = j₀ := by
        rw [Fin.ne_iff_vne] at hj hj₀
        ext; omega
      subst this; rfl
    | succ n =>
      rcases lt_trichotomy j j₀ with h | h | h
      · have := (horn.isCompatible_iff f).1 hf j j₀ hj hj₀ h
        have := congrArg SSet.yonedaEquiv this
        rwa [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at this
      · subst h; rfl
      · have := (horn.isCompatible_iff f).1 hf j₀ j hj₀ hj h
        have := congrArg SSet.yonedaEquiv this
        rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at this
        exact this.symm
  let t' : (disc T) _⦋n + 1⦌ := t
  refine ⟨SSet.yonedaEquiv.symm t', fun j hj => ?_⟩
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, hall j hj]
  rfl

/-- **The maximal Kan core of the nerve of a poset.** The constant chains form a Kan complex
(`disc P`, embedded by the monomorphism `discToNerve`), and every simplicial map from a Kan
complex to `nerve P` factors through it. -/
theorem maximal_kan_core (P : Type u) [PartialOrder P] :
    KanComplex (disc P) ∧ (∀ m, Function.Injective ((discToNerve P).app m)) ∧
      ∀ (K : SSet.{u}) [KanComplex K] (g : K ⟶ nerve P), ∃ h : K ⟶ disc P, h ≫ discToNerve P = g :=
  ⟨kanComplex_disc P, discToNerve_injective, fun _ _ g => factor_of_kan g⟩

end PosetCore

end NaturalCoherence
