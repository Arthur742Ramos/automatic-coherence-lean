import NaturalCoherence.Examples
import NaturalCoherence.BoundaryDesc
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# Fixed-dimension obstruction: spheres in Kan complexes and homotopy classes

Everything in this file is about a single dimension `n` at a time.

## Spheres in a Kan complex

* `FreelyNull b`: a map `b : B ⟶ Z` is *freely null* if its vertex of the mapping space
  `Fun(B, Z)` lies in the connected component of a constant map. For `B = ∂Δ[n]` this is the
  combinatorial form of "the `(n-1)`-sphere represented by `b` is freely null-homotopic"
  (free homotopy classes of maps `∂Δ[n] ⟶ Z` are `π₀ Fun(∂Δ[n], Z)`). Geometric realization is
  not used, and no comparison with topological spheres in `|Z|` is formalized.
* `homotopy_extension`: homotopy extension along a monomorphism into a Kan complex.
* `extends_iff_freelyNull`: in a Kan complex, `b : ∂Δ[n] ⟶ Z` extends to `Δ[n]` iff `b` is freely
  null.

## Homotopy classes of pointed simplices

Mathlib (at the pinned revision) provides `PtSimplex n x` (maps `Δ[n] ⟶ Z` constant at `x` on
`∂Δ[n]`) and the relations `PtSimplex.RelStruct`, but does not yet define homotopy groups.

* `HomotopyClasses Z n x`: the quotient of `Z.PtSimplex n x` by the equivalence relation generated
  by `PtSimplex.RelStruct₀`. This is the underlying pointed set of `πₙ(Z, x)`; the group structure
  is not formalized here.
* `RelStruct₀.trans_const`, `RelStruct₀.const_of_const`: the two Kan-complex horn-filling steps
  that make "related to the constant simplex" stable under `PtSimplex.RelStruct₀` in both
  directions.
* `subsingleton_homotopyClasses_iff`: `HomotopyClasses Z n x` is trivial iff every pointed
  `n`-simplex is `PtSimplex.RelStruct₀`-related to the constant one.

## The per-dimension criterion

* `extends_iff_pointed`: every `b : ∂Δ[n + 1] ⟶ Z` is freely homotopic to a *pointed* sphere
  `sphere f` (all faces but the `0`-th constant at some vertex `y`, the `0`-th face a pointed
  simplex `f : Z.PtSimplex n y`), and `b` extends iff `f` is related to the constant simplex.
* `forall_extends_iff_subsingleton`: every `b : ∂Δ[n + 1] ⟶ Z` extends to `Δ[n + 1]` iff
  `HomotopyClasses Z n x` is trivial for **every** vertex `x`.
* `extends_one_iff`: `b : ∂Δ[1] ⟶ Z` extends iff its two endpoints lie in one component
  (`nonempty_edge_of_π₀_eq`: in a Kan complex such vertices are joined by an edge).
* `extends_zero_iff`: `∂Δ[0] ⟶ Z` extends iff `Z` has a vertex.
* `subsingleton_homotopyClasses_of_π₀_eq`: triviality of `HomotopyClasses Z n x` only depends on
  the component of `x`.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra

open modelCategoryQuillen

universe u

namespace NaturalCoherence

/-! ### Constant maps and free nullity -/

section FreelyNull

variable {Z : SSet.{u}}

lemma toPt_comp {B : SSet.{u}} (g : Δ[0] ⟶ Z) : toPt B ≫ g = const (yonedaEquiv g) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply g, yonedaEquiv_symm_zero, comp_const]

/-- A map `b : B ⟶ Z` is *freely null* if its vertex of `Fun(B, Z)` lies in the connected
component of a constant map. -/
def FreelyNull {B : SSet.{u}} (b : B ⟶ Z) : Prop :=
  ∃ z : Z _⦋0⦌, π₀.mk (vtx b) = π₀.mk (vtx (const z : B ⟶ Z))

lemma FreelyNull.of_π₀_eq {B : SSet.{u}} {b b' : B ⟶ Z} (h : π₀.mk (vtx b) = π₀.mk (vtx b'))
    (hb : FreelyNull b) : FreelyNull b' := by
  obtain ⟨z, hz⟩ := hb
  exact ⟨z, h.symm.trans hz⟩

lemma FreelyNull.precomp {B B' : SSet.{u}} (i : B' ⟶ B) {b : B ⟶ Z} (hb : FreelyNull b) :
    FreelyNull (i ≫ b) := by
  obtain ⟨z, hz⟩ := hb
  refine ⟨z, ?_⟩
  have := congrArg (mapπ₀ ((MonoidalClosed.pre i).app Z)) hz
  simpa only [mapπ₀_mk, pre_app_vtx, comp_const] using this

lemma FreelyNull.comp {B Z' : SSet.{u}} {b : B ⟶ Z} (hb : FreelyNull b) (g : Z ⟶ Z') :
    FreelyNull (b ≫ g) := by
  obtain ⟨z, hz⟩ := hb
  refine ⟨g.app _ z, ?_⟩
  have := congrArg (mapπ₀ ((ihom B).map g)) hz
  simpa only [mapπ₀_mk, ihom_map_vtx, const_comp] using this

/-- Every map out of a standard simplex is freely null (`Δ[n]` contracts onto its last vertex). -/
lemma freelyNull_stdSimplex {n : ℕ} (σ : Δ[n] ⟶ Z) : FreelyNull σ := by
  have h : FreelyNull (𝟙 (Δ[n] : SSet.{u})) := by
    refine ⟨yonedaEquiv (StdSimplexContraction.last n), ?_⟩
    rw [← toPt_comp]
    exact π₀.sound (edge_of_homotopy (StdSimplexContraction.homotopy n)
      (StdSimplexContraction.homotopy_zero n) (StdSimplexContraction.homotopy_one n))
  simpa using h.comp σ

/-- **Homotopy extension.** Along a monomorphism `i : A ⟶ B` into a Kan complex `Z`, if the
restriction of `f : B ⟶ Z` is in the component of `c : A ⟶ Z` in `Fun(A, Z)`, then `f` is in the
component of some `f'` with `i ≫ f' = c`. -/
lemma homotopy_extension [KanComplex Z] {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (f : B ⟶ Z)
    (c : A ⟶ Z) (h : π₀.mk (vtx (i ≫ f)) = π₀.mk (vtx c)) :
    ∃ f' : B ⟶ Z, i ≫ f' = c ∧ π₀.mk (vtx f') = π₀.mk (vtx f) := by
  obtain ⟨v, hv, hv'⟩ := exists_lift_of_π₀_eq ((MonoidalClosed.pre i).app Z) (vtx f)
    (b := vtx c) (by rw [pre_app_vtx]; exact h.symm)
  exact ⟨ev v, by rw [← ev_pre_app, hv, ev_vtx], by rw [vtx_ev]; exact hv'⟩

/-- A freely null map extends along any monomorphism into a Kan complex. -/
lemma FreelyNull.exists_extension [KanComplex Z] {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {b : A ⟶ Z} (hb : FreelyNull b) : ∃ σ : B ⟶ Z, i ≫ σ = b := by
  obtain ⟨z, hz⟩ := hb
  obtain ⟨σ, hσ, -⟩ := homotopy_extension i (const z) b (by rw [comp_const]; exact hz.symm)
  exact ⟨σ, hσ⟩

/-- **Free nullity criterion.** In a Kan complex, a map `b : ∂Δ[n] ⟶ Z` extends along
`∂Δ[n] ⟶ Δ[n]` iff it is freely null. -/
theorem extends_iff_freelyNull [KanComplex Z] {n : ℕ} (b : (∂Δ[n] : SSet.{u}) ⟶ Z) :
    (∃ σ : Δ[n] ⟶ Z, ∂Δ[n].ι ≫ σ = b) ↔ FreelyNull b := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact (freelyNull_stdSimplex σ).precomp _
  · exact fun hb => hb.exists_extension _

end FreelyNull

/-! ### Homotopy classes of pointed simplices -/

section HomotopyClasses

variable {Z : SSet.{u}} {n : ℕ} {x : Z _⦋0⦌}

open PtSimplex

/-- The homotopy classes of pointed `n`-simplices of `Z` at `x`: the quotient of `Z.PtSimplex n x`
by the equivalence relation generated by `PtSimplex.RelStruct₀`. This is the underlying pointed set of the
`n`-th homotopy group `πₙ(Z, x)` (for `n = 0`, of `π₀`), built on Mathlib's `PtSimplex`
infrastructure; the group structure is not formalized here. -/
def HomotopyClasses (Z : SSet.{u}) (n : ℕ) (x : Z _⦋0⦌) : Type u :=
  Quot (fun f g : Z.PtSimplex n x => Nonempty (RelStruct₀ f g))

/-- The class of a pointed simplex. -/
def HomotopyClasses.mk (f : Z.PtSimplex n x) : HomotopyClasses Z n x := Quot.mk _ f

/-- The base point: the class of the constant simplex. -/
def HomotopyClasses.one : HomotopyClasses Z n x := HomotopyClasses.mk RelativeMorphism.const

lemma fin_two_eq (n : ℕ) : (2 : Fin (n + 3)) = (1 : Fin (n + 2)).succ := by
  ext; simp

lemma fin_val_two (n : ℕ) : (2 : Fin (n + 3)).val = 2 := by
  simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]

lemma fin_two_ne_one (n : ℕ) : (2 : Fin (n + 3)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [fin_val_two] at this
  simp at this

/-- If `f ∼ g` and `g ∼ *` then `f ∼ *` (filling a horn `Λ[n + 2, 1]`). -/
lemma RelStruct₀.trans_const [KanComplex Z] {f g : Z.PtSimplex n x} (ρ : RelStruct₀ f g)
    (τ : RelStruct₀ g RelativeMorphism.const) : Nonempty (RelStruct₀ f RelativeMorphism.const) := by
  let F : ∀ (j : Fin (n + 3)) (_ : j ≠ 1), (Δ[n + 1] : SSet.{u}) ⟶ Z := fun j _ =>
    if j.val = 0 then ρ.map else if j.val = 2 then τ.map else const x
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hj' : j.val ≠ 1 := fun h => hj (Fin.ext h)
    have hk' : k.val ≠ 1 := fun h => hk (Fin.ext h)
    have hjk' : j.val < k.val := hjk
    simp only [F]
    by_cases h0 : j.val = 0
    · have hk0 : k.val ≠ 0 := by omega
      rw [ite_eq_left h0, ite_eq_right hk0]
      by_cases h2 : k.val = 2
      · rw [ite_eq_left h2]
        have e1 : k.pred (Fin.ne_zero_of_lt hjk) = (0 : Fin (n + 1)).succ := by
          ext; simp [h2]
        have e2 : j.castPred (Fin.ne_last_of_lt hjk) = (0 : Fin (n + 1)).castSucc := by
          ext; simp [h0]
        rw [e1, e2, ρ.δ_succ_map, τ.δ_castSucc_map]
      · rw [ite_eq_right h2, comp_const, ρ.δ_map_of_gt]
        rw [Fin.lt_def]; simp; omega
    · rw [ite_eq_right h0]
      have hk0 : k.val ≠ 0 := by omega
      rw [ite_eq_right hk0]
      by_cases h2 : j.val = 2
      · have hk2 : k.val ≠ 2 := by omega
        rw [ite_eq_left h2, ite_eq_right hk2, comp_const, τ.δ_map_of_gt]
        rw [Fin.lt_def]; simp; omega
      · have hk2 : k.val ≠ 2 := by omega
        rw [ite_eq_right h2, ite_eq_right hk2, comp_const, comp_const]
  have hw : ∀ j hj, stdSimplex.δ j ≫ hF.liftOfKanComplex = F j hj :=
    fun j hj => hF.δ_liftOfKanComplex j hj
  set w := hF.liftOfKanComplex
  have h₀ : stdSimplex.δ (0 : Fin (n + 2)) ≫ stdSimplex.δ 1 ≫ w = f.map := by
    have := stdSimplex.δ_comp_δ (n := n) (i := 0) (j := 0) le_rfl
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at this
    rw [← Category.assoc, this, Category.assoc, hw 0 (by simp)]
    simp only [F, Fin.val_zero, ite_eq_left]
    exact ρ.δ_castSucc_map
  have h₁ : stdSimplex.δ (1 : Fin (n + 2)) ≫ stdSimplex.δ 1 ≫ w = const x := by
    have := stdSimplex.δ_comp_δ_self (n := n) (i := 1)
    have e : (Fin.castSucc (1 : Fin (n + 2))) = 1 := by ext; simp
    rw [e, ← fin_two_eq] at this
    rw [← Category.assoc, this, Category.assoc, hw 2 (fin_two_ne_one n)]
    dsimp only [F]
    rw [fin_val_two, ite_eq_right (by decide), ite_eq_left rfl]
    exact τ.δ_succ_map
  have h₂ : ∀ j : Fin (n + 2), (0 : Fin (n + 1)).succ < j →
      stdSimplex.δ j ≫ stdSimplex.δ 1 ≫ w = const x := by
    intro j hj
    have hj' : 1 < j.val := by simpa [Fin.lt_def] using hj
    have := stdSimplex.δ_comp_δ (n := n) (i := 1) (j := j) (by rw [Fin.le_def]; simp; omega)
    have e : (Fin.castSucc (1 : Fin (n + 2))) = 1 := by ext; simp
    rw [e] at this
    rw [← Category.assoc, ← this, Category.assoc, hw j.succ (fun h => by
      rw [← Fin.succ_zero_eq_one] at h
      have := Fin.succ_injective _ h
      subst this; simp at hj')]
    have h0 : (j.succ).val ≠ 0 := by simp
    have h2 : (j.succ).val ≠ 2 := by rw [Fin.val_succ]; omega
    dsimp only [F]
    rw [ite_eq_right h0, ite_eq_right h2, comp_const]
  exact ⟨{
    map := stdSimplex.δ 1 ≫ w
    δ_castSucc_map := h₀
    δ_succ_map := h₁
    δ_map_of_lt := fun j hj => absurd hj (by simp)
    δ_map_of_gt := h₂ }⟩

/-- If `f ∼ g` and `f ∼ *` then `g ∼ *` (filling a horn `Λ[n + 2, 2]`). -/
lemma RelStruct₀.const_of_const [KanComplex Z] {f g : Z.PtSimplex n x} (ρ : RelStruct₀ f g)
    (σ : RelStruct₀ f RelativeMorphism.const) : Nonempty (RelStruct₀ g RelativeMorphism.const) := by
  let F : ∀ (j : Fin (n + 3)) (_ : j ≠ 2), (Δ[n + 1] : SSet.{u}) ⟶ Z := fun j _ =>
    if j.val = 0 then ρ.map else if j.val = 1 then σ.map else const x
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hj' : j.val ≠ 2 := fun h => hj (Fin.ext (by rw [h, fin_val_two]))
    have hk' : k.val ≠ 2 := fun h => hk (Fin.ext (by rw [h, fin_val_two]))
    have hjk' : j.val < k.val := hjk
    dsimp only [F]
    by_cases h0 : j.val = 0
    · have hk0 : k.val ≠ 0 := by omega
      rw [ite_eq_left h0, ite_eq_right hk0]
      by_cases h1 : k.val = 1
      · rw [ite_eq_left h1]
        have e1 : k.pred (Fin.ne_zero_of_lt hjk) = (0 : Fin (n + 1)).castSucc := by
          ext; simp [h1]
        have e2 : j.castPred (Fin.ne_last_of_lt hjk) = (0 : Fin (n + 1)).castSucc := by
          ext; simp [h0]
        rw [e1, e2, ρ.δ_castSucc_map, σ.δ_castSucc_map]
      · rw [ite_eq_right h1, comp_const, ρ.δ_map_of_gt]
        rw [Fin.lt_def]; simp; omega
    · rw [ite_eq_right h0]
      have hk0 : k.val ≠ 0 := by omega
      rw [ite_eq_right hk0]
      by_cases h1 : j.val = 1
      · have hk1 : k.val ≠ 1 := by omega
        rw [ite_eq_left h1, ite_eq_right hk1, comp_const, σ.δ_map_of_gt]
        rw [Fin.lt_def]; simp; omega
      · have hk1 : k.val ≠ 1 := by omega
        rw [ite_eq_right h1, ite_eq_right hk1, comp_const, comp_const]
  have hw : ∀ j hj, stdSimplex.δ j ≫ hF.liftOfKanComplex = F j hj :=
    fun j hj => hF.δ_liftOfKanComplex j hj
  set w := hF.liftOfKanComplex
  have h₀ : stdSimplex.δ (0 : Fin (n + 2)) ≫ stdSimplex.δ 2 ≫ w = g.map := by
    have := stdSimplex.δ_comp_δ (n := n) (i := 0) (j := 1) (by simp)
    rw [← fin_two_eq, Fin.castSucc_zero] at this
    rw [← Category.assoc, this, Category.assoc, hw 0 (fun h => by
      have := congrArg Fin.val h; rw [fin_val_two] at this; simp at this)]
    dsimp only [F]
    rw [ite_eq_left (by simp)]
    exact ρ.δ_succ_map
  have h₁ : stdSimplex.δ (1 : Fin (n + 2)) ≫ stdSimplex.δ 2 ≫ w = const x := by
    have := stdSimplex.δ_comp_δ_self (n := n) (i := 1)
    have e : (Fin.castSucc (1 : Fin (n + 2))) = 1 := by ext; simp
    rw [e, ← fin_two_eq] at this
    rw [← Category.assoc, ← this, Category.assoc, hw 1 (fin_two_ne_one n).symm]
    dsimp only [F]
    rw [ite_eq_right (by simp), ite_eq_left (by simp)]
    exact σ.δ_succ_map
  have h₂ : ∀ j : Fin (n + 2), (0 : Fin (n + 1)).succ < j →
      stdSimplex.δ j ≫ stdSimplex.δ 2 ≫ w = const x := by
    intro j hj
    have hj' : 1 < j.val := by simpa [Fin.lt_def] using hj
    have := stdSimplex.δ_comp_δ (n := n) (i := ⟨2, by omega⟩) (j := j)
      (by rw [Fin.le_def]; simp; omega)
    have e : (Fin.castSucc (⟨2, by omega⟩ : Fin (n + 2))) = 2 := by
      ext; simp [Nat.mod_eq_of_lt (show 2 < n + 2 + 1 by omega)]
    rw [e] at this
    have hj2 : j.succ ≠ 2 := fun h => by
      have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (show 2 < n + 2 + 1 by omega)] at this
      omega
    rw [← Category.assoc, ← this, Category.assoc, hw j.succ hj2]
    have h0 : (j.succ).val ≠ 0 := by simp
    have h1 : (j.succ).val ≠ 1 := by rw [Fin.val_succ]; omega
    dsimp only [F]
    rw [ite_eq_right h0, ite_eq_right h1, comp_const]
  exact ⟨{
    map := stdSimplex.δ 2 ≫ w
    δ_castSucc_map := h₀
    δ_succ_map := h₁
    δ_map_of_lt := fun j hj => absurd hj (by simp)
    δ_map_of_gt := h₂ }⟩

/-- Being related to the constant simplex is invariant under the equivalence relation generated
by `PtSimplex.RelStruct₀`. -/
lemma relStruct₀_const_iff_of_eqvGen [KanComplex Z] {f g : Z.PtSimplex n x}
    (h : Relation.EqvGen (fun f g : Z.PtSimplex n x => Nonempty (RelStruct₀ f g)) f g) :
    Nonempty (RelStruct₀ f RelativeMorphism.const) ↔
      Nonempty (RelStruct₀ g RelativeMorphism.const) := by
  induction h with
  | rel f g hfg =>
    obtain ⟨ρ⟩ := hfg
    exact ⟨fun ⟨σ⟩ => RelStruct₀.const_of_const ρ σ, fun ⟨τ⟩ => RelStruct₀.trans_const ρ τ⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Triviality of homotopy classes.** In a Kan complex, `HomotopyClasses Z n x` is trivial iff
every pointed `n`-simplex at `x` is `PtSimplex.RelStruct₀`-related to the constant simplex. -/
theorem subsingleton_homotopyClasses_iff [KanComplex Z] :
    Subsingleton (HomotopyClasses Z n x) ↔
      ∀ f : Z.PtSimplex n x, Nonempty (RelStruct₀ f RelativeMorphism.const) := by
  constructor
  · intro h f
    have := Quot.eqvGen_exact (Subsingleton.elim (HomotopyClasses.mk f)
      (HomotopyClasses.one : HomotopyClasses Z n x))
    exact (relStruct₀_const_iff_of_eqvGen this).2 ⟨RelStruct.refl _ _⟩
  · intro h
    constructor
    intro a b
    induction a using Quot.ind with | mk f =>
    induction b using Quot.ind with | mk g =>
    exact (Quot.sound (h f)).trans (Quot.sound (h g)).symm

end HomotopyClasses

/-! ### Edges in a Kan complex -/

section Edges

variable {Z : SSet.{u}}

lemma equiv₀_const (x : Z _⦋0⦌) :
    PtSimplex.equiv₀ x (RelativeMorphism.const : Z.PtSimplex 0 x) = x := by
  simp [yonedaEquiv_const]

variable [KanComplex Z]

/-- Edges compose in a Kan complex (up to existence). -/
lemma edge_trans {a b c : Z _⦋0⦌} (e₁ : Z.Edge a b) (e₂ : Z.Edge b c) : Nonempty (Z.Edge a c) := by
  let F := (PtSimplex.equiv₀ a).symm
  have ρ : PtSimplex.RelStruct₀ (F c) (F b) :=
    PtSimplex.RelStruct₀.equiv₀.symm (Edge.ofEq e₂ (by simp [F]) (by simp [F]))
  have τ : PtSimplex.RelStruct₀ (F b) RelativeMorphism.const :=
    PtSimplex.RelStruct₀.equiv₀.symm (Edge.ofEq e₁ (equiv₀_const a).symm (by simp [F]))
  obtain ⟨σ⟩ := RelStruct₀.trans_const ρ τ
  exact ⟨Edge.ofEq (PtSimplex.RelStruct₀.equiv₀ σ) (equiv₀_const a) (by simp [F])⟩

/-- Edges reverse in a Kan complex (up to existence). -/
lemma edge_symm {a b : Z _⦋0⦌} (e : Z.Edge a b) : Nonempty (Z.Edge b a) := by
  let F := (PtSimplex.equiv₀ b).symm
  have ρ : PtSimplex.RelStruct₀ (F b) (F a) :=
    PtSimplex.RelStruct₀.equiv₀.symm (Edge.ofEq e (by simp [F]) (by simp [F]))
  have σ : PtSimplex.RelStruct₀ (F b) RelativeMorphism.const :=
    PtSimplex.RelStruct₀.equiv₀.symm (Edge.ofEq (Edge.id b) (equiv₀_const b).symm (by simp [F]))
  obtain ⟨τ⟩ := RelStruct₀.const_of_const ρ σ
  exact ⟨Edge.ofEq (PtSimplex.RelStruct₀.equiv₀ τ) (equiv₀_const b) (by simp [F])⟩

/-- In a Kan complex, two vertices in the same connected component are joined by an edge. -/
lemma nonempty_edge_of_π₀_eq {a b : Z _⦋0⦌} (h : π₀.mk a = π₀.mk b) : Nonempty (Z.Edge a b) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y hxy => exact hxy
  | refl => exact ⟨Edge.id _⟩
  | symm _ _ _ ih => exact edge_symm ih.some
  | trans _ _ _ _ _ ih₁ ih₂ => exact edge_trans ih₁.some ih₂.some

end Edges

/-! ### Pointed spheres and the per-dimension criterion -/

section Spheres

variable {Z : SSet.{u}} {n : ℕ}

/-- The faces of the pointed sphere of `f`: the `0`-th face is `f`, the others are constant. -/
noncomputable def sphereFaces {x : Z _⦋0⦌} (f : Z.PtSimplex n x) :
    Fin (n + 2) → ((Δ[n] : SSet.{u}) ⟶ Z) :=
  fun j => if j = 0 then f.map else const x

lemma isCompatible_sphereFaces {x : Z _⦋0⦌} (f : Z.PtSimplex n x) :
    boundary.IsCompatible (sphereFaces f) := by
  obtain _ | n := n
  · trivial
  · intro j k hjk
    have hk : k ≠ 0 := Fin.ne_zero_of_lt hjk
    simp only [sphereFaces, ite_eq_right hk, comp_const]
    split_ifs
    · exact PtSimplex.δ_map f _
    · exact comp_const _ _

/-- The **pointed sphere** of `f : Z.PtSimplex n x`: the map `∂Δ[n + 1] ⟶ Z` whose `0`-th face is
`f` and whose other faces are constant at `x`. -/
noncomputable def sphere {x : Z _⦋0⦌} (f : Z.PtSimplex n x) : (∂Δ[n + 1] : SSet.{u}) ⟶ Z :=
  (isCompatible_sphereFaces f).desc

lemma ι_sphere_zero {x : Z _⦋0⦌} (f : Z.PtSimplex n x) :
    SSet.boundary.ι 0 ≫ sphere f = f.map := by
  simp [sphere, sphereFaces]

lemma ι_sphere_of_ne {x : Z _⦋0⦌} (f : Z.PtSimplex n x) (j : Fin (n + 2)) (hj : j ≠ 0) :
    SSet.boundary.ι j ≫ sphere f = const x := by
  simp [sphere, sphereFaces, hj]

/-- The pointed sphere of `f` extends to `Δ[n + 1]` iff `f` is related to the constant simplex. -/
theorem sphere_extends_iff {x : Z _⦋0⦌} (f : Z.PtSimplex n x) :
    (∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = sphere f) ↔
      Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hface : ∀ j, stdSimplex.δ j ≫ σ = SSet.boundary.ι j ≫ sphere f := fun j => by
      rw [← hσ, ← Category.assoc, SSet.boundary.ι_ι]
    exact ⟨{
      map := σ
      δ_castSucc_map := by rw [hface, Fin.castSucc_zero]; exact ι_sphere_zero f
      δ_succ_map := by rw [hface, ι_sphere_of_ne _ _ (Fin.succ_ne_zero _)]; rfl
      δ_map_of_lt := fun j hj => absurd hj (by simp)
      δ_map_of_gt := fun j hj => by
        rw [hface, ι_sphere_of_ne _ _ (Fin.ne_zero_of_lt hj)] }⟩
  · rintro ⟨ρ⟩
    refine ⟨ρ.map, SSet.boundary.hom_ext fun j => ?_⟩
    rw [← Category.assoc, SSet.boundary.ι_ι]
    by_cases h0 : j = 0
    · subst h0
      rw [ι_sphere_zero]
      exact ρ.δ_castSucc_map
    · rw [ι_sphere_of_ne _ _ h0]
      by_cases h1 : j = (0 : Fin (n + 1)).succ
      · subst h1
        exact ρ.δ_succ_map
      · refine ρ.δ_map_of_gt j ?_
        rw [Fin.lt_def]
        have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
        simp
        omega

lemma horn_le_boundary (i : Fin (n + 2)) :
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 1] := by
  rw [horn_eq_iSup, boundary_eq_iSup]
  exact iSup_le fun j => le_iSup (fun k : Fin (n + 2) => stdSimplex.face {k}ᶜ) j.1

/-- The inclusion of a horn into the boundary. -/
noncomputable abbrev hornToBoundary (i : Fin (n + 2)) : (Λ[n + 1, i] : SSet.{u}) ⟶ ∂Δ[n + 1] :=
  Subcomplex.homOfLE (horn_le_boundary i)

@[reassoc]
lemma horn_ι_hornToBoundary (i j : Fin (n + 2)) (hj : j ≠ i) :
    horn.ι i j hj ≫ hornToBoundary.{u} i = SSet.boundary.ι j := by
  rw [← cancel_mono (∂Δ[n + 1]).ι, Category.assoc, Subcomplex.homOfLE_ι, horn.ι_ι,
    SSet.boundary.ι_ι]

/-- Constant maps at vertices joined by an edge are joined by an edge in `Fun(B, Z)`. -/
lemma π₀_vtx_const_eq_of_edge {B : SSet.{u}} {a b : Z _⦋0⦌} (e : Z.Edge a b) :
    π₀.mk (vtx (const a : B ⟶ Z)) = π₀.mk (vtx (const b : B ⟶ Z)) := by
  refine π₀.sound (edge_of_homotopy (snd B Δ[1] ≫ yonedaEquiv.symm e.edge) ?_ ?_)
  · rw [← Category.assoc, whiskerLeft_snd, Category.assoc, Edge.δ_one_yonedaEquiv_symm,
      yonedaEquiv_symm_zero, comp_const, comp_const]
  · rw [← Category.assoc, whiskerLeft_snd, Category.assoc, Edge.δ_zero_yonedaEquiv_symm,
      yonedaEquiv_symm_zero, comp_const, comp_const]

/-- In a Kan complex, constant maps at vertices of one component lie in one component of
`Fun(B, Z)`. -/
lemma π₀_vtx_const_eq [KanComplex Z] {B : SSet.{u}} {a b : Z _⦋0⦌} (h : π₀.mk a = π₀.mk b) :
    π₀.mk (vtx (const a : B ⟶ Z)) = π₀.mk (vtx (const b : B ⟶ Z)) :=
  π₀_vtx_const_eq_of_edge (nonempty_edge_of_π₀_eq h).some

/-- If the restriction of `b : ∂Δ[n + 1] ⟶ Z` to the horn `Λ[n + 1, 0]` is in the component of
the constant map at `y`, then `b` is freely homotopic to the pointed sphere of some
`f : Z.PtSimplex n y`, and `b` extends iff `f` is related to the constant simplex. -/
lemma exists_pointed_of_horn [KanComplex Z] (b : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (y : Z _⦋0⦌)
    (hy : π₀.mk (vtx (hornToBoundary 0 ≫ b)) = π₀.mk (vtx (const y))) :
    ∃ f : Z.PtSimplex n y, π₀.mk (vtx (sphere f)) = π₀.mk (vtx b) ∧
      ((∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = b) ↔
        Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const)) := by
  obtain ⟨b', hb', hbb'⟩ := homotopy_extension (hornToBoundary 0) b (const y) hy
  have hf : ∂Δ[n].ι ≫ (SSet.boundary.ι 0 ≫ b') = const y := by
    obtain _ | m := n
    · exact SSet.boundary.hom_ext₀
    · refine SSet.boundary.hom_ext fun i => ?_
      rw [← Category.assoc, SSet.boundary.ι_ι, comp_const]
      have e : stdSimplex.δ i ≫ SSet.boundary.ι (0 : Fin (m + 3)) =
          stdSimplex.δ 0 ≫ SSet.boundary.ι i.succ := by
        rw [← cancel_mono (∂Δ[m + 2]).ι, Category.assoc, Category.assoc, SSet.boundary.ι_ι,
          SSet.boundary.ι_ι]
        exact (stdSimplex.δ_comp_δ (Fin.zero_le _)).symm
      rw [← Category.assoc, e, Category.assoc,
        ← horn_ι_hornToBoundary 0 i.succ (Fin.succ_ne_zero _), Category.assoc, hb', comp_const,
        comp_const]
  let f : Z.PtSimplex n y := { map := SSet.boundary.ι 0 ≫ b', comm := by rw [hf]; rfl }
  have hsph : sphere f = b' := SSet.boundary.hom_ext fun j => by
    by_cases h0 : j = 0
    · subst h0
      rw [ι_sphere_zero]
    · rw [ι_sphere_of_ne _ _ h0, ← horn_ι_hornToBoundary 0 j h0, Category.assoc, hb',
        comp_const]
  refine ⟨f, by rw [hsph, hbb'], ?_⟩
  rw [← sphere_extends_iff, extends_iff_freelyNull, extends_iff_freelyNull, hsph]
  exact ⟨fun h => h.of_π₀_eq hbb'.symm, fun h => h.of_π₀_eq hbb'⟩

/-- **Reduction to pointed spheres.** In a Kan complex, every `b : ∂Δ[n + 1] ⟶ Z` lies in the
same component of `Fun(∂Δ[n + 1], Z)` as the pointed sphere of some `f : Z.PtSimplex n y`, and `b`
extends to `Δ[n + 1]` iff `f` is related to the constant simplex. -/
theorem extends_iff_pointed [KanComplex Z] (b : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) :
    ∃ (y : Z _⦋0⦌) (f : Z.PtSimplex n y), π₀.mk (vtx (sphere f)) = π₀.mk (vtx b) ∧
      ((∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = b) ↔
        Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const)) := by
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (hornToBoundary (0 : Fin (n + 2)) ≫ b)
  obtain ⟨y, hy⟩ := (freelyNull_stdSimplex τ).precomp Λ[n + 1, 0].ι
  rw [← hτ] at hy
  obtain ⟨f, hf⟩ := exists_pointed_of_horn b y hy
  exact ⟨y, f, hf⟩

lemma hornToBoundary_sphere {x : Z _⦋0⦌} (f : Z.PtSimplex n x) :
    hornToBoundary 0 ≫ sphere f = const x :=
  horn.hom_ext' fun j hj => by
    rw [horn_ι_hornToBoundary_assoc, ι_sphere_of_ne _ _ hj, comp_const]

/-- **Change of base point.** In a Kan complex, triviality of the homotopy classes only depends on
the connected component of the base point. -/
theorem subsingleton_homotopyClasses_of_π₀_eq [KanComplex Z] {x y : Z _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) (hx : Subsingleton (HomotopyClasses Z n x)) :
    Subsingleton (HomotopyClasses Z n y) := by
  rw [subsingleton_homotopyClasses_iff] at hx ⊢
  intro g
  obtain ⟨f, -, hiff⟩ := exists_pointed_of_horn (sphere g) x
    (by rw [hornToBoundary_sphere]; exact π₀_vtx_const_eq h.symm)
  exact (sphere_extends_iff g).1 (hiff.2 (hx f))

/-- **All `(n + 1)`-boundaries fill iff every pointed `n`-simplex is null.** -/
theorem forall_extends_iff_relStruct₀ [KanComplex Z] :
    (∀ b : (∂Δ[n + 1] : SSet.{u}) ⟶ Z, ∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = b) ↔
      ∀ (x : Z _⦋0⦌) (f : Z.PtSimplex n x),
        Nonempty (PtSimplex.RelStruct₀ f RelativeMorphism.const) := by
  constructor
  · exact fun h x f => (sphere_extends_iff f).1 (h _)
  · intro h b
    obtain ⟨y, f, -, hiff⟩ := extends_iff_pointed b
    exact hiff.2 (h y f)

/-- **Homotopy-group criterion in a fixed dimension.** In a Kan complex `Z`, every map
`∂Δ[n + 1] ⟶ Z` extends to `Δ[n + 1]` iff the homotopy classes `HomotopyClasses Z n x`
(the underlying set of `πₙ(Z, x)`) are trivial at **every** vertex `x`. -/
theorem forall_extends_iff_subsingleton [KanComplex Z] :
    (∀ b : (∂Δ[n + 1] : SSet.{u}) ⟶ Z, ∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = b) ↔
      ∀ x : Z _⦋0⦌, Subsingleton (HomotopyClasses Z n x) := by
  rw [forall_extends_iff_relStruct₀]
  simp only [subsingleton_homotopyClasses_iff]

/-- `n = 0`: the empty boundary extends iff `Z` has a vertex. -/
theorem extends_zero_iff (b : (∂Δ[0] : SSet.{u}) ⟶ Z) :
    (∃ σ : Δ[0] ⟶ Z, ∂Δ[0].ι ≫ σ = b) ↔ Nonempty (Z _⦋0⦌) :=
  ⟨fun ⟨σ, _⟩ => ⟨yonedaEquiv σ⟩, fun ⟨z⟩ => ⟨yonedaEquiv.symm z, SSet.boundary.hom_ext₀⟩⟩

/-- The source vertex (at `0`) of a map `∂Δ[1] ⟶ Z`. -/
noncomputable def boundaryOneSrc (b : (∂Δ[1] : SSet.{u}) ⟶ Z) : Z _⦋0⦌ :=
  yonedaEquiv (SSet.boundary.ι 1 ≫ b)

/-- The target vertex (at `1`) of a map `∂Δ[1] ⟶ Z`. -/
noncomputable def boundaryOneTgt (b : (∂Δ[1] : SSet.{u}) ⟶ Z) : Z _⦋0⦌ :=
  yonedaEquiv (SSet.boundary.ι 0 ≫ b)

@[simp]
lemma boundaryOneSrc_desc (x₀ x₁ : Z _⦋0⦌) : boundaryOneSrc (BoundaryOne.desc x₀ x₁) = x₀ := by
  simp [boundaryOneSrc, yonedaEquiv_const]

@[simp]
lemma boundaryOneTgt_desc (x₀ x₁ : Z _⦋0⦌) : boundaryOneTgt (BoundaryOne.desc x₀ x₁) = x₁ := by
  simp [boundaryOneTgt, yonedaEquiv_const]

/-- **`n = 1`.** In a Kan complex, a prescribed boundary `b : ∂Δ[1] ⟶ Z` extends to an edge iff
its two endpoints lie in the same connected component. -/
theorem extends_one_iff [KanComplex Z] (b : (∂Δ[1] : SSet.{u}) ⟶ Z) :
    (∃ σ : Δ[1] ⟶ Z, ∂Δ[1].ι ≫ σ = b) ↔ π₀.mk (boundaryOneSrc b) = π₀.mk (boundaryOneTgt b) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine π₀.sound (Edge.mk (yonedaEquiv σ) ?_ ?_)
    · apply yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, boundaryOneSrc,
        Equiv.symm_apply_apply, ← SSet.boundary.ι_ι, Category.assoc, hσ]
    · apply yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, boundaryOneTgt,
        Equiv.symm_apply_apply, ← SSet.boundary.ι_ι, Category.assoc, hσ]
  · intro h
    obtain ⟨e⟩ := nonempty_edge_of_π₀_eq h
    refine ⟨yonedaEquiv.symm e.edge, SSet.boundary.hom_ext fun j => ?_⟩
    rw [← Category.assoc, SSet.boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases j
    · rw [Fin.zero_eta, Edge.tgt_eq, boundaryOneTgt, Equiv.symm_apply_apply]
    · rw [Fin.mk_one, Edge.src_eq, boundaryOneSrc, Equiv.symm_apply_apply]

/-- All `1`-boundaries fill iff `Z` has at most one connected component. -/
theorem forall_extends_one_iff [KanComplex Z] :
    (∀ b : (∂Δ[1] : SSet.{u}) ⟶ Z, ∃ σ : Δ[1] ⟶ Z, ∂Δ[1].ι ≫ σ = b) ↔ Subsingleton (π₀ Z) := by
  constructor
  · intro h
    constructor
    intro c c'
    induction c using π₀.rec with | mk a =>
    induction c' using π₀.rec with | mk a' =>
    simpa using (extends_one_iff (BoundaryOne.desc a a')).1 (h _)
  · intro h b
    exact (extends_one_iff b).2 (Subsingleton.elim _ _)

end Spheres

end NaturalCoherence
