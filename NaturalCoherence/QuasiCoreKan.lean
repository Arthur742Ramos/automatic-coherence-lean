import NaturalCoherence.QuasiCore
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

/-!
# Toward Joyal's theorem for the core: invertible edges, special horns, components

Section 39 of `STATUS.md` (`QuasiCore.lean`) used `[KanComplex (core X)]` as an explicit
hypothesis. This file proves the low-dimensional and inner parts of that hypothesis for every
quasicategory, proves Joyal's special outer horns in dimension `3`, and reduces the rest to one
named residual, `CoreOuterHornsFillFour X` (equivalently `CoreOuterHornsFill X`). It does **not**
prove Joyal's theorem: every Kan conclusion for a core below assumes the residual.

Throughout, "contractible Kan complex" means `IsContractibleKan` (Kan, and every sphere bounds);
no topological contractibility is claimed.

## Unconditional results (for any quasicategory `X`)

* `isInvEdge_iff_isIso`: an edge is invertible (Mathlib's `Edge.InvStruct`) iff its class is an
  isomorphism of Mathlib's homotopy category `HomotopyCategory₂ ((truncation 2).obj X)`.
* **Two-out-of-three**: `isInvEdge_comp`, `isInvEdge_right`, `isInvEdge_left`.
* **Special outer horns in dimension `2`**: `exists_compStruct_of_left` (`Λ[2, 0]` with invertible
  `0 → 1`), `exists_compStruct_of_right` (`Λ[2, 2]` with invertible `1 → 2`), and the inner
  `exists_compStruct_inner`.
* `core_hornFilling_two`: the core fills all three `2`-dimensional horns; `core_lift_of_lift`: in
  dimension `≥ 3` a filler in `X` of a horn of the core is a filler in the core (horns of
  dimension `≥ 3` contain every edge); `hornFilling_one` for any simplicial set.
* `quasicategory_core`: **the core of a quasicategory is a quasicategory**.
* `kanComplex_core_iff`: **`KanComplex (core X) ↔ CoreOuterHornsFill X`**, where the residual
  asks exactly that horns `Λ[n, 0]`, `Λ[n, n]` with `n ≥ 3` and values in the core extend in `X`.
  These are Joyal's special outer horns of dimension `≥ 3` (in the core every edge is
  invertible). Dimension `3` is proved (next item); dimension `≥ 4` is **not**.
* **Joyal's special outer horns in dimension `3`**, for any quasicategory: `joyal3_left`,
  `joyal_hornFilling_three_zero` (`Λ[3, 0]` with invertible `0 → 1`), `joyal3_right`,
  `joyal_hornFilling_three_three` (`Λ[3, 3]` with invertible `2 → 3`), by an explicit
  construction using only inner horn fillers of dimension `3` and `4` (`joyal3_special`,
  `joyal3_special'`). Hence `core_outerHornFilling_three`, `coreOuterHornsFill_iff_four` and
  `kanComplex_core_iff_four`: **`KanComplex (core X) ↔ CoreOuterHornsFillFour X`**, the residual
  now starting in dimension `4`.
* `kanComplex_comp`, `comp_emptyOrContractibleMaps`, `isContractibleKan_comp`: for a Kan complex,
  the component `Comp x` of a vertex is a Kan complex inheriting the hypothesis, hence (under
  `EmptyOrContractibleMaps`) a contractible Kan complex.
* `realization_isContractibleKan`: if `C` is a contractible Kan complex, so is `Sing |C|`
  (through `realizationUnit_isHomotopyEquivalence`).
* `nerve_horn_extends`, `nerve_coreOuterHornsFill`, `kanComplex_core_nerve`,
  `nerve_core_comp_contractible`: the residual holds for nerves of preorders (antisymmetric or
  not), so the whole chain has a non-vacuous unconditional instance.

## Under `EmptyOrContractibleMaps X` (the exact hypothesis of STATUS section 39)

* `homotopicL_of_maps`, `hoHom_eq_of_maps`: parallel edges are homotopic; the homotopy category is
  thin (a preorder). `compStruct_of_maps`: every triangle bounds a `2`-simplex.
  `isInvEdge_iff_exists_reverse`: an edge is invertible iff there is an edge back.
* With the residual: `core_comp_isContractibleKan` (components of the core are contractible Kan
  complexes), `core_comp_realization_isContractibleKan` (`Sing |C|` is a contractible Kan complex),
  `core_comp_realization_nullRel` and `core_realization_nullRel'` (relative null-homotopy of every
  `Δⁿ⁺¹ → |C|` with boundary at a point).

## Conditional tower obstruction

`tower_no_sphere_retract`, `tower_core_no_sphere_retract`, `tower_conditional`: for a tower
`F : ℕ ⥤ SSet` with a cocone whose point satisfies the hypothesis (and, for the component part,
the residual), no stage carries a sphere retract, components of the core are contractible Kan
complexes (`IsContractibleKan`) and the homotopy category is thin. These are conditional on the stated hypotheses. No antisymmetry is
used, and nothing is claimed about the existence or properties of a `K∞`.

## Not proved

* Joyal's special outer horns `Λ[n, 0]`, `Λ[n, n]` for `n ≥ 4` (the residual
  `CoreOuterHornsFillFour`), in general or under `EmptyOrContractibleMaps`. Hence
  `KanComplex (core X)` for a general quasicategory is not proved. (Dimension `3` is proved.)
* Topological contractibility of `|C|` (Whitehead's theorem is not in the pinned Mathlib); the
  realized statement is that `Sing |C|` is a contractible Kan complex.
-/

open CategoryTheory Simplicial SSet Opposite

universe u

namespace NaturalCoherence.QuasiCore

/-! ### Invertible edges through the homotopy category -/

section Ho

variable {X : SSet.{u}} [X.Quasicategory]

/-- The homotopy category of the `2`-truncation of `X` (Mathlib's `HomotopyCategory₂`). -/
abbrev Ho (X : SSet.{u}) := SSet.Truncated.HomotopyCategory₂ ((truncation 2).obj X)

/-- The object of `Ho X` given by a vertex. -/
abbrev hoObj (x : X _⦋0⦌) : Ho X := SSet.Truncated.HomotopyCategory₂.mk x

/-- The morphism of `Ho X` represented by an edge. -/
abbrev hoHom {x y : X _⦋0⦌} (e : Edge x y) : hoObj x ⟶ hoObj y :=
  SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated

lemma hoHom_comp {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (c : Edge.CompStruct f g h) : hoHom f ≫ hoHom g = hoHom h :=
  SSet.Truncated.Edge.CompStruct.homotopyCategory₂_fac c.toTruncated

lemma nonempty_compStruct_iff {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} :
    Nonempty (Edge.CompStruct f g h) ↔ hoHom f ≫ hoHom g = hoHom h :=
  SSet.Truncated.Edge.CompStruct.nonempty_iff

lemma hoHom_id (x : X _⦋0⦌) : hoHom (Edge.id x) = 𝟙 (hoObj x) :=
  SSet.Truncated.HomotopyCategory₂.homMk_id (hoObj x)

lemma hoHom_surjective {x y : X _⦋0⦌} (φ : hoObj x ⟶ hoObj y) : ∃ e : Edge x y, hoHom e = φ :=
  SSet.Truncated.HomotopyCategory₂.homMk_surjective φ

/-- An `InvStruct` makes the edge an isomorphism of `Ho X`. -/
lemma isIso_hoHom_of_invStruct {x y : X _⦋0⦌} {e : Edge x y} (I : Edge.InvStruct e) :
    IsIso (hoHom e) :=
  ⟨hoHom I.inv, by rw [hoHom_comp I.homInvId, hoHom_id], by rw [hoHom_comp I.invHomId, hoHom_id]⟩

/-- Conversely, an edge which is an isomorphism of `Ho X` has an `InvStruct`. -/
lemma nonempty_invStruct_of_isIso {x y : X _⦋0⦌} (e : Edge x y) [IsIso (hoHom e)] :
    Nonempty (Edge.InvStruct e) := by
  obtain ⟨k, hk⟩ := hoHom_surjective (inv (hoHom e))
  obtain ⟨c₁⟩ := nonempty_compStruct_iff.2 (show hoHom e ≫ hoHom k = hoHom (Edge.id x) by
    rw [hk, IsIso.hom_inv_id, hoHom_id])
  obtain ⟨c₂⟩ := nonempty_compStruct_iff.2 (show hoHom k ≫ hoHom e = hoHom (Edge.id y) by
    rw [hk, IsIso.inv_hom_id, hoHom_id])
  exact ⟨⟨k, c₁, c₂⟩⟩

/-- **Invertible edges are the isomorphisms of the homotopy category.** -/
theorem isInvEdge_iff_isIso {x y : X _⦋0⦌} (e : Edge x y) :
    IsInvEdge e.edge ↔ IsIso (hoHom e) := by
  constructor
  · rintro ⟨I⟩
    exact isIso_hoHom_of_invStruct (I.ofEq rfl)
  · intro h
    obtain ⟨I⟩ := nonempty_invStruct_of_isIso e
    exact ⟨I.ofEq rfl⟩

/-- **Two-out-of-three (composite).** -/
theorem isInvEdge_comp {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (c : Edge.CompStruct f g h) (hf : IsInvEdge f.edge) (hg : IsInvEdge g.edge) :
    IsInvEdge h.edge := by
  rw [isInvEdge_iff_isIso] at hf hg ⊢
  rw [← hoHom_comp c]
  infer_instance

/-- **Two-out-of-three (right factor).** -/
theorem isInvEdge_right {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (c : Edge.CompStruct f g h) (hf : IsInvEdge f.edge) (hh : IsInvEdge h.edge) :
    IsInvEdge g.edge := by
  rw [isInvEdge_iff_isIso] at hf hh ⊢
  rw [← hoHom_comp c] at hh
  exact IsIso.of_isIso_comp_left (hoHom f) (hoHom g)

/-- **Two-out-of-three (left factor).** -/
theorem isInvEdge_left {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (c : Edge.CompStruct f g h) (hg : IsInvEdge g.edge) (hh : IsInvEdge h.edge) :
    IsInvEdge f.edge := by
  rw [isInvEdge_iff_isIso] at hg hh ⊢
  rw [← hoHom_comp c] at hh
  exact IsIso.of_isIso_comp_right (hoHom f) (hoHom g)

/-- **Special outer horn `Λ[2, 0]`.** If `f : x₀ → x₁` is invertible, every `g : x₀ → x₂`
factors as `f` followed by some `h : x₁ → x₂`. -/
theorem exists_compStruct_of_left {x₀ x₁ x₂ : X _⦋0⦌} (f : Edge x₀ x₁) (hf : IsInvEdge f.edge)
    (g : Edge x₀ x₂) : ∃ h : Edge x₁ x₂, Nonempty (Edge.CompStruct f h g) := by
  rw [isInvEdge_iff_isIso] at hf
  obtain ⟨h, hh⟩ := hoHom_surjective (inv (hoHom f) ≫ hoHom g)
  exact ⟨h, nonempty_compStruct_iff.2 (by rw [hh, IsIso.hom_inv_id_assoc])⟩

/-- **Special outer horn `Λ[2, 2]`.** If `h : x₁ → x₂` is invertible, every `g : x₀ → x₂`
factors as some `f : x₀ → x₁` followed by `h`. -/
theorem exists_compStruct_of_right {x₀ x₁ x₂ : X _⦋0⦌} (h : Edge x₁ x₂) (hh : IsInvEdge h.edge)
    (g : Edge x₀ x₂) : ∃ f : Edge x₀ x₁, Nonempty (Edge.CompStruct f h g) := by
  rw [isInvEdge_iff_isIso] at hh
  obtain ⟨f, hf⟩ := hoHom_surjective (hoHom g ≫ inv (hoHom h))
  exact ⟨f, nonempty_compStruct_iff.2 (by rw [hf, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id])⟩

/-- Inner horn `Λ[2, 1]`: composites exist. -/
theorem exists_compStruct_inner {x₀ x₁ x₂ : X _⦋0⦌} (f : Edge x₀ x₁) (g : Edge x₁ x₂) :
    ∃ h : Edge x₀ x₂, Nonempty (Edge.CompStruct f g h) := by
  obtain ⟨h, hh⟩ := hoHom_surjective (hoHom f ≫ hoHom g)
  exact ⟨h, nonempty_compStruct_iff.2 hh.symm⟩

end Ho

/-! ### Membership in the core -/

section CoreMem

variable {X : SSet.{u}}

lemma isInvEdge_of_mem_core {e : X _⦋1⦌} (he : e ∈ (core X).obj (op ⦋1⦌)) : IsInvEdge e := by
  simpa using he (𝟙 _)

/-- An edge of a simplex between equal vertices is degenerate, hence invertible. -/
lemma isInvEdge_map_of_eq {n : ℕ} (s : X _⦋n⦌) (g : ⦋1⦌ ⟶ ⦋n⦌)
    (h : g.toOrderHom 0 = g.toOrderHom 1) : IsInvEdge (X.map g.op s) := by
  have e : g = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom 0) := by
    ext i; fin_cases i
    · rfl
    · exact congrArg Fin.val h.symm
  rw [e, op_comp, Functor.map_comp_apply]
  exact isInvEdge_const _

lemma hom_one_two_cases (g : ⦋1⦌ ⟶ ⦋2⦌) :
    g.toOrderHom 0 = g.toOrderHom 1 ∨ ∃ k : Fin 3, g = SimplexCategory.δ k := by
  have hmono := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have key : ∀ g' : ⦋1⦌ ⟶ ⦋2⦌, g'.toOrderHom 0 = g.toOrderHom 0 →
      g'.toOrderHom 1 = g.toOrderHom 1 → g = g' := fun g' h0 h1 => by
    ext i; fin_cases i
    · exact congrArg Fin.val h0.symm
    · exact congrArg Fin.val h1.symm
  generalize ha : g.toOrderHom 0 = a at hmono key
  generalize hb : g.toOrderHom 1 = b at hmono key
  fin_cases a <;> fin_cases b <;> simp at hmono ⊢
  · exact ⟨2, key _ rfl rfl⟩
  · exact ⟨1, key _ rfl rfl⟩
  · exact ⟨0, key _ rfl rfl⟩

/-- A `2`-simplex lies in the core as soon as its three faces are invertible edges. -/
lemma mem_core_two (s : X _⦋2⦌) (h0 : IsInvEdge (X.δ 0 s)) (h1 : IsInvEdge (X.δ 1 s))
    (h2 : IsInvEdge (X.δ 2 s)) : s ∈ (core X).obj (op ⦋2⦌) := by
  intro g
  rcases hom_one_two_cases g with h | ⟨k, rfl⟩
  · exact isInvEdge_map_of_eq s g h
  · fin_cases k
    · exact h0
    · exact h1
    · exact h2

/-- In dimension `≥ 3` a horn contains every edge, so a filler in `X` of a horn of the core is
a filler in the core. -/
theorem core_lift_of_lift {n : ℕ} {i : Fin (n + 4)}
    (σ₀ : (Λ[n + 3, i] : SSet.{u}) ⟶ (core X : SSet.{u})) (τ : Δ[n + 3] ⟶ X)
    (hτ : Λ[n + 3, i].ι ≫ τ = σ₀ ≫ (core X).ι) :
    ∃ τ' : Δ[n + 3] ⟶ (core X : SSet.{u}), σ₀ = Λ[n + 3, i].ι ≫ τ' := by
  have hmem : Subcomplex.range τ ≤ core X := by
    rintro m _ ⟨s, rfl⟩ g
    rw [← NatTrans.naturality_apply τ g.op s]
    have hu := horn_obj_eq_univ.{u} i 1 (by omega)
    have ht : (Δ[n + 3] : SSet.{u}).map g.op s ∈ (Λ[n + 3, i]).obj (op ⦋1⦌) := by
      rw [hu]; trivial
    have := congrArg (fun φ => φ.app (op ⦋1⦌) ⟨_, ht⟩) hτ
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at this
    change τ.app _ ((Δ[n + 3] : SSet.{u}).map g.op s) = _ at this
    rw [this]
    exact isInvEdge_of_mem_core (σ₀.app _ ⟨_, ht⟩).2
  refine ⟨Subcomplex.lift τ hmem, ?_⟩
  rw [← cancel_mono (core X).ι, Category.assoc, Subcomplex.lift_ι, hτ]

/-- Gluing a `2`-simplex to a horn `Λ[2, i]` from its faces. -/
lemma horn_two_eq_of_faces {i : Fin 3} (φ : (Λ[2, i] : SSet.{u}) ⟶ X) (s : X _⦋2⦌)
    (hs : ∀ j (hj : j ≠ i), X.δ j s = yonedaEquiv (horn.ι i j hj ≫ φ)) :
    φ = Λ[2, i].ι ≫ yonedaEquiv.symm s := by
  apply horn.hom_ext'
  intro j hj
  rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hs j hj, Equiv.symm_apply_apply]

/-- Faces of a horn `Λ[2, i]` have matching vertices. -/
lemma horn_two_compat {i : Fin 3} (φ : (Λ[2, i] : SSet.{u}) ⟶ X) (j k : Fin 3) (hj : j ≠ i)
    (hk : k ≠ i) (hjk : j < k) :
    X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (yonedaEquiv (horn.ι i j hj ≫ φ)) =
      X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (yonedaEquiv (horn.ι i k hk ≫ φ)) := by
  have := (horn.IsCompatible.of_hom φ) j k hj hk hjk
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact this

lemma isInvEdge_horn_two {i : Fin 3} (σ₀ : (Λ[2, i] : SSet.{u}) ⟶ (core X : SSet.{u})) (j : Fin 3)
    (hj : j ≠ i) : IsInvEdge (yonedaEquiv (horn.ι i j hj ≫ σ₀ ≫ (core X).ι)) := by
  rw [← Category.assoc, yonedaEquiv_comp]
  exact isInvEdge_of_mem_core (yonedaEquiv (horn.ι i j hj ≫ σ₀)).2

end CoreMem

/-! ### Horn filling for the core -/

section CoreHorns

/-- A simplicial set is Kan as soon as every horn extends. -/
theorem kanComplex_of_hornFilling {S : SSet.{u}}
    (h : ∀ (n : ℕ) (i : Fin (n + 2)) (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ S),
      ∃ σ : Δ[n + 1] ⟶ S, σ₀ = Λ[n + 1, i].ι ≫ σ) : KanComplex S := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨σ, hσ⟩ := h n i hf.desc
  exact ⟨σ, fun j hj => by rw [← horn.ι_ι i j hj, Category.assoc, ← hσ, hf.ι_desc]⟩

/-- Horns `Λ[1, i]` always extend (by a degenerate edge). -/
theorem hornFilling_one {S : SSet.{u}} {i : Fin 2} (σ₀ : (Λ[1, i] : SSet.{u}) ⟶ S) :
    ∃ σ : Δ[1] ⟶ S, σ₀ = Λ[1, i].ι ≫ σ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := ⟨i.rev, by fin_cases i <;> decide⟩
  let v : S _⦋0⦌ := yonedaEquiv (horn.ι i j hj ≫ σ₀)
  refine ⟨yonedaEquiv.symm (S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v), ?_⟩
  apply horn.hom_ext'
  intro j' hj'
  have : j' = j := by
    apply Fin.ext
    have h1 := Fin.val_ne_iff.2 hj
    have h2 := Fin.val_ne_iff.2 hj'
    have := i.isLt; have := j.isLt; have := j'.isLt
    omega
  subst this
  rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  change _ = yonedaEquiv.symm (S.map _ (S.map _ v))
  rw [mapmap, toZero_eq (_ ≫ _) (𝟙 _), op_id, S.map_id]
  exact (Equiv.symm_apply_apply _ _).symm

variable {X : SSet.{u}} [X.Quasicategory]

/-- **The core fills every horn of dimension `2`**: the inner horn by composition, the outer
horns `Λ[2, 0]`, `Λ[2, 2]` by the special outer horn lemmas; the new edge is invertible by
two-out-of-three. -/
theorem core_hornFilling_two {i : Fin 3} (σ₀ : (Λ[2, i] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ σ : Δ[2] ⟶ (core X : SSet.{u}), σ₀ = Λ[2, i].ι ≫ σ := by
  suffices ∃ s : X _⦋2⦌, (∀ j (hj : j ≠ i),
      X.δ j s = yonedaEquiv (horn.ι i j hj ≫ σ₀ ≫ (core X).ι)) ∧
      s ∈ (core X).obj (op ⦋2⦌) by
    obtain ⟨s, hs, hmem⟩ := this
    refine ⟨yonedaEquiv.symm ⟨s, hmem⟩, ?_⟩
    rw [← cancel_mono (core X).ι, Category.assoc, horn_two_eq_of_faces _ s hs]
    rfl
  have hinv := isInvEdge_horn_two σ₀
  have hcompat := horn_two_compat (σ₀ ≫ (core X).ι)
  fin_cases i
  · let f := yonedaEquiv (horn.ι 0 2 (by decide) ≫ σ₀ ≫ (core X).ι)
    let g := yonedaEquiv (horn.ι 0 1 (by decide) ≫ σ₀ ≫ (core X).ι)
    have hfg : X.δ 1 g = X.δ 1 f := hcompat 1 2 (by decide) (by decide) (by decide)
    obtain ⟨h, ⟨c⟩⟩ := exists_compStruct_of_left (Edge.mk' f) (hinv 2 (by decide))
      (Edge.mk g hfg rfl)
    refine ⟨c.simplex, fun j hj => ?_, mem_core_two _ ?_ ?_ ?_⟩
    · fin_cases j
      · exact absurd rfl hj
      · exact c.d₁
      · exact c.d₂
    · rw [c.d₀]; exact isInvEdge_right c (hinv 2 (by decide)) (hinv 1 (by decide))
    · rw [c.d₁]; exact hinv 1 (by decide)
    · rw [c.d₂]; exact hinv 2 (by decide)
  · let f := yonedaEquiv (horn.ι 1 2 (by decide) ≫ σ₀ ≫ (core X).ι)
    let g := yonedaEquiv (horn.ι 1 0 (by decide) ≫ σ₀ ≫ (core X).ι)
    have hfg : X.δ 1 g = X.δ 0 f := hcompat 0 2 (by decide) (by decide) (by decide)
    obtain ⟨h, ⟨c⟩⟩ := exists_compStruct_inner (Edge.mk' f) (Edge.mk g hfg rfl)
    refine ⟨c.simplex, fun j hj => ?_, mem_core_two _ ?_ ?_ ?_⟩
    · fin_cases j
      · exact c.d₀
      · exact absurd rfl hj
      · exact c.d₂
    · rw [c.d₀]; exact hinv 0 (by decide)
    · rw [c.d₁]; exact isInvEdge_comp c (hinv 2 (by decide)) (hinv 0 (by decide))
    · rw [c.d₂]; exact hinv 2 (by decide)
  · let f := yonedaEquiv (horn.ι 2 0 (by decide) ≫ σ₀ ≫ (core X).ι)
    let g := yonedaEquiv (horn.ι 2 1 (by decide) ≫ σ₀ ≫ (core X).ι)
    have hfg : X.δ 0 f = X.δ 0 g := hcompat 0 1 (by decide) (by decide) (by decide)
    obtain ⟨e, ⟨c⟩⟩ := exists_compStruct_of_right (Edge.mk' f) (hinv 0 (by decide))
      (Edge.mk g rfl hfg.symm)
    refine ⟨c.simplex, fun j hj => ?_, mem_core_two _ ?_ ?_ ?_⟩
    · fin_cases j
      · exact c.d₀
      · exact c.d₁
      · exact absurd rfl hj
    · rw [c.d₀]; exact hinv 0 (by decide)
    · rw [c.d₁]; exact hinv 1 (by decide)
    · rw [c.d₂]; exact isInvEdge_left c (hinv 0 (by decide)) (hinv 1 (by decide))

/-- **The core of a quasicategory is a quasicategory.** -/
instance quasicategory_core : Quasicategory (core X : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    cases n with
    | zero => exact core_hornFilling_two σ₀
    | succ n =>
      obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ (core X).ι)
      exact core_lift_of_lift σ₀ τ hτ.symm

/-- **The exact residual of Joyal's theorem for the core**: special outer horns of dimension
`≥ 3` with values in the core extend in `X`. (In the core every edge is invertible, so these are
Joyal's special outer horns `Λ[n, 0]`, `Λ[n, n]`, `n ≥ 3`, restricted to the core.) Dimension `3`
is proved below (`core_outerHornFilling_three`); see `CoreOuterHornsFillFour`. -/
def CoreOuterHornsFill (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 4)), (i = 0 ∨ i = Fin.last (n + 3)) →
    ∀ σ₀ : (Λ[n + 3, i] : SSet.{u}) ⟶ (core X : SSet.{u}),
      ∃ τ : Δ[n + 3] ⟶ X, Λ[n + 3, i].ι ≫ τ = σ₀ ≫ (core X).ι

/-- **Reduction of Joyal's theorem to outer horns of dimension `≥ 3`.** For a quasicategory `X`,
the core is a Kan complex iff its special outer horns of dimension `≥ 3` extend in `X`.
Dimensions `1` and `2` and all inner horns are proved here unconditionally. -/
theorem kanComplex_core_iff : KanComplex (core X : SSet.{u}) ↔ CoreOuterHornsFill X := by
  constructor
  · intro _ n i _ σ₀
    obtain ⟨σ, hσ⟩ := KanComplex.hornFilling σ₀
    exact ⟨σ ≫ (core X).ι, by rw [hσ, Category.assoc]⟩
  · intro hres
    apply kanComplex_of_hornFilling
    intro n i σ₀
    match n, i, σ₀ with
    | 0, i, σ₀ => exact hornFilling_one σ₀
    | 1, i, σ₀ => exact core_hornFilling_two σ₀
    | n + 2, i, σ₀ =>
      by_cases hout : i = 0 ∨ i = Fin.last (n + 3)
      · obtain ⟨τ, hτ⟩ := hres n i hout σ₀
        exact core_lift_of_lift σ₀ τ hτ
      · simp only [not_or] at hout
        obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (Fin.pos_iff_ne_zero.2 hout.1)
          (Fin.lt_last_iff_ne_last.2 hout.2) (σ₀ ≫ (core X).ι)
        exact core_lift_of_lift σ₀ τ hτ.symm

end CoreHorns

/-! ### Joyal's special outer horns in dimension `3`

Explicit proof, using only inner horn fillers of dimension `3` and `4`, that a horn `Λ[3, 0]`
(resp. `Λ[3, 3]`) whose edge `0 → 1` (resp. `2 → 3`) is invertible extends to `Δ[3]`, in any
quasicategory. With inverse `g` of `f : x₀ → x₁` and the two `2`-cells of `Edge.InvStruct`:

* `joyal3_special`: given a `2`-simplex `γ` on `(x₀, x₁, x_k)` with first edge `f`, a `3`-simplex on
  `(x₀, x₁, x₀, x_k)` with faces `s₀(x₀ → x_k)`, `γ`, `homInvId`; built from inner `Λ[3, 2]`,
  `Λ[3, 1]`, `Λ[3, 2]` fillers and one inner `Λ[4, 3]` filler on `(x₀, x₁, x₀, x₁, x_k)`.
* `joyal3_left`: the two special simplices for the faces `(0, 1, 2)` and `(0, 1, 3)`, one inner
  `Λ[3, 1]` filler on `(x₁, x₀, x₂, x₃)` and one inner `Λ[4, 2]` filler on `(x₀, x₁, x₀, x₂, x₃)`
  whose `2`-nd face is the required `3`-simplex.
* `joyal3_special'`, `joyal3_right`: the mirror image for `Λ[3, 3]` (written out separately; no
  opposite-simplicial-set transport is used).
-/

section Joyal3

variable {X : SSet.{u}}

/-- Applied simplicial identity `δ_i δ_{j+1} = δ_j δ_i` (`i ≤ j`). -/
lemma δδ_apply {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) (s : X _⦋n + 2⦌) :
    X.δ i (X.δ j.succ s) = X.δ j (X.δ i.castSucc s) := by
  have := ConcreteCategory.congr_hom (X.δ_comp_δ H) s
  simpa using this

/-- Applied simplicial identity `δ_i σ_{j+1} = σ_j δ_i` (`i ≤ j`). -/
lemma δσ_le_apply {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc)
    (s : X _⦋n + 1⦌) : X.δ i.castSucc (X.σ j.succ s) = X.σ j (X.δ i s) := by
  have := ConcreteCategory.congr_hom (X.δ_comp_σ_of_le H) s
  simpa using this

/-- Applied simplicial identity `δ_{i+1} σ_j = σ_j δ_i` (`j < i`). -/
lemma δσ_gt_apply {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i)
    (s : X _⦋n + 1⦌) : X.δ i.succ (X.σ j.castSucc s) = X.σ j (X.δ i s) := by
  have := ConcreteCategory.congr_hom (X.δ_comp_σ_of_gt H) s
  simpa using this

/-- Applied simplicial identity `δ_i σ_i = id`. -/
lemma δσ_self_apply {n : ℕ} {i : Fin (n + 1)} (s : X _⦋n⦌) : X.δ i.castSucc (X.σ i s) = s := by
  simp

/-- Applied simplicial identity `δ_{i+1} σ_i = id`. -/
lemma δσ_succ_apply {n : ℕ} {i : Fin (n + 1)} (s : X _⦋n⦌) : X.δ i.succ (X.σ i s) = s := by
  simp


variable [X.Quasicategory]

/-- Inner horn filling in terms of faces. -/
lemma exists_fill_inner {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (z : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (hz : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (z j hj) =
        X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (z k hk)) :
    ∃ w : X _⦋n + 2⦌, ∀ j (hj : j ≠ i), X.δ j w = z j hj := by
  have hf : horn.IsCompatible (fun j hj => yonedaEquiv.symm (z j hj)) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hz j k hj hk hjk]
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn hf.desc
  refine ⟨yonedaEquiv σ, fun j hj => ?_⟩
  have := hf.ι_desc j hj
  rw [hσ, ← Category.assoc, horn.ι_ι] at this
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, this]

/-- Inner `Λ[3, 1]` filling from the faces `0`, `2`, `3`. -/
lemma innerFill31 {z0 z2 z3 : X _⦋2⦌} (h02 : X.δ 1 z0 = X.δ 0 z2) (h03 : X.δ 2 z0 = X.δ 0 z3)
    (h23 : X.δ 2 z2 = X.δ 2 z3) :
    ∃ w : X _⦋3⦌, X.δ 0 w = z0 ∧ X.δ 2 w = z2 ∧ X.δ 3 w = z3 := by
  obtain ⟨w, hw⟩ := exists_fill_inner (X := X) (n := 1) (i := 1) (by decide) (by decide)
    (fun j _ => if j = 0 then z0 else if j = 2 then z2 else z3) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp_all <;> first | rfl | (exfalso; revert hjk; decide))
  exact ⟨w, by simpa using hw 0 (by decide), by simpa using hw 2 (by decide),
    by simpa using hw 3 (by decide)⟩

/-- Inner `Λ[3, 2]` filling from the faces `0`, `1`, `3`. -/
lemma innerFill32 {z0 z1 z3 : X _⦋2⦌} (h01 : X.δ 0 z0 = X.δ 0 z1) (h03 : X.δ 2 z0 = X.δ 0 z3)
    (h13 : X.δ 2 z1 = X.δ 1 z3) :
    ∃ w : X _⦋3⦌, X.δ 0 w = z0 ∧ X.δ 1 w = z1 ∧ X.δ 3 w = z3 := by
  obtain ⟨w, hw⟩ := exists_fill_inner (X := X) (n := 1) (i := 2) (by decide) (by decide)
    (fun j _ => if j = 0 then z0 else if j = 1 then z1 else z3) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp_all <;> (exfalso; revert hjk; decide))
  exact ⟨w, by simpa using hw 0 (by decide), by simpa using hw 1 (by decide),
    by simpa using hw 3 (by decide)⟩

/-- Inner `Λ[4, 2]` filling from the faces `0`, `1`, `3`, `4`. -/
lemma innerFill42 {z0 z1 z3 z4 : X _⦋3⦌} (h01 : X.δ 0 z0 = X.δ 0 z1) (h03 : X.δ 2 z0 = X.δ 0 z3)
    (h04 : X.δ 3 z0 = X.δ 0 z4) (h13 : X.δ 2 z1 = X.δ 1 z3) (h14 : X.δ 3 z1 = X.δ 1 z4)
    (h34 : X.δ 3 z3 = X.δ 3 z4) :
    ∃ w : X _⦋4⦌, X.δ 0 w = z0 ∧ X.δ 1 w = z1 ∧ X.δ 3 w = z3 ∧ X.δ 4 w = z4 := by
  obtain ⟨w, hw⟩ := exists_fill_inner (X := X) (n := 2) (i := 2) (by decide) (by decide)
    (fun j _ => if j = 0 then z0 else if j = 1 then z1 else if j = 3 then z3 else z4) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp_all <;> first | rfl | (exfalso; revert hjk; decide))
  exact ⟨w, by simpa using hw 0 (by decide), by simpa using hw 1 (by decide),
    by simpa using hw 3 (by decide), by simpa using hw 4 (by decide)⟩

/-- Inner `Λ[4, 3]` filling from the faces `0`, `1`, `2`, `4`. -/
lemma innerFill43 {z0 z1 z2 z4 : X _⦋3⦌} (h01 : X.δ 0 z0 = X.δ 0 z1) (h02 : X.δ 1 z0 = X.δ 0 z2)
    (h04 : X.δ 3 z0 = X.δ 0 z4) (h12 : X.δ 1 z1 = X.δ 1 z2) (h14 : X.δ 3 z1 = X.δ 1 z4)
    (h24 : X.δ 3 z2 = X.δ 2 z4) :
    ∃ w : X _⦋4⦌, X.δ 0 w = z0 ∧ X.δ 1 w = z1 ∧ X.δ 2 w = z2 ∧ X.δ 4 w = z4 := by
  obtain ⟨w, hw⟩ := exists_fill_inner (X := X) (n := 2) (i := 3) (by decide) (by decide)
    (fun j _ => if j = 0 then z0 else if j = 1 then z1 else if j = 2 then z2 else z4) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp_all <;> first | rfl | (exfalso; revert hjk; decide))
  exact ⟨w, by simpa using hw 0 (by decide), by simpa using hw 1 (by decide),
    by simpa using hw 2 (by decide), by simpa using hw 4 (by decide)⟩

/-- Inner `Λ[4, 1]` filling from the faces `0`, `2`, `3`, `4`. -/
lemma innerFill41 {z0 z2 z3 z4 : X _⦋3⦌} (h02 : X.δ 1 z0 = X.δ 0 z2) (h03 : X.δ 2 z0 = X.δ 0 z3)
    (h04 : X.δ 3 z0 = X.δ 0 z4) (h23 : X.δ 2 z2 = X.δ 2 z3) (h24 : X.δ 3 z2 = X.δ 2 z4)
    (h34 : X.δ 3 z3 = X.δ 3 z4) :
    ∃ w : X _⦋4⦌, X.δ 0 w = z0 ∧ X.δ 2 w = z2 ∧ X.δ 3 w = z3 ∧ X.δ 4 w = z4 := by
  obtain ⟨w, hw⟩ := exists_fill_inner (X := X) (n := 2) (i := 1) (by decide) (by decide)
    (fun j _ => if j = 0 then z0 else if j = 2 then z2 else if j = 3 then z3 else z4) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp_all <;> first | rfl | (exfalso; revert hjk; decide))
  exact ⟨w, by simpa using hw 0 (by decide), by simpa using hw 2 (by decide),
    by simpa using hw 3 (by decide), by simpa using hw 4 (by decide)⟩

/-- **The special lemma behind `Λ[3, 0]`.** Let `β : f ≫ g = id`, `α : g ≫ f = id` be the
`2`-cells of an inverse of `f : x₀ → x₁`. For every `2`-simplex `γ` on `(x₀, x₁, x)` with first
edge `f` there is a `3`-simplex on `(x₀, x₁, x₀, x)` with faces `s₀(x₀ → x)`, `γ` and `β` (its
`0`-th face is the output). Only inner horns are filled. -/
lemma joyal3_special {f : X _⦋1⦌} {α β : X _⦋2⦌}
    (hβ2 : X.δ 2 β = f) (hβ1 : X.δ 1 β = X.σ 0 (X.δ 1 f))
    (hα0 : X.δ 0 α = f) (hα1 : X.δ 1 α = X.σ 0 (X.δ 0 f)) (hαβ : X.δ 2 α = X.δ 0 β)
    (γ : X _⦋2⦌) (hγ : X.δ 2 γ = f) :
    ∃ Y : X _⦋3⦌, X.δ 1 Y = X.σ 0 (X.δ 1 γ) ∧ X.δ 2 Y = γ ∧ X.δ 3 Y = β := by
  -- `W` on `(0, 1, 0', 1')`
  obtain ⟨W, hW0, hW1, hW3⟩ := innerFill32 (z0 := α) (z1 := X.σ 0 f) (z3 := β)
    (by rw [hα0]; exact (δσ_self_apply (i := 0) f).symm) hαβ
    (by rw [hβ1]; simpa using δσ_gt_apply (X := X) (i := 1) (j := 0) (by decide) f)
  set ε := X.δ 2 W with hε
  have hε2 : X.δ 2 ε = f := by
    rw [hε, show X.δ 2 (X.δ 2 W) = X.δ 2 (X.δ 3 W) by
      simpa using (δδ_apply (X := X) (i := 2) (j := 2) (by decide) W).symm, hW3, hβ2]
  have hε0 : X.δ 0 ε = X.σ 0 (X.δ 0 f) := by
    rw [hε, show X.δ 0 (X.δ 2 W) = X.δ 1 (X.δ 0 W) by
      simpa using δδ_apply (X := X) (i := 0) (j := 1) (by decide) W, hW0, hα1]
  have hε1 : X.δ 1 ε = f := by
    rw [hε, show X.δ 1 (X.δ 2 W) = X.δ 1 (X.δ 1 W) by
      simpa using δδ_apply (X := X) (i := 1) (j := 1) (by decide) W, hW1]
    exact δσ_succ_apply (i := 0) f
  set e := X.δ 0 γ with he
  have he1 : X.δ 1 e = X.δ 0 f := by
    rw [he, show X.δ 1 (X.δ 0 γ) = X.δ 0 (X.δ 2 γ) by
      simpa using (δδ_apply (X := X) (i := 0) (j := 1) (by decide) γ).symm, hγ]
  -- `Q` on `(0, 1, 1', k)`
  obtain ⟨Q, hQ0, hQ2, hQ3⟩ := innerFill31 (z0 := X.σ 0 e) (z2 := γ) (z3 := ε)
    (δσ_succ_apply (i := 0) e)
    (by rw [hε0, ← he1]; simpa using δσ_gt_apply (X := X) (i := 1) (j := 0) (by decide) e)
    (by rw [hγ, hε2])
  set γ' := X.δ 1 Q with hγ'
  have hγ'0 : X.δ 0 γ' = e := by
    rw [hγ', show X.δ 0 (X.δ 1 Q) = X.δ 0 (X.δ 0 Q) by
      simpa using δδ_apply (X := X) (i := 0) (j := 0) (by decide) Q, hQ0]
    exact δσ_self_apply (i := 0) e
  have hγ'2 : X.δ 2 γ' = f := by
    rw [hγ', show X.δ 2 (X.δ 1 Q) = X.δ 1 (X.δ 3 Q) by
      simpa using (δδ_apply (X := X) (i := 1) (j := 2) (by decide) Q).symm, hQ3, hε1]
  have hγ'1 : X.δ 1 γ' = X.δ 1 γ := by
    rw [hγ', show X.δ 1 (X.δ 1 Q) = X.δ 1 (X.δ 2 Q) by
      simpa using (δδ_apply (X := X) (i := 1) (j := 1) (by decide) Q).symm, hQ2]
  -- `P` on `(1, 0', 1', k)`
  obtain ⟨P, hP0, hP1, hP3⟩ := innerFill32 (z0 := γ') (z1 := X.σ 0 e) (z3 := α)
    (by rw [hγ'0]; exact (δσ_self_apply (i := 0) e).symm) (by rw [hγ'2, hα0])
    (by rw [hα1, ← he1]; simpa using δσ_gt_apply (X := X) (i := 1) (j := 0) (by decide) e)
  -- the `4`-simplex on `(0, 1, 0', 1', k)`
  obtain ⟨S, hS0, hS1, hS2, hS4⟩ := innerFill43 (z0 := P) (z1 := X.σ 0 γ') (z2 := Q) (z4 := W)
    (by rw [hP0]; exact (δσ_self_apply (i := 0) γ').symm) (by rw [hP1, hQ0])
    (by rw [hP3, hW0]) (by rw [hγ']; exact δσ_succ_apply (i := 0) _)
    (by rw [hW1, ← hγ'2]; simpa using δσ_gt_apply (X := X) (i := 2) (j := 0) (by decide) γ')
    (by rw [hQ3])
  refine ⟨X.δ 3 S, ?_, ?_, ?_⟩
  · rw [show X.δ 1 (X.δ 3 S) = X.δ 2 (X.δ 1 S) by
      simpa using δδ_apply (X := X) (i := 1) (j := 2) (by decide) S, hS1, ← hγ'1]
    simpa using δσ_gt_apply (X := X) (i := 1) (j := 0) (by decide) γ'
  · rw [show X.δ 2 (X.δ 3 S) = X.δ 2 (X.δ 2 S) by
      simpa using δδ_apply (X := X) (i := 2) (j := 2) (by decide) S, hS2, hQ2]
  · rw [show X.δ 3 (X.δ 3 S) = X.δ 3 (X.δ 4 S) by
      simpa using (δδ_apply (X := X) (i := 3) (j := 3) (by decide) S).symm, hS4, hW3]

/-- **Joyal's special outer horn `Λ[3, 0]`.** -/
theorem joyal3_left {a b c : X _⦋2⦌} (hab : X.δ 1 a = X.δ 1 b) (hac : X.δ 2 a = X.δ 1 c)
    (hbc : X.δ 2 b = X.δ 2 c) (hf : IsInvEdge (X.δ 2 c)) :
    ∃ w : X _⦋3⦌, X.δ 1 w = a ∧ X.δ 2 w = b ∧ X.δ 3 w = c := by
  obtain ⟨I⟩ := hf
  have hY := @joyal3_special _ _ (X.δ 2 c) I.invHomId.simplex I.homInvId.simplex
    I.homInvId.d₂ I.homInvId.d₁ I.invHomId.d₀ I.invHomId.d₁
    (by rw [I.invHomId.d₂, I.homInvId.d₀])
  obtain ⟨Y₂, hY₂1, hY₂2, hY₂3⟩ := hY c rfl
  obtain ⟨Y₃, hY₃1, hY₃2, hY₃3⟩ := hY b hbc
  have hτ0 : ∀ Y : X _⦋3⦌, X.δ 0 (X.δ 0 Y) = X.δ 0 (X.δ 1 Y) := fun Y => by
    simpa using (δδ_apply (X := X) (i := 0) (j := 0) (by decide) Y).symm
  have hτ2 : ∀ Y : X _⦋3⦌, X.δ 2 (X.δ 0 Y) = X.δ 0 (X.δ 3 Y) := fun Y => by
    simpa using (δδ_apply (X := X) (i := 0) (j := 2) (by decide) Y).symm
  obtain ⟨X₁, hX₁0, hX₁2, hX₁3⟩ := innerFill31 (z0 := a) (z2 := X.δ 0 Y₃) (z3 := X.δ 0 Y₂)
    (by rw [hτ0, hY₃1, hab]; exact (δσ_self_apply (i := 0) _).symm)
    (by rw [hτ0, hY₂1, hac]; exact (δσ_self_apply (i := 0) _).symm)
    (by rw [hτ2, hτ2, hY₃3, hY₂3])
  obtain ⟨S, hS0, hS1, hS3, hS4⟩ := innerFill42 (z0 := X₁) (z1 := X.σ 0 a) (z3 := Y₃) (z4 := Y₂)
    (by rw [hX₁0]; exact (δσ_self_apply (i := 0) a).symm) hX₁2 hX₁3
    (by rw [hY₃1, ← hab]; simpa using δσ_gt_apply (X := X) (i := 1) (j := 0) (by decide) a)
    (by rw [hY₂1, ← hac]; simpa using δσ_gt_apply (X := X) (i := 2) (j := 0) (by decide) a)
    (by rw [hY₃3, hY₂3])
  refine ⟨X.δ 2 S, ?_, ?_, ?_⟩
  · rw [show X.δ 1 (X.δ 2 S) = X.δ 1 (X.δ 1 S) by
      simpa using δδ_apply (X := X) (i := 1) (j := 1) (by decide) S, hS1]
    exact δσ_succ_apply (i := 0) a
  · rw [show X.δ 2 (X.δ 2 S) = X.δ 2 (X.δ 3 S) by
      simpa using (δδ_apply (X := X) (i := 2) (j := 2) (by decide) S).symm, hS3, hY₃2]
  · rw [show X.δ 3 (X.δ 2 S) = X.δ 2 (X.δ 4 S) by
      simpa using (δδ_apply (X := X) (i := 2) (j := 3) (by decide) S).symm, hS4, hY₂2]

/-- The special lemma behind `Λ[3, 3]` (mirror image of `joyal3_special`). -/
lemma joyal3_special' {h : X _⦋1⦌} {α β : X _⦋2⦌}
    (hβ0 : X.δ 0 β = h) (hβ1 : X.δ 1 β = X.σ 0 (X.δ 0 h))
    (hα2 : X.δ 2 α = h) (hα1 : X.δ 1 α = X.σ 0 (X.δ 1 h)) (hαβ : X.δ 0 α = X.δ 2 β)
    (γ : X _⦋2⦌) (hγ : X.δ 0 γ = h) :
    ∃ Y : X _⦋3⦌, X.δ 2 Y = X.σ 1 (X.δ 1 γ) ∧ X.δ 1 Y = γ ∧ X.δ 0 Y = β := by
  obtain ⟨W, hW0, hW2, hW3⟩ := innerFill31 (z0 := β) (z2 := X.σ 1 h) (z3 := α)
    (by rw [hβ1]; simpa using (δσ_le_apply (X := X) (i := 0) (j := 0) (by decide) h).symm)
    hαβ.symm
    (by rw [hα2]; exact δσ_succ_apply (i := 1) h)
  set ε := X.δ 1 W with hε
  have hε0 : X.δ 0 ε = h := by
    rw [hε, show X.δ 0 (X.δ 1 W) = X.δ 0 (X.δ 0 W) by
      simpa using δδ_apply (X := X) (i := 0) (j := 0) (by decide) W, hW0, hβ0]
  have hε2 : X.δ 2 ε = X.σ 0 (X.δ 1 h) := by
    rw [hε, show X.δ 2 (X.δ 1 W) = X.δ 1 (X.δ 3 W) by
      simpa using (δδ_apply (X := X) (i := 1) (j := 2) (by decide) W).symm, hW3, hα1]
  have hε1 : X.δ 1 ε = h := by
    rw [hε, show X.δ 1 (X.δ 1 W) = X.δ 1 (X.δ 2 W) by
      simpa using (δδ_apply (X := X) (i := 1) (j := 1) (by decide) W).symm, hW2]
    exact δσ_self_apply (i := 1) h
  set e := X.δ 2 γ with he
  have he0 : X.δ 0 e = X.δ 1 h := by
    rw [he, show X.δ 0 (X.δ 2 γ) = X.δ 1 (X.δ 0 γ) by
      simpa using δδ_apply (X := X) (i := 0) (j := 1) (by decide) γ, hγ]
  obtain ⟨Q, hQ0, hQ1, hQ3⟩ := innerFill32 (z0 := ε) (z1 := γ) (z3 := X.σ 1 e)
    (by rw [hε0, hγ])
    (by
      rw [hε2, ← he0]
      simpa using (δσ_le_apply (X := X) (i := 0) (j := 0) (by decide) e).symm)
    (δσ_self_apply (i := 1) e).symm
  set γ' := X.δ 2 Q with hγ'
  have hγ'2 : X.δ 2 γ' = e := by
    rw [hγ', show X.δ 2 (X.δ 2 Q) = X.δ 2 (X.δ 3 Q) by
      simpa using (δδ_apply (X := X) (i := 2) (j := 2) (by decide) Q).symm, hQ3]
    exact δσ_succ_apply (i := 1) e
  have hγ'0 : X.δ 0 γ' = h := by
    rw [hγ', show X.δ 0 (X.δ 2 Q) = X.δ 1 (X.δ 0 Q) by
      simpa using δδ_apply (X := X) (i := 0) (j := 1) (by decide) Q, hQ0, hε1]
  have hγ'1 : X.δ 1 γ' = X.δ 1 γ := by
    rw [hγ', show X.δ 1 (X.δ 2 Q) = X.δ 1 (X.δ 1 Q) by
      simpa using δδ_apply (X := X) (i := 1) (j := 1) (by decide) Q, hQ1]
  obtain ⟨P, hP0, hP2, hP3⟩ := innerFill31 (z0 := α) (z2 := X.σ 1 e) (z3 := γ')
    (by
      rw [hα1, ← he0]
      simpa using (δσ_le_apply (X := X) (i := 0) (j := 0) (by decide) e).symm)
    (by rw [hα2, hγ'0])
    (by rw [hγ'2]; exact δσ_succ_apply (i := 1) e)
  obtain ⟨S, hS0, hS2, hS3, hS4⟩ := innerFill41 (z0 := W) (z2 := Q) (z3 := X.σ 2 γ') (z4 := P)
    hQ0.symm
    (by
      rw [hW2, ← hγ'0]
      simpa using (δσ_le_apply (X := X) (i := 0) (j := 1) (by decide) γ').symm)
    (by rw [hW3, hP0])
    (by rw [hγ']; exact (δσ_self_apply (i := 2) _).symm)
    (by rw [hQ3, hP2])
    (by rw [hP3]; exact δσ_succ_apply (i := 2) γ')
  refine ⟨X.δ 1 S, ?_, ?_, ?_⟩
  · rw [show X.δ 2 (X.δ 1 S) = X.δ 1 (X.δ 3 S) by
      simpa using (δδ_apply (X := X) (i := 1) (j := 2) (by decide) S).symm, hS3, ← hγ'1]
    simpa using δσ_le_apply (X := X) (i := 1) (j := 1) (by decide) γ'
  · rw [show X.δ 1 (X.δ 1 S) = X.δ 1 (X.δ 2 S) by
      simpa using (δδ_apply (X := X) (i := 1) (j := 1) (by decide) S).symm, hS2, hQ1]
  · rw [show X.δ 0 (X.δ 1 S) = X.δ 0 (X.δ 0 S) by
      simpa using δδ_apply (X := X) (i := 0) (j := 0) (by decide) S, hS0, hW0]

/-- **Joyal's special outer horn `Λ[3, 3]`.** -/
theorem joyal3_right {A B C : X _⦋2⦌} (hAB : X.δ 0 A = X.δ 0 B) (hAC : X.δ 1 A = X.δ 0 C)
    (hBC : X.δ 1 B = X.δ 1 C) (hh : IsInvEdge (X.δ 0 A)) :
    ∃ w : X _⦋3⦌, X.δ 0 w = A ∧ X.δ 1 w = B ∧ X.δ 2 w = C := by
  obtain ⟨I⟩ := hh
  have hY := @joyal3_special' _ _ (X.δ 0 A) I.homInvId.simplex I.invHomId.simplex
    I.invHomId.d₀ I.invHomId.d₁ I.homInvId.d₂ I.homInvId.d₁
    (by rw [I.homInvId.d₀, I.invHomId.d₂])
  obtain ⟨Y₁, hY₁2, hY₁1, hY₁0⟩ := hY A rfl
  obtain ⟨Y₂, hY₂2, hY₂1, hY₂0⟩ := hY B hAB.symm
  have hτ0 : ∀ Y : X _⦋3⦌, X.δ 0 (X.δ 3 Y) = X.δ 2 (X.δ 0 Y) := fun Y => by
    simpa using δδ_apply (X := X) (i := 0) (j := 2) (by decide) Y
  have hτ2 : ∀ Y : X _⦋3⦌, X.δ 2 (X.δ 3 Y) = X.δ 2 (X.δ 2 Y) := fun Y => by
    simpa using δδ_apply (X := X) (i := 2) (j := 2) (by decide) Y
  obtain ⟨X₁, hX₁0, hX₁1, hX₁3⟩ := innerFill32 (z0 := X.δ 3 Y₁) (z1 := X.δ 3 Y₂) (z3 := C)
    (by rw [hτ0, hτ0, hY₁0, hY₂0])
    (by rw [hτ2, hY₁2, ← hAC]; exact δσ_succ_apply (i := 1) _)
    (by rw [hτ2, hY₂2, ← hBC]; exact δσ_succ_apply (i := 1) _)
  obtain ⟨S, hS0, hS1, hS3, hS4⟩ := innerFill42 (z0 := Y₁) (z1 := Y₂) (z3 := X.σ 2 C) (z4 := X₁)
    (by rw [hY₁0, hY₂0])
    (by
      rw [hY₁2, hAC]
      simpa using (δσ_le_apply (X := X) (i := 0) (j := 1) (by decide) C).symm)
    hX₁0.symm
    (by
      rw [hY₂2, hBC]
      simpa using (δσ_le_apply (X := X) (i := 1) (j := 1) (by decide) C).symm)
    hX₁1.symm
    (by rw [hX₁3]; exact δσ_succ_apply (i := 2) C)
  refine ⟨X.δ 2 S, ?_, ?_, ?_⟩
  · rw [show X.δ 0 (X.δ 2 S) = X.δ 1 (X.δ 0 S) by
      simpa using δδ_apply (X := X) (i := 0) (j := 1) (by decide) S, hS0, hY₁1]
  · rw [show X.δ 1 (X.δ 2 S) = X.δ 1 (X.δ 1 S) by
      simpa using δδ_apply (X := X) (i := 1) (j := 1) (by decide) S, hS1, hY₂1]
  · rw [show X.δ 2 (X.δ 2 S) = X.δ 2 (X.δ 3 S) by
      simpa using (δδ_apply (X := X) (i := 2) (j := 2) (by decide) S).symm, hS3]
    exact δσ_self_apply (i := 2) C

end Joyal3

section Joyal3Horns

variable {X : SSet.{u}}

/-- Faces of a horn `Λ[n + 2, i]` have matching faces. -/
lemma horn_faces_compat {n : ℕ} {i : Fin (n + 3)} (φ : (Λ[n + 2, i] : SSet.{u}) ⟶ X)
    (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (yonedaEquiv (horn.ι i j hj ≫ φ)) =
      X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (yonedaEquiv (horn.ι i k hk ≫ φ)) := by
  have := (horn.IsCompatible.of_hom φ) j k hj hk hjk
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact this

/-- Gluing a simplex to a horn from its faces (any dimension). -/
lemma horn_eq_of_faces {n : ℕ} {i : Fin (n + 2)} (φ : (Λ[n + 1, i] : SSet.{u}) ⟶ X)
    (s : X _⦋n + 1⦌) (hs : ∀ j (hj : j ≠ i), X.δ j s = yonedaEquiv (horn.ι i j hj ≫ φ)) :
    φ = Λ[n + 1, i].ι ≫ yonedaEquiv.symm s := by
  apply horn.hom_ext'
  intro j hj
  rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hs j hj, Equiv.symm_apply_apply]

/-- Edges of a face of a horn of the core are invertible. -/
lemma isInvEdge_horn_face {n : ℕ} {i : Fin (n + 2)}
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (core X : SSet.{u}))
    (j : Fin (n + 2)) (hj : j ≠ i) (g : ⦋1⦌ ⟶ ⦋n⦌) :
    IsInvEdge (X.map g.op (yonedaEquiv (horn.ι i j hj ≫ σ₀ ≫ (core X).ι))) := by
  rw [← Category.assoc, yonedaEquiv_comp]
  exact (yonedaEquiv (horn.ι i j hj ≫ σ₀)).2 g

variable [X.Quasicategory]

/-- **Joyal's special outer horn `Λ[3, 0]`** (horn form): a horn `Λ[3, 0] ⟶ X` whose edge
`0 → 1` is invertible extends to `Δ[3]`. -/
theorem joyal_hornFilling_three_zero (σ₀ : (Λ[3, 0] : SSet.{u}) ⟶ X)
    (hf : IsInvEdge (X.δ 2 (yonedaEquiv (horn.ι 0 3 (by decide) ≫ σ₀)))) :
    ∃ σ : Δ[3] ⟶ X, σ₀ = Λ[3, 0].ι ≫ σ := by
  have hc := horn_faces_compat σ₀
  obtain ⟨w, h1, h2, h3⟩ := joyal3_left (hc 1 2 (by decide) (by decide) (by decide))
    (hc 1 3 (by decide) (by decide) (by decide)) (hc 2 3 (by decide) (by decide) (by decide)) hf
  refine ⟨yonedaEquiv.symm w, horn_eq_of_faces σ₀ w fun j hj => ?_⟩
  fin_cases j
  · exact absurd rfl hj
  · exact h1
  · exact h2
  · exact h3

/-- **Joyal's special outer horn `Λ[3, 3]`** (horn form): a horn `Λ[3, 3] ⟶ X` whose edge
`2 → 3` is invertible extends to `Δ[3]`. -/
theorem joyal_hornFilling_three_three (σ₀ : (Λ[3, 3] : SSet.{u}) ⟶ X)
    (hh : IsInvEdge (X.δ 0 (yonedaEquiv (horn.ι 3 0 (by decide) ≫ σ₀)))) :
    ∃ σ : Δ[3] ⟶ X, σ₀ = Λ[3, 3].ι ≫ σ := by
  have hc := horn_faces_compat σ₀
  obtain ⟨w, h0, h1, h2⟩ := joyal3_right (hc 0 1 (by decide) (by decide) (by decide))
    (hc 0 2 (by decide) (by decide) (by decide)) (hc 1 2 (by decide) (by decide) (by decide)) hh
  refine ⟨yonedaEquiv.symm w, horn_eq_of_faces σ₀ w fun j hj => ?_⟩
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact absurd rfl hj

/-- **The dimension-`3` part of the residual holds**: outer horns `Λ[3, 0]`, `Λ[3, 3]` of the
core extend in `X`. -/
theorem core_outerHornFilling_three {i : Fin 4} (hi : i = 0 ∨ i = Fin.last 3)
    (σ₀ : (Λ[3, i] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ τ : Δ[3] ⟶ X, Λ[3, i].ι ≫ τ = σ₀ ≫ (core X).ι := by
  rcases hi with rfl | rfl
  · obtain ⟨σ, hσ⟩ := joyal_hornFilling_three_zero (σ₀ ≫ (core X).ι)
      (isInvEdge_horn_face σ₀ 3 (by decide) (SimplexCategory.δ 2))
    exact ⟨σ, hσ.symm⟩
  · obtain ⟨σ, hσ⟩ := joyal_hornFilling_three_three (σ₀ ≫ (core X).ι)
      (isInvEdge_horn_face σ₀ 0 (by decide) (SimplexCategory.δ 0))
    exact ⟨σ, hσ.symm⟩

/-- **The remaining residual**: special outer horns of dimension `≥ 4` with values in the core
extend in `X`. Not proved here. -/
def CoreOuterHornsFillFour (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 5)), (i = 0 ∨ i = Fin.last (n + 4)) →
    ∀ σ₀ : (Λ[n + 4, i] : SSet.{u}) ⟶ (core X : SSet.{u}),
      ∃ τ : Δ[n + 4] ⟶ X, Λ[n + 4, i].ι ≫ τ = σ₀ ≫ (core X).ι

/-- Dimension `3` of `CoreOuterHornsFill` is proved, so the residual is exactly the part of
dimension `≥ 4`. -/
theorem coreOuterHornsFill_iff_four : CoreOuterHornsFill X ↔ CoreOuterHornsFillFour X := by
  constructor
  · intro h n i hi σ₀
    exact h (n + 1) i hi σ₀
  · intro h n i hi σ₀
    cases n with
    | zero => exact core_outerHornFilling_three hi σ₀
    | succ n => exact h n i hi σ₀

/-- **Reduction of Joyal's theorem to outer horns of dimension `≥ 4`.** For a quasicategory `X`,
the core is a Kan complex iff its special outer horns of dimension `≥ 4` extend in `X`. -/
theorem kanComplex_core_iff_four : KanComplex (core X : SSet.{u}) ↔ CoreOuterHornsFillFour X :=
  kanComplex_core_iff.trans coreOuterHornsFill_iff_four

end Joyal3Horns

/-! ### Two-dimensional consequences of the hypothesis -/

section Thin

variable {X : SSet.{u}} [X.Quasicategory]

omit [X.Quasicategory] in
/-- Under the hypothesis, **parallel edges are homotopic**: a comparison cell in the
contractible `Hom^L_X(x, y)` is a `CompStruct p (id y) q`. -/
theorem homotopicL_of_maps (h : EmptyOrContractibleMaps X) {x y : X _⦋0⦌} (p q : Edge x y) :
    Nonempty (Edge.CompStruct p (Edge.id y) q) := by
  have hc : AllSpheresFill (LMap X x y) :=
    allSpheresFill_iff.2 ((h x y).resolve_left fun he => he.false ((lmapZeroEquivEdge x y).symm p))
  obtain ⟨α⟩ := (comparison_unique hc ((lmapZeroEquivEdge x y).symm p)
    ((lmapZeroEquivEdge x y).symm q)).1
  have e1 := congrArg Subtype.val α.face1
  have e0 := congrArg Subtype.val α.face0
  have hd0 := α.simplex.2.2
  change X.map (shiftHom (SimplexCategory.δ 1)).op α.simplex.1 = p.edge at e1
  change X.map (shiftHom (SimplexCategory.δ 0)).op α.simplex.1 = q.edge at e0
  rw [shiftHom_δ] at e1 e0
  refine ⟨Edge.CompStruct.mk (α.simplex.1 : X _⦋2⦌) e1 ?_ e0⟩
  change X.δ 0 (α.simplex.1 : X _⦋2⦌) = X.σ 0 y
  rw [show X.δ 0 (α.simplex.1 : X _⦋2⦌) = _ from hd0]
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by ext i; fin_cases i <;> rfl]
  rfl

/-- Under the hypothesis the homotopy category is **thin**: parallel morphisms are equal. -/
theorem hoHom_eq_of_maps (h : EmptyOrContractibleMaps X) {x y : X _⦋0⦌} (p q : Edge x y) :
    hoHom p = hoHom q := by
  obtain ⟨c⟩ := homotopicL_of_maps h p q
  rw [← hoHom_comp c, hoHom_id, Category.comp_id]

/-- Under the hypothesis **every triangle bounds**: any three edges with matching vertices are the
faces of a `2`-simplex (the `2`-dimensional sphere-filling property). -/
theorem compStruct_of_maps (h : EmptyOrContractibleMaps X) {x y z : X _⦋0⦌} (f : Edge x y)
    (g : Edge y z) (k : Edge x z) : Nonempty (Edge.CompStruct f g k) := by
  obtain ⟨k', ⟨c⟩⟩ := exists_compStruct_inner f g
  exact nonempty_compStruct_iff.2 ((hoHom_comp c).trans (hoHom_eq_of_maps h k' k))

/-- Under the hypothesis an edge is invertible iff there is an edge back. -/
theorem isInvEdge_iff_exists_reverse (h : EmptyOrContractibleMaps X) {x y : X _⦋0⦌}
    (e : Edge x y) : IsInvEdge e.edge ↔ Nonempty (Edge y x) := by
  constructor
  · rintro ⟨I⟩
    exact ⟨I.inv.ofEq e.tgt_eq e.src_eq⟩
  · rintro ⟨r⟩
    obtain ⟨c₁⟩ := compStruct_of_maps h e r (Edge.id x)
    obtain ⟨c₂⟩ := compStruct_of_maps h r e (Edge.id y)
    exact ⟨(Edge.InvStruct.mk r c₁ c₂).ofEq rfl⟩

end Thin

/-! ### Components -/

section Components

variable {K : SSet.{u}}

/-- The (simplicial) **component** of a vertex `x`: simplices all of whose vertices lie in the
`π₀`-class of `x`. -/
def compSub (x : K _⦋0⦌) : K.Subcomplex where
  obj m := {s | ∀ k, π₀.mk (K.map (SimplexCategory.const ⦋0⦌ m.unop k).op s) = π₀.mk x}
  map {m m'} f s hs k := by
    change π₀.mk (K.map _ (K.map f.unop.op s)) = _
    rw [mapmap, SimplexCategory.const_comp]
    exact hs _

/-- The component as a simplicial set. -/
abbrev Comp (x : K _⦋0⦌) : SSet.{u} := (compSub x).toSSet

lemma mem_compSub_zero {x v : K _⦋0⦌} :
    v ∈ (compSub x).obj (op ⦋0⦌) ↔ π₀.mk v = π₀.mk x := by
  constructor
  · intro h
    have := h 0
    rwa [map_const_zero_zero] at this
  · intro h k
    change Fin 1 at k
    rw [Fin.fin_one_eq_zero k]
    change π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = _
    rw [map_const_zero_zero]; exact h

/-- The base vertex of `Comp x`. -/
def compBase (x : K _⦋0⦌) : (Comp x) _⦋0⦌ := ⟨x, mem_compSub_zero.2 rfl⟩

/-- An edge between two vertices of the class of `x` lies in the component. -/
lemma edge_mem_compSub {x : K _⦋0⦌} (e : K _⦋1⦌) (h1 : π₀.mk (K.δ 1 e) = π₀.mk x)
    (h0 : π₀.mk (K.δ 0 e) = π₀.mk x) : e ∈ (compSub x).obj (op ⦋1⦌) := by
  intro k
  change Fin 2 at k
  fin_cases k
  · change π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) = _
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by ext i; fin_cases i; rfl]
    exact h1
  · change π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) = _
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by ext i; fin_cases i; rfl]
    exact h0

/-- **Components of a Kan complex are Kan.** -/
theorem kanComplex_comp [KanComplex K] (x : K _⦋0⦌) : KanComplex (Comp x) := by
  apply kanComplex_of_hornFilling
  intro n i σ₀
  cases n with
  | zero => exact hornFilling_one σ₀
  | succ n =>
    obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (σ₀ ≫ (compSub x).ι)
    have hmem : Subcomplex.range τ ≤ compSub x := by
      rintro m _ ⟨s, rfl⟩ k
      rw [← NatTrans.naturality_apply τ]
      have ht : (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop k).op s ∈
          (Λ[n + 2, i]).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]; trivial
      have := congrArg (fun φ => φ.app (op ⦋0⦌) ⟨_, ht⟩) hτ
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at this
      change _ = τ.app _ ((Δ[n + 2] : SSet.{u}).map _ s) at this
      rw [← this]
      exact mem_compSub_zero.1 (σ₀.app _ ⟨_, ht⟩).2
    refine ⟨Subcomplex.lift τ hmem, ?_⟩
    rw [← cancel_mono (compSub x).ι, Category.assoc, Subcomplex.lift_ι, hτ]

/-- Vertices of a simplex of `Hom^L_K(a, b)` are `a` and `b`. -/
lemma lmap_vertex_cases {a b : K _⦋0⦌} {m : ℕ} (w : K _⦋m + 1⦌)
    (h0 : K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op w = a)
    (h1 : K.map (SimplexCategory.δ (n := m) 0).op w = K.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op b)
    (k : Fin (m + 2)) :
    K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k).op w = a ∨
      K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k).op w = b := by
  induction k using Fin.cases with
  | zero => exact Or.inl h0
  | succ j =>
    right
    have e : SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.succ =
        SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ SimplexCategory.δ 0 := by
      ext i; fin_cases i; rfl
    rw [e, ← mapmap, h1, mapmap, toZero_eq (_ ≫ _) (𝟙 _), op_id, K.map_id]
    rfl

/-- **The hypothesis passes to components.** -/
theorem comp_emptyOrContractibleMaps (h : EmptyOrContractibleMaps K) (x : K _⦋0⦌) :
    EmptyOrContractibleMaps (Comp x) := by
  intro a b
  by_cases hne : Nonempty ((LMap (Comp x) a b) _⦋0⦌)
  · right
    rcases h a.1 b.1 with he | hc
    · exact (he.false ((lmapMap (compSub x).ι a b).app _ hne.some)).elim
    · have := lmapMap_mono (compSub x).ι a b
      rw [← allSpheresFill_iff] at hc ⊢
      refine allSpheresFill_of_full (lmapMap (compSub x).ι a b) (fun m s _ => ?_) hc hne
      have hmem : (s.1 : K _⦋m + 1 + 1⦌) ∈ (compSub x).obj (op ⦋m + 1 + 1⦌) := by
        intro k
        rcases lmap_vertex_cases (K := K) (a := a.1) (b := b.1) (m := m + 1) s.1 s.2.1 s.2.2 k with hk | hk
        · rw [hk]; exact mem_compSub_zero.1 a.2
        · rw [hk]; exact mem_compSub_zero.1 b.2
      exact ⟨⟨⟨s.1, hmem⟩, Subtype.ext s.2.1, Subtype.ext s.2.2⟩, rfl⟩
  · left
    exact not_nonempty_iff.1 hne

/-- **Components are contractible Kan complexes.** For a Kan complex with empty or contractible
mapping spaces, the component of every vertex satisfies `IsContractibleKan` (every sphere bounds;
not topological contractibility). -/
theorem isContractibleKan_comp [KanComplex K] (h : EmptyOrContractibleMaps K) (x : K _⦋0⦌) :
    IsContractibleKan (Comp x) := by
  have := kanComplex_comp x
  refine isContractibleKan_of_connected (comp_emptyOrContractibleMaps h x) (compBase x)
    (fun a b => ?_)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_eq
    ((mem_compSub_zero.1 a.2).trans (mem_compSub_zero.1 b.2).symm)
  have hmem := edge_mem_compSub (x := x) e.edge (by rw [e.src_eq]; exact mem_compSub_zero.1 a.2)
    (by rw [e.tgt_eq]; exact mem_compSub_zero.1 b.2)
  exact ⟨(lmapZeroEquivEdge a b).symm
    (Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))⟩

end Components

/-! ### The core of a quasicategory: components and their realizations -/

section CoreComponents

open NaturalCoherence NaturalCoherence.Geometric NaturalCoherence.HomotopyDiagonal
  NaturalCoherence.SingularRelHomotopy NaturalCoherence.SingularLoops

variable {X : SSet.{u}} [X.Quasicategory]

/-- **Components of the core satisfy `IsContractibleKan`**, for a quasicategory with empty or contractible
mapping spaces, given the residual special outer horns of dimension `≥ 3`
(equivalently, by `kanComplex_core_iff`, given that the core is Kan). -/
theorem core_comp_isContractibleKan (hres : CoreOuterHornsFill X) (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{u}) _⦋0⦌) : IsContractibleKan (Comp x) := by
  have := kanComplex_core_iff.2 hres
  exact isContractibleKan_comp (core_emptyOrContractibleMaps h) x

/-- **Realized components (Kan-test form).** If `C` is a Kan complex in which every sphere
bounds, then so is `Sing |C|` (`IsContractibleKan`). This is not topological contractibility of
`|C|`. -/
theorem realization_isContractibleKan {C : SSet.{u}} (hC : IsContractibleKan C) :
    IsContractibleKan (TopCat.toSSet.obj (SSet.toTop.obj C)) := by
  have := hC.kanComplex
  rw [← allSpheresFill_iff]
  intro m b
  exact realization_spheres_extend (fun b' => allSpheresFill_iff.2 hC m b') b

/-- **Realized core components.** For a quasicategory `X` with empty or contractible mapping
spaces and the residual outer horns, `Sing |C|` is a contractible Kan complex for the component
`C` of every vertex of the core: every sphere `∂Δ[m] ⟶ Sing |C|`, `m ≥ 0`, bounds. -/
theorem core_comp_realization_isContractibleKan (hres : CoreOuterHornsFill X)
    (h : EmptyOrContractibleMaps X) (x : (core X : SSet.{u}) _⦋0⦌) :
    IsContractibleKan (TopCat.toSSet.obj (SSet.toTop.obj (Comp x))) :=
  realization_isContractibleKan (core_comp_isContractibleKan hres h x)

/-- **Topological form.** Every continuous `Δⁿ⁺¹ → |C|`, `C` a core component, with boundary at a
point is null-homotopic relative to the boundary. -/
theorem core_comp_realization_nullRel {X : SSet.{0}} [X.Quasicategory] (hres : CoreOuterHornsFill X)
    (h : EmptyOrContractibleMaps X) (x : (core X : SSet.{0}) _⦋0⦌) (n : ℕ)
    (t₀ : SSet.toTop.obj (Comp x))
    (f : (TopCat.toSSet.obj (SSet.toTop.obj (Comp x))).PtSimplex (n + 1) (pt t₀)) :
    Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) := by
  have := kanComplex_core_iff.2 hres
  have := kanComplex_comp x
  exact realization_nullRel (comp_emptyOrContractibleMaps (core_emptyOrContractibleMaps h) x) n t₀ f

/-- The theorem `core_realization_nullRel` of STATUS section 39 with `KanComplex (core X)` replaced by the residual. -/
theorem core_realization_nullRel' {X : SSet.{0}} [X.Quasicategory] (hres : CoreOuterHornsFill X)
    (h : EmptyOrContractibleMaps X) (n : ℕ) (t₀ : SSet.toTop.obj (core X : SSet.{0}))
    (f : (TopCat.toSSet.obj (SSet.toTop.obj (core X : SSet.{0}))).PtSimplex (n + 1) (pt t₀)) :
    Nonempty ((cont f.map).HomotopyRel (ContinuousMap.const _ t₀) (boundarySet (n + 1))) := by
  have := kanComplex_core_iff.2 hres
  exact core_realization_nullRel h n t₀ f

end CoreComponents

/-! ### An unconditional instance: nerves of preorders -/

section NerveResidual

open PosetCore

variable {P : Type u} [Preorder P]

lemma nerve_obj_eq_vertex {A : SSet.{u}} (f : A ⟶ nerve P) {n : ℕ} (s : A _⦋n⦌)
    (k : Fin (n + 1)) :
    (f.app _ s).obj k = (f.app _ (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op s)).obj 0 := by
  rw [NatTrans.naturality_apply]
  rfl

/-- Maps into the nerve of a preorder are determined by their values on vertices. -/
lemma nerve_hom_ext {A : SSet.{u}} (f g : A ⟶ nerve P)
    (h : ∀ v : A _⦋0⦌, (f.app _ v).obj 0 = (g.app _ v).obj 0) : f = g := by
  ext m s k
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ n =>
  exact (nerve_obj_eq_vertex f s k).trans ((h _).trans (nerve_obj_eq_vertex g s k).symm)

/-- **Every horn of dimension `≥ 3` in the nerve of a preorder extends** (it contains all edges,
and a simplex of the nerve is a monotone sequence of vertices). -/
theorem nerve_horn_extends {n : ℕ} {i : Fin (n + 4)} (σ₀ : (Λ[n + 3, i] : SSet.{u}) ⟶ nerve P) :
    ∃ τ : Δ[n + 3] ⟶ nerve P, Λ[n + 3, i].ι ≫ τ = σ₀ := by
  let vtx : Fin (n + 4) → (Λ[n + 3, i] : SSet.{u}) _⦋0⦌ := fun k =>
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 3⦌ k), by
      rw [horn_obj_zero]; trivial⟩
  let v : Fin (n + 4) → P := fun k => (σ₀.app _ (vtx k)).obj 0
  have hv : Monotone v := by
    intro a b hab
    let e : (Λ[n + 3, i] : SSet.{u}) _⦋1⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab), by
        rw [horn_obj_eq_univ i 1 (by omega)]; trivial⟩
    have hle := nerve_mono (σ₀.app _ e) (show (0 : Fin 2) ≤ 1 by decide)
    rw [nerve_obj_eq_vertex σ₀ e 0, nerve_obj_eq_vertex σ₀ e 1] at hle
    have h0 : (Λ[n + 3, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = vtx a :=
      Subtype.ext (by
        apply stdSimplex.objEquiv.injective
        ext j; fin_cases j; rfl)
    have h1 : (Λ[n + 3, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = vtx b :=
      Subtype.ext (by
        apply stdSimplex.objEquiv.injective
        ext j; fin_cases j; rfl)
    rw [h0, h1] at hle
    exact hle
  refine ⟨yonedaEquiv.symm (hv.functor : (nerve P) _⦋n + 3⦌), nerve_hom_ext _ _ fun t => ?_⟩
  have ht : t = vtx ((stdSimplex.objEquiv t.1).toOrderHom 0) := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext j; fin_cases j; rfl
  rw [ht]
  rfl

/-- **The residual holds for nerves of preorders**, so the core of a preorder nerve is Kan. -/
theorem nerve_coreOuterHornsFill : CoreOuterHornsFill (nerve P) := fun _ _ _ σ₀ =>
  nerve_horn_extends (σ₀ ≫ (core (nerve P)).ι)

instance kanComplex_core_nerve : KanComplex (core (nerve P) : SSet.{u}) :=
  kanComplex_core_iff.2 nerve_coreOuterHornsFill

/-- **Unconditional instance of the chain.** For any preorder `P` (not necessarily antisymmetric),
every component `C` of the core of `nerve P` satisfies `IsContractibleKan`, and so does
`Sing |C|` (Kan-test sense; not topological contractibility). -/
theorem nerve_core_comp_contractible (x : (core (nerve P) : SSet.{u}) _⦋0⦌) :
    IsContractibleKan (Comp x) ∧ IsContractibleKan (TopCat.toSSet.obj (SSet.toTop.obj (Comp x))) :=
  ⟨core_comp_isContractibleKan nerve_coreOuterHornsFill (nerve_emptyOrContractibleMaps P) x,
    core_comp_realization_isContractibleKan nerve_coreOuterHornsFill
      (nerve_emptyOrContractibleMaps P) x⟩

end NerveResidual

/-! ### Conditional tower obstruction -/

section Tower

open NaturalCoherence NaturalCoherence.ActualSpheres NaturalCoherence.SphereQuotient
  NaturalCoherence.Geometric

/-- **Conditional tower obstruction.** Let `F : ℕ ⥤ SSet` be a tower with a cocone `c` (e.g. a
candidate `K∞` with its stage maps). If the cocone point has empty or contractible mapping spaces,
no stage carries a sphere `Sing Sⁿ⁺¹` that the cocone point retracts onto. This is conditional
on the hypothesis for `c.pt`; no antisymmetry is used and nothing is claimed about the existence
of a `K∞` satisfying it. -/
theorem tower_no_sphere_retract {F : ℕ ⥤ SSet.{0}} (c : Limits.Cocone F)
    (h : EmptyOrContractibleMaps c.pt) (k n : ℕ) (s : TopCat.toSSet.obj (SphT n) ⟶ F.obj k)
    (r : c.pt ⟶ TopCat.toSSet.obj (SphT n)) (hsr : s ≫ c.ι.app k ≫ r = 𝟙 _) : False :=
  not_retract_sphere_of_maps h n (s ≫ c.ι.app k) r (by rw [Category.assoc]; exact hsr)

/-- The same obstruction through the core of the cocone point. -/
theorem tower_core_no_sphere_retract {F : ℕ ⥤ SSet.{0}} (c : Limits.Cocone F)
    (h : EmptyOrContractibleMaps c.pt) (k n : ℕ) (s : TopCat.toSSet.obj (SphT n) ⟶ F.obj k)
    (φ : F.obj k ⟶ (core c.pt : SSet.{0})) (r : (core c.pt : SSet.{0}) ⟶ TopCat.toSSet.obj (SphT n))
    (hsr : s ≫ φ ≫ r = 𝟙 _) : False :=
  core_not_retract_sphere h n (s ≫ φ) r (by rw [Category.assoc]; exact hsr)

/-- **Conditional tower statement.** If the cocone point of a tower is a quasicategory with empty or
contractible mapping spaces, and the residual special outer horns of its core fill, then every
component `C` of its core satisfies `IsContractibleKan`, as does `Sing |C|` (Kan-test sense, not
topological contractibility), the homotopy category is thin (parallel edges are homotopic), and no stage carries a sphere
retract. -/
theorem tower_conditional {F : ℕ ⥤ SSet.{0}} (c : Limits.Cocone F) [c.pt.Quasicategory]
    (hres : CoreOuterHornsFill c.pt) (h : EmptyOrContractibleMaps c.pt) :
    (∀ x : (core c.pt : SSet.{0}) _⦋0⦌, IsContractibleKan (Comp x) ∧
        IsContractibleKan (TopCat.toSSet.obj (SSet.toTop.obj (Comp x)))) ∧
      (∀ (x y : c.pt _⦋0⦌) (p q : Edge x y), hoHom p = hoHom q) ∧
      (∀ (k n : ℕ) (s : TopCat.toSSet.obj (SphT n) ⟶ F.obj k)
        (r : c.pt ⟶ TopCat.toSSet.obj (SphT n)), s ≫ c.ι.app k ≫ r ≠ 𝟙 _) :=
  ⟨fun x => ⟨core_comp_isContractibleKan hres h x, core_comp_realization_isContractibleKan hres h x⟩,
    fun _ _ p q => hoHom_eq_of_maps h p q,
    fun k n s r hsr => tower_no_sphere_retract c h k n s r hsr⟩

end Tower

end NaturalCoherence.QuasiCore
