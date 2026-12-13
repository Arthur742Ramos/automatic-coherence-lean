import NaturalCoherence.Obstruction
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Strict versus ordinary naturality

* `OrdNatOp A S`: operations natural with respect to **all** simplicial maps between the
  underlying simplicial sets of chosen Kan complexes (ordinary naturality), as opposed to
  `NatOp A S`, natural only for strict (filler-preserving) maps.
* `OrdNatOp.equiv`: ordinarily natural operations are exactly the precompositions `x ↦ s ≫ x`
  with a map `s : S ⟶ A` of shapes.  The proof doubles `U F A` along `A` and uses that `SSet` is
  adhesive (a pushout along a monomorphism is a pullback).
* `exists_ordinaryHornFiller_iff`: an ordinarily natural filler of the horn `Λ[n+1, i]` exists iff
  the horn inclusion `Λ[n+1, i] ⟶ Δ[n+1]` has a retraction, whereas a strictly natural filler
  always exists (`strictHornFiller`: the chosen filler).
* `horn_two_one_not_retract`: the inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` has no retraction; hence
  (`not_exists_ordinaryFiller_horn_two_one`) the inner `2`-horn has a strictly natural filler but no
  ordinarily natural one (`strict_not_ordinary_horn_two_one`).
* `horn_not_retract`, `horn_one_retract`, `exists_horn_retract_iff`: in general `Λ[n + 1, i]` is a
  retract of `Δ[n + 1]` iff `n = 0`; so (`exists_ordinaryHornFiller_iff_eq_zero`) a horn has an
  ordinarily natural filler iff it has dimension `1`, and `strict_not_ordinary_horn` separates
  strict from ordinary naturality for every horn of dimension `≥ 2`.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

variable {A S : SSet.{u}}

/-- An operation natural with respect to all simplicial maps between chosen Kan complexes. -/
structure OrdNatOp (A S : SSet.{u}) : Type (u + 1) where
  /-- The value at a chosen Kan complex and an input. -/
  op : ∀ (K : ChosenKan.{u}) (_ : A ⟶ K.X), S ⟶ K.X
  /-- Ordinary naturality: compatibility with every simplicial map `K.X ⟶ L.X`. -/
  nat : ∀ (K L : ChosenKan.{u}) (f : K.X ⟶ L.X) (x : A ⟶ K.X), op L (x ≫ f) = op K x ≫ f

namespace OrdNatOp

@[ext]
lemma ext' {φ ψ : OrdNatOp A S} (h : ∀ K x, φ.op K x = ψ.op K x) : φ = ψ := by
  cases φ; cases ψ; congr; funext K x; exact h K x

/-- Ordinary naturality implies strict naturality. -/
def toNatOp (ω : OrdNatOp A S) : NatOp A S :=
  ⟨ω.op, fun K L f x => ω.nat K L f.hom x⟩

/-- Precomposition with a map of shapes is ordinarily natural. -/
def ofHom (s : S ⟶ A) : OrdNatOp A S :=
  ⟨fun _ x => s ≫ x, fun _ _ _ _ => (Category.assoc _ _ _).symm⟩

/-- **Ordinarily natural operations factor through the input.** -/
theorem exists_factor (ω : OrdNatOp A S) : ∃ s : S ⟶ A, ∀ K x, ω.op K x = s ≫ x := by
  set σ := ω.op (free A) (unit A)
  let D := pushout (unit A) (unit A)
  have hpb : IsPullback (unit A) (unit A) (pushout.inl _ _) (pushout.inr _ _) :=
    Adhesive.isPullback_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)
  have e : σ ≫ pushout.inl (unit A) (unit A) = σ ≫ pushout.inr (unit A) (unit A) := by
    have h₁ := ω.nat (free A) (free D) (pushout.inl _ _ ≫ unit D) (unit A)
    have h₂ := ω.nat (free A) (free D) (pushout.inr _ _ ≫ unit D) (unit A)
    rw [← Category.assoc, pushout.condition, Category.assoc, h₂] at h₁
    exact (cancel_mono (unit D)).1 (by simpa only [Category.assoc] using h₁.symm)
  obtain ⟨s, hs⟩ : ∃ s, s ≫ unit A = σ := ⟨hpb.lift σ σ e, hpb.lift_fst _ _ _⟩
  refine ⟨s, fun K x => ?_⟩
  have := ω.nat (free A) K (lift K x).hom (unit A)
  rw [unit_lift] at this
  rw [this]
  change σ ≫ _ = _
  rw [← hs, Category.assoc, unit_lift]

lemma factor_unique {s s' : S ⟶ A} (h : ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X), s ≫ x = s' ≫ x) :
    s = s' :=
  (cancel_mono (unit A)).1 (h (free A) (unit A))

/-- **Ordinarily natural operations are exactly maps of shapes `S ⟶ A`.** -/
noncomputable def equiv (A S : SSet.{u}) : OrdNatOp A S ≃ (S ⟶ A) where
  toFun ω := ω.exists_factor.choose
  invFun := ofHom
  left_inv ω := OrdNatOp.ext' fun K x => (ω.exists_factor.choose_spec K x).symm
  right_inv s := factor_unique fun K x => ((ofHom s).exists_factor.choose_spec K x).symm

end OrdNatOp

/-! ### Horn fillers -/

/-- The chosen filler is a strictly natural filler of every horn. -/
def strictHornFiller (n : ℕ) (i : Fin (n + 2)) : NatOp (Λ[n + 1, i] : SSet.{u}) Δ[n + 1] :=
  ⟨fun K x => K.fill x, fun _ _ f x => (f.strict x).symm⟩

lemma strictHornFiller_spec (n : ℕ) (i : Fin (n + 2)) (K : ChosenKan.{u})
    (x : (Λ[n + 1, i] : SSet.{u}) ⟶ K.X) : Λ[n + 1, i].ι ≫ (strictHornFiller n i).op K x = x :=
  K.fill_spec x

/-- **An ordinarily natural horn filler is a retraction of the horn inclusion.** -/
theorem exists_ordinaryHornFiller_iff (n : ℕ) (i : Fin (n + 2)) :
    (∃ ω : OrdNatOp (Λ[n + 1, i] : SSet.{u}) Δ[n + 1],
        ∀ K x, Λ[n + 1, i].ι ≫ ω.op K x = x) ↔
      ∃ r : Δ[n + 1] ⟶ (Λ[n + 1, i] : SSet.{u}), Λ[n + 1, i].ι ≫ r = 𝟙 _ := by
  constructor
  · rintro ⟨ω, hω⟩
    obtain ⟨s, hs⟩ := ω.exists_factor
    refine ⟨s, (cancel_mono (unit _)).1 ?_⟩
    rw [Category.assoc, ← hs, hω, Category.id_comp]
  · rintro ⟨r, hr⟩
    exact ⟨OrdNatOp.ofHom r, fun K x => by
      change Λ[n + 1, i].ι ≫ r ≫ x = x
      rw [← Category.assoc, hr, Category.id_comp]⟩

/-- **The inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` has no retraction.** -/
theorem horn_two_one_not_retract :
    ¬ ∃ r : Δ[2] ⟶ (Λ[2, 1] : SSet.{u}), Λ[2, 1].ι ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  let g : Δ[2] ⟶ Δ[2] := r ≫ Λ[2, 1].ι
  have hvert : ∀ v : (Δ[2] : SSet.{u}) _⦋0⦌, g.app _ v = v := by
    intro v
    have hv : v ∈ (horn.{u} 2 1).obj (Opposite.op ⦋0⦌) := by
      rw [horn_obj_zero]; trivial
    change (Λ[2, 1].ι ≫ r ≫ Λ[2, 1].ι).app _ ⟨v, hv⟩ = v
    rw [← Category.assoc, hr, Category.id_comp]
    rfl
  let e : (Δ[2] : SSet.{u}) _⦋1⦌ :=
    (stdSimplex.objEquiv (m := Opposite.op ⦋1⦌)).symm (SimplexCategory.δ 1)
  have he : g.app _ e = e := by
    apply stdSimplex.ext
    intro k
    have h₁ := hvert ((Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op e)
    have h₂ := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op e
    have h₃ := congrArg (fun x : (Δ[2] : SSet.{u}) _⦋0⦌ => x 0) (h₂.symm.trans h₁)
    simp only [stdSimplex.map_apply] at h₃
    exact h₃
  have hmem : g.app _ e ∈ (horn.{u} 2 1).obj (Opposite.op ⦋1⦌) := (r.app _ e).2
  rw [he] at hmem
  exact (objEquiv_symm_δ_notMem_horn_iff.{u} (n := 1) 1 1).2 rfl hmem

/-- **No ordinarily natural filler of the inner `2`-horn.** -/
theorem not_exists_ordinaryFiller_horn_two_one :
    ¬ ∃ ω : OrdNatOp (Λ[2, 1] : SSet.{u}) Δ[2], ∀ K x, Λ[2, 1].ι ≫ ω.op K x = x :=
  fun h => horn_two_one_not_retract ((exists_ordinaryHornFiller_iff 1 1).1 h)

/-- **Strict versus ordinary naturality.** The inner `2`-horn has a strictly natural filler
(the chosen filler), and no strictly natural filler of it is ordinarily natural. -/
theorem strict_not_ordinary_horn_two_one :
    (∀ (K : ChosenKan.{u}) (x : (Λ[2, 1] : SSet.{u}) ⟶ K.X),
        Λ[2, 1].ι ≫ (strictHornFiller 1 1).op K x = x) ∧
      ∀ ω : NatOp (Λ[2, 1] : SSet.{u}) Δ[2], (∀ K x, Λ[2, 1].ι ≫ ω.op K x = x) →
        ¬ ∃ ω' : OrdNatOp (Λ[2, 1] : SSet.{u}) Δ[2], ω'.toNatOp = ω := by
  refine ⟨strictHornFiller_spec 1 1, fun ω hω ⟨ω', hω'⟩ => ?_⟩
  subst hω'
  exact not_exists_ordinaryFiller_horn_two_one ⟨ω', hω⟩

/-- **No horn of dimension `≥ 2` is a retract.** `Λ[n + 2, i] ⟶ Δ[n + 2]` has no retraction:
the retraction would fix every face `δ j` with `j ≠ i`, and two such faces already force the top
simplex to be fixed. -/
theorem horn_not_retract (n : ℕ) (i : Fin (n + 3)) :
    ¬ ∃ r : Δ[n + 2] ⟶ (Λ[n + 2, i] : SSet.{u}), Λ[n + 2, i].ι ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  let g : Δ[n + 2] ⟶ Δ[n + 2] := r ≫ Λ[n + 2, i].ι
  have hfix : ∀ {m : SimplexCategoryᵒᵖ} (v : (Δ[n + 2] : SSet.{u}).obj m),
      v ∈ (horn.{u} (n + 2) i).obj m → g.app _ v = v := by
    intro m v hv
    change (Λ[n + 2, i].ι ≫ r ≫ Λ[n + 2, i].ι).app _ ⟨v, hv⟩ = v
    rw [← Category.assoc, hr, Category.id_comp]
    rfl
  let top : (Δ[n + 2] : SSet.{u}) _⦋n + 2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have htop : g.app _ top = top := by
    apply SSet.stdSimplex.ext
    intro k
    obtain ⟨j, hji, hjk⟩ : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ k := by
      by_cases h0 : (⟨0, by omega⟩ : Fin (n + 3)) ≠ i ∧ (⟨0, by omega⟩ : Fin (n + 3)) ≠ k
      · exact ⟨_, h0⟩
      by_cases h1 : (⟨1, by omega⟩ : Fin (n + 3)) ≠ i ∧ (⟨1, by omega⟩ : Fin (n + 3)) ≠ k
      · exact ⟨_, h1⟩
      refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> simp only [ne_eq, Fin.ext_iff, not_and_or, not_not] at h0 h1 ⊢ <;> omega
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hjk.symm
    let e : (Δ[n + 2] : SSet.{u}) _⦋n + 1⦌ :=
      (stdSimplex.objEquiv (m := Opposite.op ⦋n + 1⦌)).symm (SimplexCategory.δ j)
    have he : e = (Δ[n + 2] : SSet.{u}).map (SimplexCategory.δ j).op top := rfl
    have hfe := hfix e ((objEquiv_symm_δ_mem_horn_iff.{u} (n := n + 1) j i).2 hji)
    rw [he, NatTrans.naturality_apply] at hfe
    have := congrArg (fun x : (Δ[n + 2] : SSet.{u}) _⦋n + 1⦌ => x z) hfe
    exact this
  have hmem : g.app _ top ∈ (horn.{u} (n + 2) i).obj (Opposite.op ⦋n + 2⦌) := (r.app _ top).2
  rw [htop] at hmem
  exact objEquiv_symm_notMem_horn_of_isIso.{u} i (𝟙 _) hmem

/-- `Λ[1, i]` is the vertex `i`, a retract of `Δ[1]`. -/
theorem horn_one_retract (i : Fin 2) :
    ∃ r : Δ[1] ⟶ (Λ[1, i] : SSet.{u}), Λ[1, i].ι ≫ r = 𝟙 _ := by
  have hmem : ∀ m, stdSimplex.const 1 i m ∈ (horn.{u} 1 i).obj m := by
    rintro ⟨⟨d⟩⟩
    rw [mem_horn_iff_notMem_range]
    refine ⟨⟨1 - i.val, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega, ?_⟩
    rintro ⟨k, hk⟩
    have := congrArg Fin.val hk
    change i.val = 1 - i.val at this
    omega
  refine ⟨{ app := fun m => ↾fun _ => ⟨stdSimplex.const 1 i m, hmem m⟩,
            naturality := fun _ _ _ => rfl }, ?_⟩
  ext ⟨⟨d⟩⟩ ⟨s, hs⟩
  apply Subtype.ext
  apply SSet.stdSimplex.ext
  intro k
  rw [mem_horn_iff_notMem_range] at hs
  obtain ⟨j, hj, hjs⟩ := hs
  have h1 : s k ≠ j := fun h => hjs ⟨k, h⟩
  change i = s k
  simp only [ne_eq, Fin.ext_iff] at hj h1 ⊢
  omega

/-- **Retractions of horns, decided.** `Λ[n + 1, i] ⟶ Δ[n + 1]` has a retraction iff `n = 0`. -/
theorem exists_horn_retract_iff (n : ℕ) (i : Fin (n + 2)) :
    (∃ r : Δ[n + 1] ⟶ (Λ[n + 1, i] : SSet.{u}), Λ[n + 1, i].ι ≫ r = 𝟙 _) ↔ n = 0 := by
  cases n with
  | zero => exact ⟨fun _ => rfl, fun _ => horn_one_retract i⟩
  | succ n => exact ⟨fun h => (horn_not_retract n i h).elim, fun h => by omega⟩

/-- **Ordinarily natural horn fillers, decided.** The horn `Λ[n + 1, i]` has an ordinarily natural
filler iff `n = 0`. -/
theorem exists_ordinaryHornFiller_iff_eq_zero (n : ℕ) (i : Fin (n + 2)) :
    (∃ ω : OrdNatOp (Λ[n + 1, i] : SSet.{u}) Δ[n + 1],
        ∀ K x, Λ[n + 1, i].ι ≫ ω.op K x = x) ↔ n = 0 :=
  (exists_ordinaryHornFiller_iff n i).trans (exists_horn_retract_iff n i)

/-- **Strict versus ordinary naturality, every horn of dimension `≥ 2`.** The chosen filler is a
strictly natural filler of `Λ[n + 2, i]`, and no strictly natural filler of it is ordinarily
natural. -/
theorem strict_not_ordinary_horn (n : ℕ) (i : Fin (n + 3)) :
    (∀ (K : ChosenKan.{u}) (x : (Λ[n + 2, i] : SSet.{u}) ⟶ K.X),
        Λ[n + 2, i].ι ≫ (strictHornFiller (n + 1) i).op K x = x) ∧
      ∀ ω : NatOp (Λ[n + 2, i] : SSet.{u}) Δ[n + 2], (∀ K x, Λ[n + 2, i].ι ≫ ω.op K x = x) →
        ¬ ∃ ω' : OrdNatOp (Λ[n + 2, i] : SSet.{u}) Δ[n + 2], ω'.toNatOp = ω := by
  refine ⟨strictHornFiller_spec (n + 1) i, fun ω hω ⟨ω', hω'⟩ => ?_⟩
  subst hω'
  exact horn_not_retract n i ((exists_ordinaryHornFiller_iff (n + 1) i).1 ⟨ω', hω⟩)

end NaturalCoherence
