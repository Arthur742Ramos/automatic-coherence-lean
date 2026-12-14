import NaturalCoherence.JoyalSpecial
import NaturalCoherence.RealizedContraction
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Joyal's theorem for the core of a quasicategory

`JoyalSpecial.joyal_hornFilling_zero` fills every special outer horn `Λ[k + 2, 0]` (edge `0 → 1`
invertible) in a quasicategory. Here the mirror case `Λ[k + 2, k + 2]` is deduced through the
covariant involution `X ↦ X.op` of simplicial sets, which sends quasicategories to
quasicategories, invertible edges to invertible edges and horns `Λ[n, i]` to horns `Λ[n, i.rev]`
(all checked face by face). Consequently the residual `CoreOuterHornsFillFour X` holds for every
quasicategory `X`, and the core of a quasicategory is a Kan complex (Joyal's theorem). The
residual hypotheses of the core applications of `QuasiCoreKan` and `RealizedContraction` are
discharged accordingly.
-/

open CategoryTheory Simplicial SSet Opposite

universe u

namespace NaturalCoherence.JoyalCore

open QuasiCore

section Faces

variable {X : SSet.{u}}

/-- The faces of a horn which is the restriction of a simplex. -/
lemma face_of_eq {n : ℕ} {i : Fin (n + 2)} {φ : (Λ[n + 1, i] : SSet.{u}) ⟶ X}
    {σ : Δ[n + 1] ⟶ X} (h : φ = Λ[n + 1, i].ι ≫ σ) (j : Fin (n + 2)) (hj : j ≠ i) :
    yonedaEquiv (horn.ι i j hj ≫ φ) = X.δ j (yonedaEquiv σ) := by
  rw [h, horn.ι_ι_assoc]
  conv_lhs => rw [← Equiv.symm_apply_apply yonedaEquiv σ]
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]

lemma rev_pred {n : ℕ} (k : Fin (n + 3)) (hk : k ≠ 0) :
    (k.pred hk).rev = k.rev.castPred (by
      intro h; apply hk; simpa using congrArg Fin.rev h) := by
  ext; simp [Fin.val_rev]; have := Fin.pos_iff_ne_zero.2 hk; omega

lemma rev_castPred {n : ℕ} (j : Fin (n + 3)) (hj : j ≠ Fin.last _) :
    (j.castPred hj).rev = j.rev.pred (by
      intro h; apply hj; simpa using congrArg Fin.rev h) := by
  have : j.val < n + 2 := by
    have := j.isLt; have : j.val ≠ n + 2 := fun h => hj (Fin.ext h); omega
  ext; simp [Fin.val_rev]; omega

/-- A horn in `X` gives the reversed horn in `X.op`. -/
lemma exists_opHorn {n : ℕ} {i : Fin (n + 3)} (φ : (Λ[n + 2, i] : SSet.{u}) ⟶ X) :
    ∃ φ' : (Λ[n + 2, i.rev] : SSet.{u}) ⟶ X.op, ∀ (j : Fin (n + 3)) (hj : j ≠ i.rev),
      yonedaEquiv (horn.ι i.rev j hj ≫ φ') = opObjEquiv.symm
        (yonedaEquiv (horn.ι i j.rev (fun h => hj (by rw [← h, Fin.rev_rev])) ≫ φ)) := by
  have hc : horn.IsCompatible (X := X.op) (i := i.rev) (fun j hj => yonedaEquiv.symm
      (opObjEquiv.symm (yonedaEquiv
        (horn.ι i j.rev (fun h => hj (by rw [← h, Fin.rev_rev])) ≫ φ)))) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, op_δ, op_δ]
    congr 2
    simp only [Equiv.apply_symm_apply]
    have hjk' : k.rev < j.rev := Fin.rev_lt_rev.2 hjk
    have := horn_faces_compat φ k.rev j.rev (fun h => hk (by rw [← h, Fin.rev_rev]))
      (fun h => hj (by rw [← h, Fin.rev_rev])) hjk'
    convert this.symm using 2
    · rw [rev_pred]
    · rw [rev_castPred]
  obtain ⟨φ', hφ'⟩ := hc.exists_desc
  exact ⟨φ', fun j hj => by rw [hφ' j hj, Equiv.apply_symm_apply]⟩

/-- A horn in `X.op` gives the reversed horn in `X`. -/
lemma exists_unopHorn {n : ℕ} {i : Fin (n + 3)} (φ : (Λ[n + 2, i] : SSet.{u}) ⟶ X.op) :
    ∃ φ' : (Λ[n + 2, i.rev] : SSet.{u}) ⟶ X, ∀ (j : Fin (n + 3)) (hj : j ≠ i.rev),
      yonedaEquiv (horn.ι i.rev j hj ≫ φ') = opObjEquiv
        (yonedaEquiv (horn.ι i j.rev (fun h => hj (by rw [← h, Fin.rev_rev])) ≫ φ)) := by
  have hc : horn.IsCompatible (X := X) (i := i.rev) (fun j hj => yonedaEquiv.symm
      (opObjEquiv (yonedaEquiv
        (horn.ι i j.rev (fun h => hj (by rw [← h, Fin.rev_rev])) ≫ φ)))) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      δ_opObjEquiv, δ_opObjEquiv]
    congr 2
    have hjk' : k.rev < j.rev := Fin.rev_lt_rev.2 hjk
    have := horn_faces_compat φ k.rev j.rev (fun h => hk (by rw [← h, Fin.rev_rev]))
      (fun h => hj (by rw [← h, Fin.rev_rev])) hjk'
    convert this.symm using 2
    · rw [rev_pred]
    · rw [rev_castPred]
  obtain ⟨φ', hφ'⟩ := hc.exists_desc
  exact ⟨φ', fun j hj => by rw [hφ' j hj, Equiv.apply_symm_apply]⟩

/-- `exists_opHorn` with the reversed index given explicitly. -/
lemma exists_opHorn' {n : ℕ} {i i' : Fin (n + 3)} (hi : i.rev = i')
    (φ : (Λ[n + 2, i] : SSet.{u}) ⟶ X) :
    ∃ φ' : (Λ[n + 2, i'] : SSet.{u}) ⟶ X.op, ∀ (j : Fin (n + 3)) (hj : j ≠ i'),
      yonedaEquiv (horn.ι i' j hj ≫ φ') = opObjEquiv.symm
        (yonedaEquiv (horn.ι i j.rev (fun h => hj (by rw [← hi, ← h, Fin.rev_rev])) ≫ φ)) := by
  subst hi
  exact exists_opHorn φ

end Faces

section Op

variable {X : SSet.{u}}

/-- The opposite of a quasicategory is a quasicategory. -/
instance quasicategory_op [X.Quasicategory] : X.op.Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨φ', hφ'⟩ := exists_unopHorn σ₀
    have h0' : 0 < i.rev := by
      rw [Fin.pos_iff_ne_zero]; intro h
      have := congrArg Fin.rev h; rw [Fin.rev_rev, Fin.rev_zero] at this
      exact (ne_of_lt hn) this
    have hn' : i.rev < Fin.last _ := by
      rw [Fin.lt_last_iff_ne_last]; intro h
      have := congrArg Fin.rev h; rw [Fin.rev_rev, Fin.rev_last] at this
      exact (ne_of_gt h0) this
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' φ' h0' hn'
    refine ⟨yonedaEquiv.symm (opObjEquiv.symm (yonedaEquiv σ)), ?_⟩
    apply horn_eq_of_faces
    intro j hj
    rw [op_δ, Equiv.apply_symm_apply,
      ← face_of_eq hσ j.rev (fun h => hj (Fin.rev_injective h)), hφ']
    simp only [Fin.rev_rev, Equiv.symm_apply_apply]

/-- An invertible edge of `X` is an invertible edge of `X.op`. -/
lemma isInvEdge_op {e : X _⦋1⦌} (he : IsInvEdge e) : IsInvEdge (X := X.op) (opObjEquiv.symm e) := by
  obtain ⟨I⟩ := he
  have hs : ∀ s : X _⦋2⦌, ∀ j : Fin 3, X.op.δ j (opObjEquiv.symm s) = opObjEquiv.symm (X.δ j.rev s) :=
    fun s j => op_δ X j _
  have he1 : X.op.δ 1 (opObjEquiv.symm e) = opObjEquiv.symm (X.δ 0 e) := op_δ X 1 _
  have he0 : X.op.δ 0 (opObjEquiv.symm e) = opObjEquiv.symm (X.δ 1 e) := op_δ X 0 _
  have hσ : ∀ v : X _⦋0⦌, X.op.σ 0 (opObjEquiv.symm v) = opObjEquiv.symm (X.σ 0 v) :=
    fun v => op_σ X 0 _
  have hinv0 := I.inv.tgt_eq
  have hinv1 := I.inv.src_eq
  refine ⟨{ inv := Edge.mk (opObjEquiv.symm I.inv.edge) ?_ ?_
            homInvId := Edge.CompStruct.mk (opObjEquiv.symm I.invHomId.simplex) ?_ ?_ ?_
            invHomId := Edge.CompStruct.mk (opObjEquiv.symm I.homInvId.simplex) ?_ ?_ ?_ }⟩
  · rw [op_δ, he0]; exact congrArg _ hinv0
  · rw [op_δ, he1]; exact congrArg _ hinv1
  · rw [hs]; exact congrArg _ I.invHomId.d₀
  · rw [hs]; exact congrArg _ I.invHomId.d₂
  · rw [hs]
    change _ = X.op.σ 0 (X.op.δ 1 (opObjEquiv.symm e))
    rw [he1, hσ]
    exact congrArg _ I.invHomId.d₁
  · rw [hs]; exact congrArg _ I.homInvId.d₀
  · rw [hs]; exact congrArg _ I.homInvId.d₂
  · rw [hs]
    change _ = X.op.σ 0 (X.op.δ 0 (opObjEquiv.symm e))
    rw [he0, hσ]
    exact congrArg _ I.homInvId.d₁

end Op

section Special

variable {X : SSet.{u}}

/-- The edge `0 → 1` of `Δ[k + 1]`. -/
def g01 (k : ℕ) : ⦋1⦌ ⟶ ⦋k + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin 2 => Fin.castLE (by simp) i, fun _ _ h => h⟩

/-- The edge `k → k + 1` of `Δ[k + 1]`. -/
def glast (k : ℕ) : ⦋1⦌ ⟶ ⦋k + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin 2 => ⟨k + i.val, by
    have := i.isLt; change _ < k + 1 + 1; omega⟩, fun a b h => by
      change k + a.val ≤ k + b.val; have : a.val ≤ b.val := h; omega⟩

lemma rev_g01 (k : ℕ) : SimplexCategory.rev.map (g01 k) = glast k := by
  ext i
  rw [SimplexCategory.rev_map_apply]
  fin_cases i
  · change k + 1 + 1 - 1 - 1 = k + 0; omega
  · change k + 1 + 1 - 1 - 0 = k + 1; omega

/-- The edge `0 → 1` of `Λ[k + 2, 0]` is the edge `0 → 1` of its last face. -/
lemma app_e01 (k : ℕ) (σ₀ : (Λ[k + 2, 0] : SSet.{u}) ⟶ X) :
    σ₀.app _ (JoyalSpecial.e01 k) = X.map (g01 k).op
      (yonedaEquiv (horn.ι 0 (Fin.last (k + 2)) (by simp) ≫ σ₀)) := by
  rw [SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply]
  congr 1
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext p
  fin_cases p <;> rfl

variable [X.Quasicategory]

/-- **Joyal's special outer horn `Λ[k + 2, 0]`**, with the invertible edge `0 → 1` read off the
last face. -/
theorem joyal_hornFilling_zero' (k : ℕ) (σ₀ : (Λ[k + 2, 0] : SSet.{u}) ⟶ X)
    (hf : IsInvEdge (X.map (g01 k).op
      (yonedaEquiv (horn.ι 0 (Fin.last (k + 2)) (by simp) ≫ σ₀)))) :
    ∃ σ : Δ[k + 2] ⟶ X, σ₀ = Λ[k + 2, 0].ι ≫ σ :=
  JoyalSpecial.joyal_hornFilling_zero k σ₀ (by rwa [app_e01])

/-- **Joyal's special outer horn `Λ[k + 2, k + 2]`**: a horn whose last edge `k + 1 → k + 2`
(read off the `0`-th face) is invertible extends to `Δ[k + 2]`. -/
theorem joyal_hornFilling_last (k : ℕ) (σ₀ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ X)
    (hf : IsInvEdge (X.map (glast k).op
      (yonedaEquiv (horn.ι (Fin.last (k + 2)) 0 (by simp) ≫ σ₀)))) :
    ∃ σ : Δ[k + 2] ⟶ X, σ₀ = Λ[k + 2, Fin.last (k + 2)].ι ≫ σ := by
  obtain ⟨φ', hφ'⟩ := exists_opHorn' (Fin.rev_last (k + 2)) σ₀
  have hf' : IsInvEdge (X := X.op) (X.op.map (g01 k).op
      (yonedaEquiv (horn.ι 0 (Fin.last (k + 2)) (by simp) ≫ φ'))) := by
    rw [hφ', op_map, Quiver.Hom.unop_op, rev_g01, Equiv.apply_symm_apply]
    simp only [Fin.rev_last]
    exact isInvEdge_op hf
  obtain ⟨τ, hτ⟩ := joyal_hornFilling_zero' (X := X.op) k φ' hf'
  refine ⟨yonedaEquiv.symm (opObjEquiv (yonedaEquiv τ)), horn_eq_of_faces σ₀ _ fun j hj => ?_⟩
  have hj' : j.rev ≠ 0 := fun h => hj (by rw [← Fin.rev_rev j, h, Fin.rev_zero])
  rw [δ_opObjEquiv, ← face_of_eq hτ j.rev hj', hφ', Equiv.apply_symm_apply]
  simp only [Fin.rev_rev]

end Special

section Core

variable (X : SSet.{u}) [X.Quasicategory]

/-- **The residual of STATUS section 42 holds**: special outer horns of dimension `≥ 4` with
values in the core of a quasicategory extend in `X`. -/
theorem coreOuterHornsFillFour : CoreOuterHornsFillFour X := by
  intro n i hi σ₀
  rcases hi with rfl | rfl
  · obtain ⟨σ, hσ⟩ := joyal_hornFilling_zero' (n + 2) (σ₀ ≫ (core X).ι)
      (isInvEdge_horn_face σ₀ (Fin.last _) (by simp) (g01 (n + 2)))
    exact ⟨σ, hσ.symm⟩
  · obtain ⟨σ, hσ⟩ := joyal_hornFilling_last (n + 2) (σ₀ ≫ (core X).ι)
      (isInvEdge_horn_face σ₀ 0 (by simp) (glast (n + 2)))
    exact ⟨σ, hσ.symm⟩

/-- Every special outer horn of the core extends in `X` (all dimensions). -/
theorem coreOuterHornsFill : CoreOuterHornsFill X :=
  coreOuterHornsFill_iff_four.2 (coreOuterHornsFillFour X)

/-- **Joyal's theorem**: the core of a quasicategory is a Kan complex. -/
instance kanComplex_core : KanComplex (core X : SSet.{u}) :=
  kanComplex_core_iff_four.2 (coreOuterHornsFillFour X)

variable {X}

/-- Components of the core are contractible Kan complexes under `EmptyOrContractibleMaps X`,
with no residual hypothesis. -/
theorem core_comp_isContractibleKan' (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{u}) _⦋0⦌) : IsContractibleKan (Comp x) :=
  core_comp_isContractibleKan (coreOuterHornsFill X) h x

/-- **Realized core components are contractible spaces**, with no residual hypothesis: for a
quasicategory `X` with empty or contractible mapping spaces, `|Comp x|` is contractible for every
vertex `x` of the core. -/
theorem core_comp_realization_contractibleSpace' (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{u}) _⦋0⦌) : ContractibleSpace (SSet.toTop.obj (Comp x)) :=
  RealizedContraction.core_comp_realization_contractibleSpace (coreOuterHornsFill X) h x

end Core

end NaturalCoherence.JoyalCore
