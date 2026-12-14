import NaturalCoherence.QuasiCoreKan
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

open CategoryTheory Simplicial SSet Opposite Limits

universe u

namespace NaturalCoherence.JoyalSpecial

/-! ### Subcomplexes of a standard simplex given by vertex-set predicates -/

section Pred

variable {N : ℕ}

/-- The vertex set of a simplex of `Δ[N]`. -/
def vset {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) : Finset (Fin (N + 1)) :=
  Finset.univ.image (fun i => x i)

@[simp]
lemma mem_vset {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) (v : Fin (N + 1)) :
    v ∈ vset x ↔ ∃ i, x i = v := by
  simp [vset]

lemma vset_map {d e : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) (θ : ⦋e⦌ ⟶ ⦋d⦌) :
    vset ((Δ[N] : SSet.{u}).map θ.op x) ⊆ vset x := by
  intro v hv
  rw [mem_vset] at hv ⊢
  obtain ⟨i, rfl⟩ := hv
  exact ⟨θ.toOrderHom i, rfl⟩

/-- The subcomplex of `Δ[N]` of simplices whose vertex set satisfies an antitone predicate. -/
def predSub (P : Finset (Fin (N + 1)) → Prop) (hP : ∀ S T, S ⊆ T → P T → P S) :
    (Δ[N] : SSet.{u}).Subcomplex where
  obj U := {x | P (Finset.univ.image (stdSimplex.objEquiv x).toOrderHom)}
  map {U V} θ x hx := by
    induction U using Opposite.rec with | _ U =>
    induction V using Opposite.rec with | _ V =>
    induction U using SimplexCategory.rec with | _ U =>
    induction V using SimplexCategory.rec with | _ V =>
    refine hP _ _ ?_ hx
    exact vset_map (d := U) (e := V) x θ.unop

lemma mem_predSub {P : Finset (Fin (N + 1)) → Prop} {hP} {d : ℕ}
    (x : (Δ[N] : SSet.{u}) _⦋d⦌) : x ∈ (predSub P hP).obj _ ↔ P (vset x) := Iff.rfl

/-- The simplex of `Δ[N]` with a given vertex set. -/
def sx (U : Finset (Fin (N + 1))) {d : ℕ} (h : U.card = d + 1) : (Δ[N] : SSet.{u}) _⦋d⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (U.orderEmbOfFin h).toOrderHom)

lemma sx_apply (U : Finset (Fin (N + 1))) {d : ℕ} (h : U.card = d + 1) (i : Fin (d + 1)) :
    sx.{u} U h i = U.orderEmbOfFin h i := rfl

lemma vset_sx (U : Finset (Fin (N + 1))) {d : ℕ} (h : U.card = d + 1) :
    vset (sx.{u} U h) = U := by
  ext v
  rw [mem_vset]
  constructor
  · rintro ⟨i, rfl⟩
    exact U.orderEmbOfFin_mem h i
  · intro hv
    have : v ∈ Set.range (U.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hv
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, rfl⟩

lemma strictMono_sx (U : Finset (Fin (N + 1))) {d : ℕ} (h : U.card = d + 1) :
    StrictMono (sx.{u} U h) := (U.orderEmbOfFin h).strictMono

lemma card_vset {d : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d⦌} (hx : StrictMono x) :
    (vset x).card = d + 1 := by
  rw [vset, Finset.card_image_of_injective _ hx.injective]
  simp

lemma eq_sx {d : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d⦌} (hx : StrictMono x) :
    x = sx (vset x) (card_vset hx) := by
  apply SSet.stdSimplex.ext
  intro i
  rw [sx_apply]
  exact congrFun (Finset.orderEmbOfFin_unique (card_vset hx)
    (fun j => (mem_vset x _).2 ⟨j, rfl⟩) hx) i

lemma eq_of_vset {d : ℕ} {x y : (Δ[N] : SSet.{u}) _⦋d⦌} (hx : StrictMono x) (hy : StrictMono y)
    (h : vset x = vset y) : x = y := by
  rw [eq_sx hx, eq_sx hy]
  congr

lemma δ_apply' {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d + 1⦌) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (Δ[N] : SSet.{u}).δ i x j = x (i.succAbove j) := rfl

lemma strictMono_δ {d : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d + 1⦌} (hx : StrictMono x)
    (i : Fin (d + 2)) : StrictMono ((Δ[N] : SSet.{u}).δ i x) := fun a b hab => by
  rw [δ_apply', δ_apply']
  exact hx (Fin.strictMono_succAbove i hab)

lemma vset_δ {d : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d + 1⦌} (hx : StrictMono x) (i : Fin (d + 2)) :
    vset ((Δ[N] : SSet.{u}).δ i x) = (vset x).erase (x i) := by
  ext v
  rw [Finset.mem_erase, mem_vset, mem_vset]
  constructor
  · rintro ⟨j, rfl⟩
    rw [δ_apply']
    exact ⟨fun h => Fin.succAbove_ne i j (hx.injective h), _, rfl⟩
  · rintro ⟨hne, j, rfl⟩
    obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
    · exact absurd rfl hne
    · exact ⟨j, rfl⟩

end Pred

/-! ### Simplices of a subcomplex of `Δ[N]` -/

section SubSimp

variable {N : ℕ} (Bs : (Δ[N] : SSet.{u}).Subcomplex)

lemma nonDeg_iff {d : ℕ} (z : (Bs : SSet.{u}) _⦋d⦌) :
    z ∈ (Bs : SSet.{u}).nonDegenerate d ↔ StrictMono z.1 := by
  rw [Subcomplex.mem_nonDegenerate_iff, stdSimplex.mem_nonDegenerate_iff_strictMono]

lemma S_eq_of_vset {d e : ℕ} {z : (Bs : SSet.{u}) _⦋d⦌} {w : (Bs : SSet.{u}) _⦋e⦌}
    (hz : StrictMono z.1) (hw : StrictMono w.1) (h : vset z.1 = vset w.1) :
    S.mk z = S.mk w := by
  have hde : d = e := by
    have h1 := card_vset hz
    rw [h, card_vset hw] at h1
    omega
  subst hde
  rw [S.ext_iff]
  exact Subtype.ext (eq_of_vset hz hw h)

lemma vset_eq_of_S_eq {d e : ℕ} {z : (Bs : SSet.{u}) _⦋d⦌} {w : (Bs : SSet.{u}) _⦋e⦌}
    (h : S.mk z = S.mk w) : vset z.1 = vset w.1 := by
  obtain ⟨hde, h2⟩ := (S.ext_iff' _ _).1 h
  change d = e at hde
  subst hde
  change z = w at h2
  rw [h2]

lemma vset_le {d e : ℕ} {z : (Bs : SSet.{u}) _⦋d⦌} {w : (Bs : SSet.{u}) _⦋e⦌}
    (f : ⦋d⦌ ⟶ ⦋e⦌) (h : (Bs : SSet.{u}).map f.op w = z) : vset z.1 ⊆ vset w.1 := by
  rw [← h]
  exact vset_map w.1 f

end SubSimp

/-! ### The configuration

Vertices of `Δ[k + 4]`: the head `0, 1, 2, 3` (read `a, b, a', b'`) and the tail `4, …, k + 4`
(read `2, …, k + 2`, the remaining vertices of the horn `Λ[k + 2, 0]`). -/

section Config

variable (k : ℕ)

/-- Named head vertices. -/
def v0 : Fin (k + 5) := ⟨0, by omega⟩
/-- Named head vertices. -/
def v1 : Fin (k + 5) := ⟨1, by omega⟩
/-- Named head vertices. -/
def v2 : Fin (k + 5) := ⟨2, by omega⟩
/-- Named head vertices. -/
def v3 : Fin (k + 5) := ⟨3, by omega⟩

/-- The tail. -/
def tl : Finset (Fin (k + 5)) := Finset.univ.filter (fun v => 4 ≤ v.val)

/-- Simplices outside `B` contain `3` and the whole tail. -/
def PB (T : Finset (Fin (k + 5))) : Prop := ¬ (v3 k ∈ T ∧ tl k ⊆ T)

/-- The part of `A` mapped to the horn through the collapse `r`. -/
def PR (T : Finset (Fin (k + 5))) : Prop :=
  ¬ (v1 k ∈ T ∧ v2 k ∈ T) ∧ ((v1 k ∉ T ∧ v3 k ∉ T) ∨ ¬ tl k ⊆ T)

/-- The head part of `A`. -/
def PH (T : Finset (Fin (k + 5))) : Prop := ∀ v ∈ T, v.val < 4

lemma PB_anti : ∀ S T, S ⊆ T → PB k T → PB k S := fun _ _ h hT ⟨h3, ht⟩ =>
  hT ⟨h h3, ht.trans h⟩

lemma PR_anti : ∀ S T, S ⊆ T → PR k T → PR k S := by
  rintro S T h ⟨h1, h2⟩
  refine ⟨fun ⟨a, b⟩ => h1 ⟨h a, h b⟩, ?_⟩
  rcases h2 with ⟨a, b⟩ | h2
  · exact Or.inl ⟨fun x => a (h x), fun x => b (h x)⟩
  · exact Or.inr fun x => h2 (x.trans h)

lemma PH_anti : ∀ S T, S ⊆ T → PH k T → PH k S := fun _ _ h hT v hv => hT v (h hv)

/-- The ambient simplicial set `B ⊆ Δ[k + 4]`. -/
def B : (Δ[k + 4] : SSet.{u}).Subcomplex := predSub (PB k) (PB_anti k)

/-- The collapse part of `A`, as a subcomplex of `B`. -/
def R : (B.{u} k : SSet.{u}).Subcomplex := (predSub (PR k) (PR_anti k)).preimage (B k).ι

/-- The head part of `A`, as a subcomplex of `B`. -/
def Hd : (B.{u} k : SSet.{u}).Subcomplex := (predSub (PH k) (PH_anti k)).preimage (B k).ι

/-- The subcomplex `A = R ∪ Hd` of `B`. -/
def A : (B.{u} k : SSet.{u}).Subcomplex := R k ⊔ Hd k

/-- The collapse on vertices: `0, 2 ↦ 0`, `1, 3 ↦ 1`, `v ↦ v - 2` on the tail. -/
def rn (n : ℕ) : ℕ := if n = 0 ∨ n = 2 then 0 else if n = 1 ∨ n = 3 then 1 else n - 2

lemma rn_mono {a b : ℕ} (hab : a ≤ b) (h : ¬ (a = 1 ∧ b = 2)) : rn a ≤ rn b := by
  unfold rn; split_ifs <;> omega

lemma rn_lt {n : ℕ} (h : n < k + 5) : rn n < k + 3 := by
  unfold rn; split_ifs <;> omega

/-- The collapse on vertices. -/
def rv (v : Fin (k + 5)) : Fin (k + 3) := ⟨rn v.val, rn_lt k v.isLt⟩

lemma mem_R_iff {d : ℕ} (y : (B.{u} k : SSet.{u}) _⦋d⦌) :
    y ∈ (R k).obj _ ↔ PR k (vset y.1) := Iff.rfl

lemma mem_Hd_iff {d : ℕ} (y : (B.{u} k : SSet.{u}) _⦋d⦌) :
    y ∈ (Hd k).obj _ ↔ PH k (vset y.1) := Iff.rfl

lemma mem_A_iff {d : ℕ} (y : (B.{u} k : SSet.{u}) _⦋d⦌) :
    y ∈ (A k).obj _ ↔ PR k (vset y.1) ∨ PH k (vset y.1) := Iff.rfl

lemma mem_B_iff {d : ℕ} (x : (Δ[k + 4] : SSet.{u}) _⦋d⦌) :
    x ∈ (B k).obj _ ↔ PB k (vset x) := Iff.rfl

/-- Composite with the collapse, for a simplex avoiding `{1, 2}`. -/
def rHom {m : SimplexCategory} (f : m ⟶ ⦋k + 4⦌)
    (hf : ¬ (v1 k ∈ Finset.univ.image f.toOrderHom ∧ v2 k ∈ Finset.univ.image f.toOrderHom)) :
    m ⟶ ⦋k + 2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => rv k (f.toOrderHom i), fun a b hab => by
    have h := f.toOrderHom.monotone hab
    refine rn_mono (Fin.le_def.1 h) fun ⟨ha, hb⟩ => hf ⟨?_, ?_⟩
    · exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, Fin.ext ha⟩
    · exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, Fin.ext hb⟩⟩

lemma rHom_mem_horn {m : SimplexCategory} (f : m ⟶ ⦋k + 4⦌)
    (hf : PR k (Finset.univ.image f.toOrderHom)) :
    stdSimplex.objEquiv.{u}.symm (rHom k f hf.1) ∈ (Λ[k + 2, 0]).obj (op m) := by
  rw [mem_horn_iff]
  intro h
  rcases hf.2 with ⟨h1, h3⟩ | ht
  · have : (⟨1, by omega⟩ : Fin (k + 3)) ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.objEquiv.{u}.symm (rHom k f hf.1))) ∪ {0} := by rw [h]; trivial
    rcases this with ⟨i, hi⟩ | hi
    · have hi' := congrArg Fin.val hi
      change rn (f.toOrderHom i).val = 1 at hi'
      have hv : (f.toOrderHom i).val = 1 ∨ (f.toOrderHom i).val = 3 := by
        unfold rn at hi'; split_ifs at hi' <;> omega
      rcases hv with hv | hv
      · exact h1 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Fin.ext hv⟩)
      · exact h3 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Fin.ext hv⟩)
    · simp at hi
  · apply ht
    intro t htl
    have ht4 : 4 ≤ t.val := (Finset.mem_filter.1 htl).2
    have : (⟨t.val - 2, by omega⟩ : Fin (k + 3)) ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.objEquiv.{u}.symm (rHom k f hf.1))) ∪ {0} := by rw [h]; trivial
    rcases this with ⟨i, hi⟩ | hi
    · have hi' := congrArg Fin.val hi
      change rn (f.toOrderHom i).val = t.val - 2 at hi'
      have hv : (f.toOrderHom i).val = t.val := by
        unfold rn at hi'; split_ifs at hi' <;> omega
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, Fin.ext hv⟩
    · have := congrArg Fin.val hi; simp at this; omega

/-- The collapse `R ⟶ Λ[k + 2, 0]`. -/
def rmap : (R.{u} k : SSet.{u}) ⟶ (Λ[k + 2, 0] : SSet.{u}) where
  app U := ↾fun y => ⟨stdSimplex.objEquiv.symm (rHom k (stdSimplex.objEquiv y.1.1) y.2.1),
    rHom_mem_horn k _ y.2⟩
  naturality U V θ := by
    ext y
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

/-- The head inclusion `Hd ⟶ Δ[3]`. -/
def hdmap : (Hd.{u} k : SSet.{u}) ⟶ Δ[3] where
  app U := ↾fun y => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => ⟨((stdSimplex.objEquiv y.1.1).toOrderHom i).val,
      y.2 _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩,
      fun a b hab => (stdSimplex.objEquiv y.1.1).toOrderHom.monotone hab⟩)
  naturality U V θ := by
    ext y
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

/-- The edge `0 → 1` of the horn `Λ[k + 2, 0]`. -/
def e01 : (Λ[k + 2, 0] : SSet.{u}) _⦋1⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i : Fin 2 => Fin.castLE (by simp) i,
    fun _ _ h => h⟩), by
    rw [mem_horn_iff_notMem_range]
    refine ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], ?_⟩
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    change (i : Fin 2).val = 2 at this
    omega⟩

lemma val_σ0 (j : Fin 3) :
    ((SimplexCategory.σ (0 : Fin 2)).toOrderHom j).val = if j.val = 0 then 0 else j.val - 1 := by
  fin_cases j <;> rfl

lemma val_σ1 (j : Fin 3) :
    ((SimplexCategory.σ (1 : Fin 2)).toOrderHom j).val = if j.val = 2 then 1 else j.val := by
  fin_cases j <;> rfl

lemma val_δ1 (j : Fin 3) :
    ((SimplexCategory.δ (1 : Fin 4)).toOrderHom j).val = if j.val = 0 then 0 else j.val + 1 := by
  fin_cases j <;> rfl

lemma val_δ2 (j : Fin 3) :
    ((SimplexCategory.δ (2 : Fin 4)).toOrderHom j).val = if j.val = 2 then 3 else j.val := by
  fin_cases j <;> rfl

lemma sq : Subcomplex.BicartSq (R.{u} k ⊓ Hd k) (R k) (Hd k) (A k) := ⟨rfl, rfl⟩

variable {X : SSet.{u}}

/-- The head and collapse maps agree on `R ⊓ Hd`, given the faces `1`, `2` of the head simplex. -/
lemma agree (σ₀ : (Λ[k + 2, 0] : SSet.{u}) ⟶ X) (W : X _⦋3⦌)
    (hW1 : X.δ 1 W = X.σ 0 (σ₀.app _ (e01 k)))
    (hW2 : X.δ 2 W = X.σ 1 (σ₀.app _ (e01 k))) :
    Subcomplex.homOfLE (sq.{u} k).le₁₂ ≫ rmap k ≫ σ₀ =
      Subcomplex.homOfLE (sq k).le₁₃ ≫ hdmap k ≫ yonedaEquiv.symm W := by
  ext U y
  induction U using Opposite.rec with | _ U =>
  induction U using SimplexCategory.rec with | _ d =>
  obtain ⟨⟨x, hxB⟩, hR, hH⟩ := y
  change PR k (vset x) at hR
  change PH k (vset x) at hH
  have hval : ∀ i, (x i).val < 4 := fun i => hH _ ((mem_vset x _).2 ⟨i, rfl⟩)
  by_cases h2 : ∃ i, (x i).val = 2
  · -- the simplex lies in the face `{0, 2, 3}`
    have h1 : ∀ i, (x i).val ≠ 1 := by
      rintro i hi
      obtain ⟨j, hj⟩ := h2
      exact hR.1 ⟨(mem_vset x _).2 ⟨i, Fin.ext hi⟩, (mem_vset x _).2 ⟨j, Fin.ext hj⟩⟩
    let h' : ⦋d⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨fun i => ⟨if (x i).val = 0 then 0
      else (x i).val - 1, by have := hval i; show _ < 3; split_ifs <;> omega⟩, fun a b hab => by
        have := stdSimplex.monotone_apply x hab
        simp only [Fin.le_def] at this ⊢
        have := h1 a; have := h1 b; have := hval a; have := hval b
        split_ifs <;> omega⟩
    have hL : (rmap k).app _ ⟨⟨x, hxB⟩, hR⟩ =
        (Λ[k + 2, 0] : SSet.{u}).map (h' ≫ SimplexCategory.σ 0).op (e01 k) := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext i
      have := hval i; have := h1 i
      change rn (x i).val = ((SimplexCategory.σ 0).toOrderHom (h'.toOrderHom i)).val
      have hv : (h'.toOrderHom i).val = if (x i).val = 0 then 0 else (x i).val - 1 := rfl
      rw [val_σ0, hv]
      unfold rn
      split_ifs <;> omega
    have hRt : (hdmap k).app _ ⟨⟨x, hxB⟩, hH⟩ =
        stdSimplex.objEquiv.symm (h' ≫ SimplexCategory.δ 1) := by
      apply stdSimplex.objEquiv.injective
      ext i
      have := hval i; have := h1 i
      change (x i).val = ((SimplexCategory.δ 1).toOrderHom (h'.toOrderHom i)).val
      have hv : (h'.toOrderHom i).val = if (x i).val = 0 then 0 else (x i).val - 1 := rfl
      rw [val_δ1, hv]
      split_ifs <;> omega
    change σ₀.app _ ((rmap k).app _ ⟨⟨x, hxB⟩, hR⟩) =
      (yonedaEquiv.symm W).app _ ((hdmap k).app _ ⟨⟨x, hxB⟩, hH⟩)
    rw [hL, hRt, yonedaEquiv_symm_app_objEquiv_symm, NatTrans.naturality_apply σ₀]
    simp only [op_comp, Functor.map_comp_apply]
    have e1 : X.map (SimplexCategory.δ 1).op W = X.map (SimplexCategory.σ 0).op (σ₀.app _ (e01 k)) :=
      hW1
    rw [e1]
  · -- the simplex lies in the face `{0, 1, 3}`
    push Not at h2
    let h' : ⦋d⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨fun i => ⟨if (x i).val = 3 then 2
      else (x i).val, by have := hval i; show _ < 3; split_ifs <;> omega⟩, fun a b hab => by
        have := stdSimplex.monotone_apply x hab
        simp only [Fin.le_def] at this ⊢
        have := hval a; have := hval b
        split_ifs <;> omega⟩
    have h2' : ∀ i, (x i).val ≠ 2 := h2
    have hL : (rmap k).app _ ⟨⟨x, hxB⟩, hR⟩ =
        (Λ[k + 2, 0] : SSet.{u}).map (h' ≫ SimplexCategory.σ 1).op (e01 k) := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext i
      have := hval i; have := h2' i
      change rn (x i).val = ((SimplexCategory.σ 1).toOrderHom (h'.toOrderHom i)).val
      have hv : (h'.toOrderHom i).val = if (x i).val = 3 then 2 else (x i).val := rfl
      rw [val_σ1, hv]
      unfold rn
      split_ifs <;> omega
    have hRt : (hdmap k).app _ ⟨⟨x, hxB⟩, hH⟩ =
        stdSimplex.objEquiv.symm (h' ≫ SimplexCategory.δ 2) := by
      apply stdSimplex.objEquiv.injective
      ext i
      have := hval i; have := h2' i
      change (x i).val = ((SimplexCategory.δ 2).toOrderHom (h'.toOrderHom i)).val
      have hv : (h'.toOrderHom i).val = if (x i).val = 3 then 2 else (x i).val := rfl
      rw [val_δ2, hv]
      split_ifs <;> omega
    change σ₀.app _ ((rmap k).app _ ⟨⟨x, hxB⟩, hR⟩) =
      (yonedaEquiv.symm W).app _ ((hdmap k).app _ ⟨⟨x, hxB⟩, hH⟩)
    rw [hL, hRt, yonedaEquiv_symm_app_objEquiv_symm, NatTrans.naturality_apply σ₀]
    simp only [op_comp, Functor.map_comp_apply]
    have e2 : X.map (SimplexCategory.δ 2).op W = X.map (SimplexCategory.σ 1).op (σ₀.app _ (e01 k)) :=
      hW2
    rw [e2]

/-- The glued map `A ⟶ X`. -/
noncomputable def φA (σ₀ : (Λ[k + 2, 0] : SSet.{u}) ⟶ X) (W : X _⦋3⦌)
    (hW1 : X.δ 1 W = X.σ 0 (σ₀.app _ (e01 k)))
    (hW2 : X.δ 2 W = X.σ 1 (σ₀.app _ (e01 k))) : (A.{u} k : SSet.{u}) ⟶ X :=
  (sq k).isPushout.desc (rmap k ≫ σ₀) (hdmap k ≫ yonedaEquiv.symm W) (agree k σ₀ W hW1 hW2)

end Config

/-! ### The pairing for `A ⊆ B` -/

section Pairing

variable (k : ℕ)

lemma mem_tl {v : Fin (k + 5)} : v ∈ tl k ↔ 4 ≤ v.val := by simp [tl]

lemma tl_sub_iff (T : Finset (Fin (k + 5))) : tl k ⊆ T ↔ ∀ v : Fin (k + 5), 4 ≤ v.val → v ∈ T :=
  ⟨fun h _ hv => h ((mem_tl k).2 hv), fun h _ hv => h _ ((mem_tl k).1 hv)⟩

lemma eq_v (v : Fin (k + 5)) (h : v.val < 4) : v = v0 k ∨ v = v1 k ∨ v = v2 k ∨ v = v3 k := by
  simp only [v0, v1, v2, v3, Fin.ext_iff]; omega

/-- Type (II) vertex sets. -/
def IsT2 (T : Finset (Fin (k + 5))) : Prop :=
  (∃ t ∈ T, 4 ≤ t.val) ∧ v3 k ∉ T ∧ v1 k ∈ T ∧ (v2 k ∈ T ↔ ¬ tl k ⊆ T)

/-- Type (I) vertex sets. -/
def IsT1 (U : Finset (Fin (k + 5))) : Prop :=
  (∃ t ∈ U, 4 ≤ t.val) ∧ v1 k ∈ U ∧ v2 k ∈ U ∧ (v3 k ∈ U ↔ ¬ tl k ⊆ U)

/-- The vertex added to a type (II) set (or removed from a type (I) set). -/
def vadd (T : Finset (Fin (k + 5))) : Fin (k + 5) := if tl k ⊆ T then v2 k else v3 k

lemma vadd_val (T : Finset (Fin (k + 5))) :
    (vadd k T).val = if tl k ⊆ T then 2 else 3 := by
  unfold vadd; split_ifs <;> rfl

lemma tl_sub_insert {T : Finset (Fin (k + 5))} {w : Fin (k + 5)} (hw : w.val < 4) :
    tl k ⊆ insert w T ↔ tl k ⊆ T := by
  simp only [tl_sub_iff, Finset.mem_insert]
  refine ⟨fun h v hv => (h v hv).resolve_left (fun e => by subst e; omega), fun h v hv => .inr (h v hv)⟩

lemma tl_sub_erase {T : Finset (Fin (k + 5))} {w : Fin (k + 5)} (hw : w.val < 4) :
    tl k ⊆ T.erase w ↔ tl k ⊆ T := by
  simp only [tl_sub_iff, Finset.mem_erase]
  refine ⟨fun h v hv => (h v hv).2, fun h v hv => ⟨fun e => by subst e; omega, h v hv⟩⟩

lemma vadd_lt (T : Finset (Fin (k + 5))) : (vadd k T).val < 4 := by
  rw [vadd_val]; split_ifs <;> omega

lemma vadd_insert {T : Finset (Fin (k + 5))} : vadd k (insert (vadd k T) T) = vadd k T := by
  have e := tl_sub_insert k (T := T) (vadd_lt k T)
  simp only [vadd] at e ⊢
  simp only [e]

lemma vadd_erase {U : Finset (Fin (k + 5))} : vadd k (U.erase (vadd k U)) = vadd k U := by
  have e := tl_sub_erase k (T := U) (vadd_lt k U)
  simp only [vadd] at e ⊢
  simp only [e]

lemma vadd_notMem {T : Finset (Fin (k + 5))} (hT : IsT2 k T) : vadd k T ∉ T := by
  unfold vadd
  split_ifs with h
  · exact fun h2 => (hT.2.2.2.1 h2) h
  · exact hT.2.1

lemma ne12 : v1 k ≠ v2 k := by simp [v1, v2, Fin.ext_iff]
lemma ne13 : v1 k ≠ v3 k := by simp [v1, v3, Fin.ext_iff]
lemma ne23 : v2 k ≠ v3 k := by simp [v2, v3, Fin.ext_iff]
lemma ne01 : v0 k ≠ v1 k := by simp [v0, v1]
lemma ne02 : v0 k ≠ v2 k := by simp [v0, v2, Fin.ext_iff]
lemma ne03 : v0 k ≠ v3 k := by simp [v0, v3, Fin.ext_iff]

lemma isT1_insert {T : Finset (Fin (k + 5))} (hT : IsT2 k T) : IsT1 k (insert (vadd k T) T) := by
  obtain ⟨⟨t, ht, ht4⟩, h3, h1, h2⟩ := hT
  refine ⟨⟨t, Finset.mem_insert_of_mem ht, ht4⟩, Finset.mem_insert_of_mem h1, ?_, ?_⟩ <;>
    (try rw [tl_sub_insert k (vadd_lt k T)]) <;> by_cases h : tl k ⊆ T
  · simp [vadd, h]
  · exact Finset.mem_insert_of_mem (h2.2 h)
  · simp only [vadd, h, ite_true, Finset.mem_insert, (ne23 k).symm, false_or]
    exact ⟨fun h' => absurd h' h3, fun h' => absurd trivial h'⟩
  · simp [vadd, h]

lemma isT2_erase {U : Finset (Fin (k + 5))} (hU : IsT1 k U) : IsT2 k (U.erase (vadd k U)) := by
  obtain ⟨⟨t, ht, ht4⟩, h1, h2, h3⟩ := hU
  have hv := vadd_lt k U
  refine ⟨⟨t, Finset.mem_erase.2 ⟨fun e => by rw [e] at ht4; omega, ht⟩, ht4⟩, ?_, ?_, ?_⟩ <;>
    simp only [Finset.mem_erase, tl_sub_erase k (vadd_lt k U)] <;> by_cases h : tl k ⊆ U
  · exact fun ⟨_, h'⟩ => h3.1 h' h
  · simp [vadd, h]
  · simp only [vadd, h, ite_true]; exact ⟨ne12 k, h1⟩
  · simp only [vadd, h, ite_false]; exact ⟨ne13 k, h1⟩
  · simp [vadd, h]
  · simp only [vadd, h, ite_false, ne23 k, ne_eq, not_false_eq_true, true_and, iff_true]; exact h2

lemma erase_insert_vadd {T : Finset (Fin (k + 5))} (hT : IsT2 k T) :
    (insert (vadd k T) T).erase (vadd k (insert (vadd k T) T)) = T := by
  rw [vadd_insert, Finset.erase_insert (vadd_notMem k hT)]

lemma insert_erase_vadd {U : Finset (Fin (k + 5))} (hU : IsT1 k U) :
    insert (vadd k (U.erase (vadd k U))) (U.erase (vadd k U)) = U := by
  rw [vadd_erase]
  apply Finset.insert_erase
  obtain ⟨_, _, h2, h3⟩ := hU
  unfold vadd; split_ifs with h
  · exact h2
  · exact h3.2 h

lemma not_T1_T2 {T : Finset (Fin (k + 5))} (h1 : IsT1 k T) (h2 : IsT2 k T) : False := by
  obtain ⟨_, _, a2, a3⟩ := h1
  obtain ⟨_, b3, _, b2⟩ := h2
  exact b3 (a3.2 (b2.1 a2))

lemma T2_props {T : Finset (Fin (k + 5))} (hT : IsT2 k T) : PB k T ∧ ¬ PR k T ∧ ¬ PH k T := by
  obtain ⟨⟨t, ht, ht4⟩, h3, h1, h2⟩ := hT
  refine ⟨fun ⟨h, _⟩ => h3 h, ?_, fun h => by have := h t ht; omega⟩
  rintro ⟨a, b⟩
  by_cases htl : tl k ⊆ T
  · rcases b with ⟨b, _⟩ | b
    · exact b h1
    · exact b htl
  · exact a ⟨h1, h2.2 htl⟩

lemma T1_props {U : Finset (Fin (k + 5))} (hU : IsT1 k U) : PB k U ∧ ¬ PR k U ∧ ¬ PH k U := by
  obtain ⟨⟨t, ht, ht4⟩, h1, h2, h3⟩ := hU
  exact ⟨fun ⟨a, b⟩ => h3.1 a b, fun ⟨a, _⟩ => a ⟨h1, h2⟩, fun h => by have := h t ht; omega⟩

lemma classify {V : Finset (Fin (k + 5))} (hB : PB k V) (hR : ¬ PR k V) (hH : ¬ PH k V) :
    IsT2 k V ∨ IsT1 k V := by
  have tn : ∃ t ∈ V, 4 ≤ t.val := by
    by_contra h
    push Not at h
    exact hH fun v hv => h v hv
  unfold PR at hR
  unfold PB at hB
  by_cases htl : tl k ⊆ V
  · have h3 : v3 k ∉ V := fun h => hB ⟨h, htl⟩
    have h1 : v1 k ∈ V := by
      by_contra h1
      exact hR ⟨fun ⟨a, _⟩ => h1 a, Or.inl ⟨h1, h3⟩⟩
    by_cases h2 : v2 k ∈ V
    · exact Or.inr ⟨tn, h1, h2, ⟨fun h => absurd h h3, fun h => absurd htl h⟩⟩
    · exact Or.inl ⟨tn, h3, h1, ⟨fun h => absurd h h2, fun h => absurd htl h⟩⟩
  · have h12 : v1 k ∈ V ∧ v2 k ∈ V := by
      by_contra h12
      exact hR ⟨h12, Or.inr htl⟩
    by_cases h3 : v3 k ∈ V
    · exact Or.inr ⟨tn, h12.1, h12.2, ⟨fun _ => htl, fun _ => h3⟩⟩
    · exact Or.inl ⟨tn, h3, h12.1, ⟨fun _ => htl, fun _ => h12.2⟩⟩

lemma card_T2 {T : Finset (Fin (k + 5))} (hT : IsT2 k T) : T.card = T.card - 1 + 1 := by
  have : 0 < T.card := Finset.card_pos.2 ⟨_, hT.2.2.1⟩
  omega

lemma card_U {T : Finset (Fin (k + 5))} (hT : IsT2 k T) :
    (insert (vadd k T) T).card = T.card - 1 + 1 + 1 := by
  rw [Finset.card_insert_of_notMem (vadd_notMem k hT), ← card_T2 k hT]

/-- The index type of the pairing: type (II) vertex sets. -/
abbrev Idx := {T : Finset (Fin (k + 5)) // IsT2 k T}

/-- The type (I) simplex of an index, as a simplex of `Δ[k + 4]`. -/
def sxI (s : Idx k) : (Δ[k + 4] : SSet.{u}) _⦋s.1.card - 1 + 1⦌ :=
  sx (insert (vadd k s.1) s.1) (card_U k s.2)

lemma vset_sxI (s : Idx k) : vset (sxI.{u} k s) = insert (vadd k s.1) s.1 := vset_sx _ _

lemma sxI_mem (s : Idx k) : sxI.{u} k s ∈ (B.{u} k).obj _ := by
  rw [mem_B_iff, vset_sxI]
  exact (T1_props k (isT1_insert k s.2)).1

/-- The position of the added vertex. -/
noncomputable def idx (s : Idx k) : Fin (s.1.card - 1 + 2) :=
  (Finset.orderIsoOfFin _ (card_U k s.2)).symm ⟨vadd k s.1, Finset.mem_insert_self _ _⟩

lemma sxI_idx (s : Idx k) : sxI.{u} k s (idx k s) = vadd k s.1 := by
  rw [sxI, sx_apply, idx, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

lemma vset_face (s : Idx k) :
    vset ((Δ[k + 4] : SSet.{u}).δ (idx k s) (sxI k s)) = s.1 := by
  rw [vset_δ (x := sxI k s) (strictMono_sx _ _), vset_sxI, sxI_idx,
    Finset.erase_insert (vadd_notMem k s.2)]

/-- The pairing. -/
noncomputable def pc : (A.{u} k).PairingCore where
  ι := Idx k
  dim s := s.1.card - 1
  simplex s := ⟨sxI k s, sxI_mem k s⟩
  index s := idx k s
  nonDegenerate₁ s := (nonDeg_iff _ _).2 (strictMono_sx _ _)
  nonDegenerate₂ s := nonDegenerate_δ ((nonDeg_iff _ _).2 (strictMono_sx _ _)) _
  notMem₁ s := by
    rw [mem_A_iff]
    change ¬ (PR k (vset (sxI k s)) ∨ PH k (vset (sxI k s)))
    rw [vset_sxI]
    have := T1_props k (isT1_insert k s.2)
    tauto
  notMem₂ s := by
    rw [mem_A_iff]
    change ¬ (PR k (vset ((Δ[k + 4] : SSet.{u}).δ (idx k s) (sxI k s))) ∨
      PH k (vset ((Δ[k + 4] : SSet.{u}).δ (idx k s) (sxI k s))))
    rw [vset_face]
    have := T2_props k s.2
    tauto
  injective_type₁' {s t} h := by
    have := vset_eq_of_S_eq _ h
    change vset (sxI k s) = vset (sxI k t) at this
    rw [vset_sxI, vset_sxI] at this
    apply Subtype.ext
    rw [← erase_insert_vadd k s.2, ← erase_insert_vadd k t.2, this]
  injective_type₂' {s t} h := by
    have := vset_eq_of_S_eq _ h
    change vset ((Δ[k + 4] : SSet.{u}).δ (idx k s) (sxI k s)) =
      vset ((Δ[k + 4] : SSet.{u}).δ (idx k t) (sxI k t)) at this
    rw [vset_face, vset_face] at this
    exact Subtype.ext this
  type₁_ne_type₂' s t h := by
    have := vset_eq_of_S_eq _ h
    change vset (sxI k s) = vset ((Δ[k + 4] : SSet.{u}).δ (idx k t) (sxI k t)) at this
    rw [vset_sxI, vset_face] at this
    have h1 := isT1_insert k s.2
    rw [this] at h1
    exact not_T1_T2 k h1 t.2
  surjective' x := by
    obtain ⟨d, z, hz, hz', rfl⟩ := Subcomplex.N.mk_surjective x
    have hzs : StrictMono z.1 := (nonDeg_iff _ _).1 hz
    have hB : PB k (vset z.1) := z.2
    rw [mem_A_iff] at hz'
    have hR : ¬ PR k (vset z.1) := fun h => hz' (Or.inl h)
    have hH : ¬ PH k (vset z.1) := fun h => hz' (Or.inr h)
    rcases classify k hB hR hH with h2 | h1
    · refine ⟨⟨vset z.1, h2⟩, Or.inr ?_⟩
      apply S_eq_of_vset _ hzs (strictMono_δ (strictMono_sx _ _) _)
      exact (vset_face k ⟨vset z.1, h2⟩).symm
    · refine ⟨⟨_, isT2_erase k h1⟩, Or.inl ?_⟩
      apply S_eq_of_vset _ hzs (strictMono_sx _ _)
      change vset z.1 = vset (sxI k ⟨_, isT2_erase k h1⟩)
      rw [vset_sxI]
      exact (insert_erase_vadd k h1).symm

instance : (pc.{u} k).IsInner where
  ne_zero := by
    rintro (s : Idx k) h
    change idx k s = 0 at h
    have hv := sxI_idx.{u} k s
    rw [h] at hv
    have h1 : v1 k ∈ vset (sxI.{u} k s) := by
      rw [vset_sxI]; exact Finset.mem_insert_of_mem s.2.2.2.1
    obtain ⟨j, hj⟩ := (mem_vset _ _).1 h1
    have := (strictMono_sx.{u} _ (card_U k s.2)).monotone (Fin.zero_le j)
    change sxI.{u} k s 0 ≤ sxI k s j at this
    rw [hv, hj, Fin.le_def] at this
    change (vadd k s.1).val ≤ 1 at this
    have := vadd_val k s.1
    split_ifs at this <;> omega
  ne_last := by
    rintro (s : Idx k) h
    change idx k s = Fin.last _ at h
    have hv := sxI_idx.{u} k s
    rw [h] at hv
    obtain ⟨t, ht, ht4⟩ := s.2.1
    have ht' : t ∈ vset (sxI.{u} k s) := by
      rw [vset_sxI]; exact Finset.mem_insert_of_mem ht
    obtain ⟨j, hj⟩ := (mem_vset _ _).1 ht'
    have := (strictMono_sx.{u} _ (card_U k s.2)).monotone (Fin.le_last j)
    change sxI.{u} k s j ≤ sxI k s (Fin.last _) at this
    rw [hv, hj, Fin.le_def] at this
    have := vadd_lt k s.1
    omega

/-- The rank of a type (II) vertex set. -/
def rank (T : Finset (Fin (k + 5))) : ℕ :=
  2 * (T.filter (fun v => 4 ≤ v.val)).card + if v0 k ∈ T then 1 else 0

lemma rank_lt {S T : Finset (Fin (k + 5))} (hS : IsT2 k S) (hT : IsT2 k T)
    (hsub : S ⊆ insert (vadd k T) T) (hne : S ≠ T) : rank k S < rank k T := by
  have hw := vadd_lt k T
  have hF : S.filter (fun v => 4 ≤ v.val) ⊆ T.filter (fun v => 4 ≤ v.val) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨?_, hv.2⟩
    rcases Finset.mem_insert.1 (hsub hv.1) with e | e
    · rw [e] at hv; omega
    · exact e
  have h0 : v0 k ∈ S → v0 k ∈ T := fun h => by
    rcases Finset.mem_insert.1 (hsub h) with e | e
    · have := congrArg Fin.val e
      have := vadd_val k T
      simp only [v0] at *
      split_ifs at this <;> omega
    · exact e
  have hc := Finset.card_le_card hF
  unfold rank
  by_contra hge
  have hcard : (S.filter (fun v => 4 ≤ v.val)).card = (T.filter (fun v => 4 ≤ v.val)).card ∧
      (v0 k ∈ S ↔ v0 k ∈ T) := by
    by_cases a : v0 k ∈ S <;> by_cases b : v0 k ∈ T <;> simp only [a, b, ite_true, ite_false] at hge
    · exact ⟨by omega, by tauto⟩
    · exact absurd (h0 a) b
    · omega
    · exact ⟨by omega, by tauto⟩
  have hFe := Finset.eq_of_subset_of_card_le hF hcard.1.ge
  have htl : tl k ⊆ S ↔ tl k ⊆ T := by
    rw [tl_sub_iff, tl_sub_iff]
    refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
    · have : v ∈ S.filter (fun v => 4 ≤ v.val) := Finset.mem_filter.2 ⟨h v hv, hv⟩
      rw [hFe] at this
      exact (Finset.mem_filter.1 this).1
    · have : v ∈ T.filter (fun v => 4 ≤ v.val) := Finset.mem_filter.2 ⟨h v hv, hv⟩
      rw [← hFe] at this
      exact (Finset.mem_filter.1 this).1
  apply hne
  ext v
  by_cases hv : 4 ≤ v.val
  · constructor
    · intro h
      have : v ∈ S.filter (fun v => 4 ≤ v.val) := Finset.mem_filter.2 ⟨h, hv⟩
      rw [hFe] at this
      exact (Finset.mem_filter.1 this).1
    · intro h
      have : v ∈ T.filter (fun v => 4 ≤ v.val) := Finset.mem_filter.2 ⟨h, hv⟩
      rw [← hFe] at this
      exact (Finset.mem_filter.1 this).1
  · rcases eq_v k v (by omega) with rfl | rfl | rfl | rfl
    · exact hcard.2
    · exact ⟨fun _ => hT.2.2.1, fun _ => hS.2.2.1⟩
    · rw [hS.2.2.2, hT.2.2.2, htl]
    · exact ⟨fun h => absurd h hS.2.1, fun h => absurd h hT.2.1⟩

lemma rankFn_lt (s t : Idx k) (h : (pc.{u} k).AncestralRel s t) : rank k s.1 < rank k t.1 := by
  obtain ⟨hne, hlt⟩ := h
  have hle := Subcomplex.N.le_iff.1 hlt.le
  obtain ⟨f, _, hf⟩ := N.le_iff_exists_mono.1 hle
  have hsub := vset_le _ f hf
  change vset ((Δ[k + 4] : SSet.{u}).δ (idx k s) (sxI k s)) ⊆ vset (sxI k t) at hsub
  rw [vset_face, vset_sxI] at hsub
  exact rank_lt k s.2 t.2 hsub (fun e => hne (Subtype.ext e))

/-- A (weak) rank function for the pairing. -/
noncomputable def rankFn : (pc.{u} k).WeakRankFunction ℕ where
  rank s := rank k (s : Idx k).1
  lt {s t} h _ := rankFn_lt k s t h

instance : (pc.{u} k).IsRegular := (rankFn k).isRegular

/-- **`A ⊆ B` is inner anodyne.** -/
lemma innerAnodyne_A : innerAnodyneExtensions (A.{u} k).ι :=
  (pc.{u} k).pairing.innerAnodyneExtensions

end Pairing

/-! ### Extraction of the filler -/

section Filler

variable (k : ℕ)

/-- The inclusion of the vertices `0, 1, 4, …, k + 4`. -/
def en (n : ℕ) : ℕ := if n ≤ 1 then n else n + 2

lemma rn_en (n : ℕ) : rn (en n) = n := by
  unfold en
  split_ifs with h
  · interval_cases n <;> rfl
  · have h1 : ¬ (n + 2 = 0 ∨ n + 2 = 2) := by omega
    have h2 : ¬ (n + 2 = 1 ∨ n + 2 = 3) := by omega
    simp only [rn, h1, h2, ↓reduceIte]
    omega

/-- The face `{0, 1} ∪ tail` of `Δ[k + 4]`, as a simplex. -/
def jx : (Δ[k + 4] : SSet.{u}) _⦋k + 2⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i => ⟨en i.val, by
    have : i.val < k + 3 := i.isLt
    show _ < k + 5
    unfold en; split_ifs <;> omega⟩,
    fun a b hab => by
      simp only [Fin.le_def] at hab ⊢
      unfold en; split_ifs <;> omega⟩)

lemma jx_apply (i : Fin (k + 3)) : (jx.{u} k i).val = en i.val := rfl

lemma jx_mem : jx.{u} k ∈ (B.{u} k).obj _ := by
  rw [mem_B_iff]
  rintro ⟨h3, _⟩
  obtain ⟨i, hi⟩ := (mem_vset _ _).1 h3
  have := congrArg Fin.val hi
  rw [jx_apply] at this
  change en i.val = 3 at this
  unfold en at this; split_ifs at this <;> omega

/-- The face `{0, 1} ∪ tail` as a map `Δ[k + 2] ⟶ B`. -/
noncomputable def jmap : Δ[k + 2] ⟶ (B.{u} k : SSet.{u}) := yonedaEquiv.symm ⟨jx k, jx_mem k⟩

lemma face_mem_R (m : Fin (k + 3)) (hm : m ≠ 0) :
    (Δ[k + 4] : SSet.{u}).δ m (jx k) ∈ (predSub (PR k) (PR_anti k)).obj _ := by
  rw [mem_predSub]
  have hval : ∀ v, v ∈ vset ((Δ[k + 4] : SSet.{u}).δ m (jx k)) →
      ∃ p : Fin (k + 2), v.val = en (m.succAbove p).val := by
    intro v hv
    obtain ⟨p, rfl⟩ := (mem_vset _ _).1 hv
    exact ⟨p, rfl⟩
  have hne : ∀ p : Fin (k + 2), (m.succAbove p).val ≠ m.val := fun p h =>
    Fin.succAbove_ne m p (Fin.ext h)
  refine ⟨fun ⟨_, h2⟩ => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hval _ h2
    change 2 = en _ at hp
    unfold en at hp; split_ifs at hp <;> omega
  · by_cases h1 : m.val = 1
    · refine Or.inl ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨p, hp⟩ := hval _ h
        change 1 = en _ at hp
        have := hne p
        unfold en at hp; split_ifs at hp <;> omega
      · obtain ⟨p, hp⟩ := hval _ h
        change 3 = en _ at hp
        unfold en at hp; split_ifs at hp <;> omega
    · refine Or.inr fun h => ?_
      have hm0 : m.val ≠ 0 := fun e => hm (Fin.ext e)
      have := h ((mem_tl k).2 (show 4 ≤ (⟨m.val + 2, by omega⟩ : Fin (k + 5)).val by
        simp only; omega))
      obtain ⟨p, hp⟩ := hval _ this
      change m.val + 2 = en _ at hp
      have := hne p
      unfold en at hp; split_ifs at hp <;> omega

variable {X : SSet.{u}} [X.Quasicategory]

/-- **Joyal's special outer horn `Λ[k + 2, 0]`, in every dimension.** In a quasicategory, a horn
`Λ[k + 2, 0] ⟶ X` whose edge `0 → 1` is invertible extends to `Δ[k + 2]`. -/
theorem joyal_hornFilling_zero (σ₀ : (Λ[k + 2, 0] : SSet.{u}) ⟶ X)
    (hf : QuasiCore.IsInvEdge (σ₀.app _ (e01 k))) :
    ∃ σ : Δ[k + 2] ⟶ X, σ₀ = Λ[k + 2, 0].ι ≫ σ := by
  set f := σ₀.app _ (e01 k) with hfdef
  obtain ⟨I⟩ := hf
  obtain ⟨W, hW0, hW1, hW2⟩ := QuasiCore.joyal3_right (A := I.invHomId.simplex) (B := X.σ 0 f)
    (C := X.σ 1 f)
    (by rw [I.invHomId.d₀]; exact (QuasiCore.δσ_self_apply (i := 0) f).symm)
    (by
      rw [I.invHomId.d₁]
      exact (QuasiCore.δσ_le_apply (X := X) (i := 0) (j := 0) (by decide) f).symm)
    ((QuasiCore.δσ_succ_apply (X := X) (i := (0 : Fin 2)) f).trans
      (QuasiCore.δσ_self_apply (X := X) (i := (1 : Fin 2)) f).symm)
    (by rw [I.invHomId.d₀]; exact ⟨I⟩)
  let φ := φA k σ₀ W hW1 hW2
  have hlift : HasLiftingProperty (A.{u} k).ι (terminal.from X) :=
    innerAnodyne_A k _ (mem_innerFibrations _)
  have sqc : CommSq φ (A k).ι (terminal.from X) (terminal.from _) := ⟨by simp⟩
  let l := sqc.lift
  have hl : (A k).ι ≫ l = φ := sqc.fac_left
  have key : ∀ (m : Fin (k + 3)) (hm : m ≠ 0),
      X.δ m (yonedaEquiv (jmap k ≫ l)) = yonedaEquiv (horn.ι 0 m hm ≫ σ₀) := by
    intro m hm
    have hyR := face_mem_R.{u} k m hm
    let y : (B.{u} k : SSet.{u}) _⦋k + 1⦌ := ⟨_, (B.{u} k).map (SimplexCategory.δ m).op (jx_mem k)⟩
    have hyA : y ∈ (A.{u} k).obj _ := Or.inl hyR
    have e1 : X.δ m (yonedaEquiv (jmap k ≫ l)) = l.app _ y := by
      rw [SSet.yonedaEquiv_comp]
      exact (NatTrans.naturality_apply l (SimplexCategory.δ m).op _).symm
    have e2 : l.app _ y = φ.app _ ⟨y, hyA⟩ := by rw [← hl]; rfl
    have e3 : φ.app _ ⟨y, hyA⟩ = σ₀.app _ ((rmap k).app _ ⟨y, hyR⟩) := by
      have := congrArg (fun g => g.app _ ⟨y, hyR⟩) ((sq k).isPushout.inl_desc (rmap k ≫ σ₀)
        (hdmap k ≫ yonedaEquiv.symm W) (agree k σ₀ W hW1 hW2))
      exact this
    have e4 : (rmap k).app _ ⟨y, hyR⟩ = yonedaEquiv (horn.ι 0 m hm) := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext p
      change rn (en (m.succAbove p).val) = (m.succAbove p).val
      rw [rn_en]
    rw [e1, e2, e3, e4, ← SSet.yonedaEquiv_comp]
  refine ⟨jmap k ≫ l, ?_⟩
  have := QuasiCore.horn_eq_of_faces σ₀ _ key
  rwa [Equiv.symm_apply_apply] at this

end Filler

end NaturalCoherence.JoyalSpecial
