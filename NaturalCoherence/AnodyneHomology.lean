import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Simplicial homology is invariant under anodyne extensions

For an abelian coefficient category `C` with exact coproducts (`AB4`) and exact filtered colimits
(`AB5`), e.g. `ModuleCat ℤ`, and any `R : C`:

* **`isIso_homologyMap_of_anodyne`**: if `f : X ⟶ Y` is an anodyne extension of simplicial sets
  (Mathlib's `anodyneExtensions`, the left lifting class of Kan fibrations), then
  `H_d(f; R) : H_d(X; R) ⟶ H_d(Y; R)` is an isomorphism for every `d`.
  More precisely (`monoQis_chains_of_anodyne`), the map of simplicial chain complexes is a
  monomorphism and a quasi-isomorphism. No Kan condition is used on `X` or `Y`.

Proof, in three steps.

1. *Horns.* `Λ[n, k]` and `Δ[n]` deformation retract onto the vertex `k` by the straight
   homotopies `id ⟶ min(-, k) ⟵ const k` of order-preserving maps (`seg`, `homotopyOn`,
   `stable_horn`). By Mathlib's homotopy invariance of simplicial homology,
   `isIso_homologyMap_horn`: every horn inclusion induces isomorphisms on homology, with any
   coefficients in a preadditive category with coproducts.
2. *Closure.* In `HomologicalComplex C c`, the class `monoQis` of monomorphic
   quasi-isomorphisms (equivalently, monomorphisms with acyclic cokernel, `monoQis_iff`, from the
   homology long exact sequence, `quasiIso_f_iff`) is stable under cobase change (the cokernels
   agree), under colimits of every shape `J` with exact `J`-colimits in `C`
   (`exactAt_of_isColimit`, via `colim.exact_mapShortComplex`), hence under coproducts, filtered
   colimits and transfinite compositions, and under retracts.
3. *Transfer.* The chain functor `chains R : SSet ⥤ ChainComplex C ℕ` preserves colimits
   (`preservesColimitsOfShape_chains`, degreewise the left adjoint `sigmaConst.obj R`). Mathlib's
   small object argument gives `anodyneExtensions = retracts of ℕ-indexed compositions of
   pushouts of coproducts of horn inclusions`
   (`anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape`).
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite

universe w v u w₁ w₂

namespace NaturalCoherence.AnodyneHomology

open SSet

section Segment

variable {n : ℕ} (a b : Fin (n + 1) →o Fin (n + 1)) (hab : a ≤ b)

/-- The order-preserving map `[m] ⟶ [n]` given by a pair `(σ, τ)` of an `m`-simplex of `Δ[n]`
and an `m`-simplex of `Δ[1]`: `i ↦ a (σ i)` where `τ i = 0` and `i ↦ b (σ i)` where `τ i = 1`. -/
def segFun {m : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{w}).obj m) (τ : (Δ[1] : SSet.{w}).obj m) :
    Fin (m.unop.len + 1) →o Fin (n + 1) where
  toFun i := if stdSimplex.asOrderHom τ i = 0 then a (stdSimplex.asOrderHom σ i)
    else b (stdSimplex.asOrderHom σ i)
  monotone' := by
    intro i j hij
    have hσ := (stdSimplex.asOrderHom σ).monotone hij
    have hτ := (stdSimplex.asOrderHom τ).monotone hij
    dsimp only
    split_ifs with h1 h2 h2
    · exact a.monotone hσ
    · exact (a.monotone hσ).trans (hab _)
    · exfalso
      rw [h2] at hτ
      exact h1 (le_antisymm hτ (Fin.zero_le _))
    · exact b.monotone hσ

include hab in
/-- The straight homotopy `Δ[n] ⊗ Δ[1] ⟶ Δ[n]` from `a` to `b` (for `a ≤ b`). -/
def seg : (Δ[n] : SSet.{w}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun p => stdSimplex.objMk (segFun a b hab p.1 p.2)
  naturality m m' θ := by
    ext p
    rfl

/-- Post-composition with `a`, as a self-map of `Δ[n]`. -/
abbrev post : (Δ[n] : SSet.{w}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.Hom.mk a)

lemma ι₀_seg : ι₀ ≫ seg.{w} a b hab = post a := by
  ext m σ
  rfl

lemma ι₁_seg : ι₁ ≫ seg.{w} a b hab = post b := by
  ext m σ
  rfl

end Segment

/-- A homotopy from its underlying map. -/
def mkHomotopy {X Y : SSet.{w}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨⟨x, hx⟩, _⟩
    simp at hx

section Restrict

variable {n : ℕ} (A : (Δ[n] : SSet.{w}).Subcomplex)

/-- `A` is stable under the straight homotopies from `a` to `b`. -/
def Stable (a b : Fin (n + 1) →o Fin (n + 1)) (hab : a ≤ b) : Prop :=
  ∀ ⦃m : SimplexCategoryᵒᵖ⦄ (σ : (Δ[n] : SSet.{w}).obj m) (τ : (Δ[1] : SSet.{w}).obj m),
    σ ∈ A.obj m → stdSimplex.objMk (segFun a b hab σ τ) ∈ A.obj m

variable {A} {a b : Fin (n + 1) →o Fin (n + 1)} {hab : a ≤ b} (hA : Stable A a b hab)

/-- The restriction of `seg a b` to a stable subcomplex. -/
def segOn : (A : SSet.{w}) ⊗ Δ[1] ⟶ A :=
  Subcomplex.lift ((A.ι ▷ Δ[1]) ≫ seg a b hab) (by
    rintro m _ ⟨p, rfl⟩
    exact hA p.1.1 p.2 p.1.2)

@[reassoc]
lemma segOn_ι : segOn hA ≫ A.ι = (A.ι ▷ Δ[1]) ≫ seg a b hab := rfl

include hA in
lemma stable_post_a : Subcomplex.range (A.ι ≫ post.{w} a) ≤ A := by
  rintro m _ ⟨σ, rfl⟩
  have := hA σ.1 (stdSimplex.objMk.{w} (n := ⦋1⦌) (OrderHom.const _ 0)) σ.2
  exact this

include hA in
lemma stable_post_b : Subcomplex.range (A.ι ≫ post.{w} b) ≤ A := by
  rintro m _ ⟨σ, rfl⟩
  have := hA σ.1 (stdSimplex.objMk.{w} (n := ⦋1⦌) (OrderHom.const _ 1)) σ.2
  exact this

/-- The homotopy on a stable subcomplex. -/
def homotopyOn : SSet.Homotopy (Subcomplex.lift _ (stable_post_a hA))
    (Subcomplex.lift _ (stable_post_b hA)) :=
  mkHomotopy (segOn hA)
    (by rw [← cancel_mono A.ι, Category.assoc, segOn_ι, Subcomplex.lift_ι,
      ι₀_comp_assoc, ι₀_seg])
    (by rw [← cancel_mono A.ι, Category.assoc, segOn_ι, Subcomplex.lift_ι,
      ι₁_comp_assoc, ι₁_seg])

end Restrict

section Horn

variable {n : ℕ} (k : Fin (n + 1))

/-- `v ↦ min v k`. -/
def minK : Fin (n + 1) →o Fin (n + 1) := ⟨fun v => min v k, fun _ _ h => min_le_min_right _ h⟩

/-- The constant map at `k`. -/
abbrev constK : Fin (n + 1) →o Fin (n + 1) := OrderHom.const _ k

lemma minK_le_id : minK k ≤ OrderHom.id := fun v => min_le_left v k

lemma minK_le_const : minK k ≤ constK k := fun v => min_le_right v k

lemma segFun_mem {a b : Fin (n + 1) →o Fin (n + 1)} (hab : a ≤ b)
    (ha : ∀ v, a v = v ∨ a v = k) (hb : ∀ v, b v = v ∨ b v = k)
    {m : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{w}).obj m) (τ : (Δ[1] : SSet.{w}).obj m) (i) :
    segFun a b hab σ τ i ∈ Set.range (stdSimplex.asOrderHom σ) ∪ {k} := by
  change (if stdSimplex.asOrderHom τ i = 0 then a (stdSimplex.asOrderHom σ i)
    else b (stdSimplex.asOrderHom σ i)) ∈ _
  split_ifs
  · rcases ha (stdSimplex.asOrderHom σ i) with h | h <;> rw [h]
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr rfl
  · rcases hb (stdSimplex.asOrderHom σ i) with h | h <;> rw [h]
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr rfl

lemma stable_horn {a b : Fin (n + 1) →o Fin (n + 1)} (hab : a ≤ b)
    (ha : ∀ v, a v = v ∨ a v = k) (hb : ∀ v, b v = v ∨ b v = k) :
    Stable.{w} (Λ[n, k]) a b hab := by
  intro m σ τ hσ
  rw [mem_horn_iff] at hσ ⊢
  intro h
  apply hσ
  rw [Set.eq_univ_iff_forall] at h ⊢
  intro j
  rcases h j with ⟨i, hi⟩ | hj
  · rw [← hi]
    exact segFun_mem k hab ha hb σ τ i
  · exact Or.inr hj

lemma minK_cases (v : Fin (n + 1)) : minK k v = v ∨ minK k v = k := by
  change min v k = v ∨ min v k = k
  rcases le_total v k with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

lemma post_id : post.{w} (n := n) OrderHom.id = 𝟙 _ := stdSimplex.map_id _

variable [NeZero n]

lemma range_post_const_le : Subcomplex.range (post.{w} (constK k)) ≤ Λ[n, k] := by
  rintro m _ ⟨σ, rfl⟩
  rw [mem_horn_iff]
  intro h
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ≠ k := by
    by_cases hk : k = 0
    · exact ⟨Fin.last n, by
        rw [hk]; exact fun h => NeZero.ne n (by simpa [Fin.ext_iff] using h)⟩
    · exact ⟨0, Ne.symm hk⟩
  rcases (Set.eq_univ_iff_forall.1 h) j with ⟨i, hi⟩ | hj'
  · exact hj hi.symm
  · exact hj hj'

/-- The retraction `Δ[n] ⟶ Λ[n, k]` onto the vertex `k`. -/
def toVertex : (Δ[n] : SSet.{w}) ⟶ Λ[n, k] := Subcomplex.lift _ (range_post_const_le k)

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] (R : C)

omit [NeZero n] in
lemma homologyMap_post_const (d : ℕ) :
    SSet.homologyMap (post.{w} (constK k)) R d = 𝟙 _ := by
  rw [← (mkHomotopy _ (ι₀_seg _ _ (minK_le_const k)) (ι₁_seg _ _ _)).congr_homologyMap R d,
    (mkHomotopy _ (ι₀_seg _ _ (minK_le_id k)) (ι₁_seg _ _ _)).congr_homologyMap R d, post_id,
    SSet.homologyMap_id]

lemma homologyMap_ι_toVertex (d : ℕ) :
    SSet.homologyMap (Λ[n, k].ι ≫ toVertex.{w} k) R d = 𝟙 _ := by
  have h1 := (homotopyOn (stable_horn.{w} k (minK_le_const k) (minK_cases k)
    (fun _ => Or.inr rfl))).congr_homologyMap R d
  have h2 := (homotopyOn (stable_horn.{w} k (minK_le_id k) (minK_cases k)
    (fun _ => Or.inl rfl))).congr_homologyMap R d
  have e1 : Subcomplex.lift (Λ[n, k].ι ≫ post (constK k)) (stable_post_b
      (stable_horn.{w} k (minK_le_const k) (minK_cases k) (fun _ => Or.inr rfl))) =
      Λ[n, k].ι ≫ toVertex.{w} k := by
    rw [← cancel_mono Λ[n, k].ι]; rfl
  have e2 : Subcomplex.lift (Λ[n, k].ι ≫ post OrderHom.id) (stable_post_b
      (stable_horn.{w} k (minK_le_id k) (minK_cases k) (fun _ => Or.inl rfl))) = 𝟙 _ := by
    rw [← cancel_mono Λ[n, k].ι, Subcomplex.lift_ι, post_id]; rfl
  rw [e1] at h1
  rw [e2, SSet.homologyMap_id] at h2
  rw [← h1, h2]

/-- **Horn inclusions induce isomorphisms on simplicial homology**, with any coefficients. -/
instance isIso_homologyMap_horn (d : ℕ) : IsIso (SSet.homologyMap (Λ[n, k].ι : _ ⟶ Δ[n]) R d) :=
  ⟨⟨SSet.homologyMap (toVertex.{w} k) R d, by
    rw [← SSet.homologyMap_comp, homologyMap_ι_toVertex], by
    rw [← SSet.homologyMap_comp]
    exact homologyMap_post_const k R d⟩⟩

end Horn

/-! ## Monomorphic quasi-isomorphisms of complexes -/

section Complexes

open HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

lemma acyclic_of_iso {K L : HomologicalComplex C c} (e : K ≅ L) (h : K.Acyclic) : L.Acyclic :=
  fun i => by
    have := h i
    rw [exactAt_iff_isZero_homology] at this ⊢
    exact this.of_iso (homologyMapIso e.symm i)

/-- In a short exact sequence of complexes, the first map is a quasi-isomorphism if the third
term is acyclic. -/
lemma quasiIso_f_of_acyclic {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
    (h : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz := fun j => (exactAt_iff_isZero_homology _ _).1 (h j)
  have : Epi (homologyMap S.f i) :=
    (hS.homology_exact₂ i).epi_f ((hz i).eq_of_tgt _ _)
  have : Mono (homologyMap S.f i) := by
    by_cases hi : ∃ j, c.Rel j i
    · obtain ⟨j, hji⟩ := hi
      exact (hS.homology_exact₁ j i hji).mono_g ((hz j).eq_of_src _ _)
    · have := hS.mono_f
      exact mono_homologyMap_of_mono_of_not_rel S.f i (by simpa using hi)
  exact isIso_of_mono_of_epi _

lemma quasiIso_f_iff {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) :
    QuasiIso S.f ↔ S.X₃.Acyclic :=
  ⟨fun h => hS.acyclic_X₃ h, quasiIso_f_of_acyclic hS⟩

/-- The class of monomorphisms of complexes that are quasi-isomorphisms. -/
def monoQis : MorphismProperty (HomologicalComplex C c) := fun _ _ f => Mono f ∧ QuasiIso f

lemma shortExact_cokernel {K L : HomologicalComplex C c} (f : K ⟶ L) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)

lemma monoQis_iff {K L : HomologicalComplex C c} (f : K ⟶ L) :
    monoQis f ↔ Mono f ∧ (cokernel f).Acyclic := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (quasiIso_f_iff (shortExact_cokernel f)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (quasiIso_f_iff (shortExact_cokernel f)).2 h2⟩

instance monoQis_isStableUnderCobaseChange :
    (monoQis (C := C) (c := c)).IsStableUnderCobaseChange where
  of_isPushout {A A' B B'} f g f' g' sq hg := by
    obtain ⟨h1, h2⟩ := (monoQis_iff f).1 hg
    have : Mono f' := by rw [← sq.inl_isoPushout_inv]; infer_instance
    rw [monoQis_iff]
    refine ⟨this, acyclic_of_iso ?_ h2⟩
    have := isIso_cokernel_map_of_isPushout sq.flip
    exact asIso (cokernel.map _ _ _ _ sq.flip.w)

section Colimits

variable {J : Type*} [Category J]

lemma exact_of_evaluation (S : ShortComplex (J ⥤ C))
    (h : ∀ j, (S.map ((evaluation J C).obj j)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply Functor.isZero
  intro j
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h j)).of_iso
    (S.mapHomologyIso ((evaluation J C).obj j)).symm

variable [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- Colimits of shape `J` of complexes exact in degree `i` are exact in degree `i`, when
colimits of shape `J` are exact in `C`. -/
lemma exactAt_of_isColimit (K : J ⥤ HomologicalComplex C c) {cc : Cocone K} (hcc : IsColimit cc)
    (i : ι) (h : ∀ j, (K.obj j).ExactAt i) : cc.pt.ExactAt i := by
  let S : ShortComplex (J ⥤ C) :=
    { X₁ := K ⋙ eval C c (c.prev i)
      X₂ := K ⋙ eval C c i
      X₃ := K ⋙ eval C c (c.next i)
      f := { app j := (K.obj j).d (c.prev i) i }
      g := { app j := (K.obj j).d i (c.next i) }
      zero := by ext j; simp }
  have hS : S.Exact := exact_of_evaluation S (fun j => ((K.obj j).exactAt_iff i).1 (h j))
  rw [exactAt_iff]
  exact colim.exact_mapShortComplex hS (isColimitOfPreserves (eval C c (c.prev i)) hcc)
    (isColimitOfPreserves (eval C c i) hcc) (isColimitOfPreserves (eval C c (c.next i)) hcc)
    (cc.pt.d (c.prev i) i) (cc.pt.d i (c.next i))
    (fun j => (cc.ι.app j).comm _ _) (fun j => (cc.ι.app j).comm _ _)

lemma acyclic_of_isColimit (K : J ⥤ HomologicalComplex C c) {cc : Cocone K} (hcc : IsColimit cc)
    (h : ∀ j, (K.obj j).Acyclic) : cc.pt.Acyclic :=
  fun i => exactAt_of_isColimit K hcc i (fun j => h j i)

instance monoQis_isStableUnderColimitsOfShape :
    (monoQis (C := C) (c := c)).IsStableUnderColimitsOfShape J where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    have : ∀ j, Mono (f.app j) := fun j => (hf j).1
    have : Mono f := NatTrans.mono_of_mono_app f
    have hmono : Mono φ := colim.map_mono' f h₁ h₂ φ hφ
    let c₃ := colimit.cocone (cokernel f)
    let g : c₂.pt ⟶ c₃.pt := h₂.desc (Cocone.mk _ (cokernel.π f ≫ c₃.ι))
    have hg : ∀ j, c₂.ι.app j ≫ g = (cokernel.π f).app j ≫ c₃.ι.app j := fun j =>
      h₂.fac (Cocone.mk _ (cokernel.π f ≫ c₃.ι)) j
    let S : ShortComplex (J ⥤ HomologicalComplex C c) :=
      ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
    have hE := colim.exact_mapShortComplex hS h₁ h₂ (colimit.isColimit _) φ g hφ hg
    have hepi : Epi g := colim.map_epi' (cokernel.π f) c₂ (colimit.isColimit _) g hg
    have hSE : (colim.mapShortComplex S h₁ c₂ c₃ φ g hφ hg).ShortExact :=
      { exact := hE, mono_f := hmono, epi_g := hepi }
    refine ⟨hmono, quasiIso_f_of_acyclic hSE ?_⟩
    refine acyclic_of_isColimit (cokernel f) (colimit.isColimit _) (fun j => ?_)
    exact acyclic_of_iso (PreservesCokernel.iso ((evaluation J _).obj j) f).symm
      ((monoQis_iff _).1 (hf j)).2

instance monoQis_isStableUnderFilteredColimits [HasFilteredColimitsOfSize.{w₁, w₂} C]
    [AB5OfSize.{w₁, w₂} C] :
    MorphismProperty.IsStableUnderFilteredColimits.{w₁, w₂} (monoQis (C := C) (c := c)) where
  isStableUnderColimitsOfShape J _ _ := by infer_instance

end Colimits

instance monoQis_isMultiplicative : (monoQis (C := C) (c := c)).IsMultiplicative where
  id_mem _ := ⟨inferInstance, inferInstance⟩
  comp_mem f g hf hg := by
    have := hf.1; have := hf.2; have := hg.1; have := hg.2
    exact ⟨inferInstance, inferInstance⟩

instance monoQis_respectsIso : (monoQis (C := C) (c := c)).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ (fun f g e hf => by
    have := hf.1; have := hf.2
    refine ⟨?_, quasiIso_of_arrow_mk_iso f.hom g.hom e⟩
    exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).1 hf.1)

instance monoQis_isStableUnderRetracts : (monoQis (C := C) (c := c)).IsStableUnderRetracts where
  of_retract {X Y Z W} f g h hg := by
    have := hg.1; have := hg.2
    exact ⟨(MorphismProperty.monomorphisms _).of_retract h hg.1, quasiIso_of_retractArrow h⟩

end Complexes

/-! ## Simplicial chains of anodyne extensions -/

section Anodyne

open HomologicalComplex MorphismProperty

variable {C : Type u} [Category.{w} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The chain complex functor with coefficients in `R`. -/
noncomputable abbrev chains : SSet.{w} ⥤ ChainComplex C ℕ := (SSet.chainComplexFunctor C).obj R

lemma preservesColimitsOfShape_chains (J : Type*) [Category J]
    [HasColimitsOfShape J (Type w)] : PreservesColimitsOfShape J (chains R) := by
  apply preservesColimitsOfShape_of_eval
  intro n
  have h1 : PreservesColimitsOfShape J ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋n⦌)) :=
    inferInstance
  have h2 : PreservesColimitsOfShape J (sigmaConst.obj R) :=
    (sigmaConstAdj R).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape J ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋n⦌) ⋙
      sigmaConst.obj R) := comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso
    (F := (evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋n⦌) ⋙ sigmaConst.obj R)
    (NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl))

instance preservesColimitsOfSize_chains : PreservesColimitsOfSize.{w, w} (chains R) :=
  ⟨fun {J} _ => preservesColimitsOfShape_chains R J⟩

instance preservesColimitsOfSize_chains₀ : PreservesColimitsOfSize.{0, 0} (chains R) :=
  ⟨fun {J} _ => preservesColimitsOfShape_chains R J⟩

instance inverseImage_chains_isStableUnderCobaseChange :
    ((monoQis (C := C) (c := .down ℕ)).inverseImage (chains R)).IsStableUnderCobaseChange where
  of_isPushout sq hf := (monoQis (C := C)).of_isPushout (sq.map (chains R)) hf

lemma horn_mem {n : ℕ} (i : Fin (n + 2)) :
    (monoQis (C := C) (c := .down ℕ)).inverseImage (chains R) (Λ[n + 1, i].ι) := by
  refine ⟨inferInstanceAs (Mono (SSet.chainComplexMap (SSetPair.of Λ[n + 1, i].ι).hom R)), ?_⟩
  rw [quasiIso_iff]
  intro d
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_horn.{w} i R d

lemma J_le : modelCategoryQuillen.J.{w} ≤
    (monoQis (C := C) (c := .down ℕ)).inverseImage (chains R) := by
  intro _ _ f hf
  simp only [modelCategoryQuillen.J, iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact horn_mem R i

variable [AB4OfSize.{w} C]

lemma coproducts_le : coproducts.{w} (modelCategoryQuillen.J.{w}) ≤
    (monoQis (C := C) (c := .down ℕ)).inverseImage (chains R) := by
  intro _ _ f hf
  rw [coproducts_iff] at hf
  obtain ⟨T, ⟨X₁, X₂, c₁, c₂, h₁, h₂, φ, hφ⟩⟩ := hf
  exact IsStableUnderColimitsOfShape.condition (W := monoQis (C := C) (c := .down ℕ))
    (X₁ ⋙ chains R) (X₂ ⋙ chains R) ((chains R).mapCocone c₁) ((chains R).mapCocone c₂)
    (isColimitOfPreserves _ h₁) (isColimitOfPreserves _ h₂) (Functor.whiskerRight φ (chains R))
    (fun j => J_le R _ (hφ j)) _ (fun j => by
      simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp]
      congr 1
      exact h₁.fac _ j)

instance preservesWellOrderContinuousOfShape_chains :
    PreservesWellOrderContinuousOfShape ℕ (chains R) where

variable [HasFilteredColimitsOfSize.{0, 0} C] [AB5OfSize.{0, 0} C]

/-- **Anodyne extensions induce monomorphic quasi-isomorphisms of simplicial chain complexes**,
with coefficients in any object `R` of an abelian category with exact coproducts and exact
filtered colimits (e.g. `ModuleCat ℤ`). -/
theorem monoQis_chains_of_anodyne {X Y : SSet.{w}} (f : X ⟶ Y) (hf : anodyneExtensions f) :
    monoQis ((chains R).map f) := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hf
  obtain ⟨X', Y', g, hfg, hg⟩ := hf
  refine (monoQis (C := C) (c := .down ℕ)).of_retract (hfg.map (chains R)) ?_
  refine (monoQis (C := C) (c := .down ℕ)).transfiniteCompositionsOfShape_le ℕ _
    (transfiniteCompositionsOfShape_map_of_preserves ℕ (chains R) g ?_)
  refine transfiniteCompositionsOfShape_monotone ℕ ?_ _ hg
  rw [pushouts_le_iff]
  exact coproducts_le R

/-- **Anodyne extensions induce isomorphisms on simplicial homology.** -/
theorem isIso_homologyMap_of_anodyne {X Y : SSet.{w}} (f : X ⟶ Y) (hf : anodyneExtensions f)
    (d : ℕ) : IsIso (SSet.homologyMap f R d) := by
  have := (monoQis_chains_of_anodyne R f hf).2
  exact (quasiIsoAt_iff_isIso_homologyMap _ d).1 inferInstance

end Anodyne

end NaturalCoherence.AnodyneHomology
