import NaturalCoherence.Free
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The universal property of the free chosen Kan complex

* `NaturalCoherence.lift`: every `x : A ⟶ U K` extends to a strict map `F A ⟶ K`;
* `NaturalCoherence.lift_unique`: the strict extension is unique;
* `NaturalCoherence.homEquiv`, `NaturalCoherence.freeFunctor`, `NaturalCoherence.adjunction`:
  `F ⊣ U` as functors between simplicial sets and chosen Kan complexes with strict maps;
* `NaturalCoherence.unit_anodyne`: the unit `A ⟶ U F A` is an anodyne extension (it has the
  left lifting property against every Kan fibration), and it is a monomorphism.
* `NaturalCoherence.Free.fill_new`: the chosen filler of a horn that is new at a stage is exactly the
  simplex attached for it (the construction is intensional: one simplex per new horn).
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

namespace Free

variable (A : SSet.{u})

/-- Maps out of `F A` from compatible stage maps. -/
noncomputable def descStages {Y : SSet.{u}} (f : ∀ m, X A m ⟶ Y)
    (hf : ∀ m, incl A m ≫ f (m + 1) = f m) : obj A ⟶ Y :=
  colimit.desc (diagram A)
    ⟨Y, NatTrans.ofSequence (G := (Functor.const ℕ).obj Y) f (fun m => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (hf m).trans (Category.comp_id _).symm)⟩

@[reassoc (attr := simp)]
lemma ιStage_descStages {Y : SSet.{u}} (f : ∀ m, X A m ⟶ Y)
    (hf : ∀ m, incl A m ≫ f (m + 1) = f m) (m : ℕ) :
    ιStage A m ≫ descStages A f hf = f m :=
  colimit.ι_desc _ _

lemma obj_hom_ext {Y : SSet.{u}} {f g : obj A ⟶ Y} (h : ∀ m, ιStage A m ≫ f = ιStage A m ≫ g) :
    f = g :=
  colimit.hom_ext h

lemma map_ιStage' {i j : ℕ} (hij : i ≤ j) :
    (diagram A).map (homOfLE hij) ≫ ιStage A j = ιStage A i :=
  map_ιStage A (homOfLE hij)

/-- Any two least-stage factorizations agree. -/
instance {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Subsingleton (Least A h) := ⟨fun L L' => by
  obtain ⟨m, g, fac, least⟩ := L
  obtain ⟨m', g', fac', least'⟩ := L'
  have hm : m = m' := le_antisymm (not_lt.1 fun hlt => least m' hlt ⟨g', fac'⟩)
    (not_lt.1 fun hlt => least' m hlt ⟨g, fac⟩)
  subst hm
  have : g = g' := (cancel_mono (ιStage A m)).1 (fac.trans fac'.symm)
  subst this
  rfl⟩

/-- The filler determined by any least-stage factorization. -/
noncomputable def fillOf {n : ℕ} {i : Fin (n + 2)} {h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A}
    (L : Least A h) : Δ[n + 1] ⟶ obj A :=
  cellX A L.m ⟨⟨n, i, L.g⟩, least_isNew A h L⟩ ≫ ιStage A (L.m + 1)

lemma fill_eq_fillOf {n : ℕ} {i : Fin (n + 2)} {h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A}
    (L : Least A h) : fill A h = fillOf A L := by
  rw [Subsingleton.elim L (least A h)]
  rfl

/-- The least-stage factorization of a horn which is new at stage `m`. -/
noncomputable def leastOfNew (m : ℕ) (hN : (stage A m).New) :
    Least A (hN.1.map ≫ ιStage A m) where
  m := m
  g := hN.1.map
  fac := rfl
  least := by
    rintro m' hm' ⟨g', hg'⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    apply hN.2
    obtain ⟨g'', hg''⟩ : ∃ g'' : (Λ[hN.1.n + 1, hN.1.i] : SSet.{u}) ⟶ X A k,
        g'' ≫ ιStage A k = g' ≫ ιStage A m' :=
      ⟨g' ≫ (diagram A).map (homOfLE (show m' ≤ k by omega)),
        (Category.assoc _ _ _).trans (congrArg (g' ≫ ·) (map_ιStage' A _))⟩
    refine ⟨g'', ?_⟩
    change g'' ≫ incl A k = hN.1.map
    apply (cancel_mono (ιStage A (k + 1))).1
    rw [Category.assoc, incl_ιStage, hg'', hg']

/-- **Intensionality.** The chosen filler of a horn that is new at stage `m` is the simplex
attached for it at that stage. -/
lemma fill_new (m : ℕ) (hN : (stage A m).New) :
    fill A (hN.1.map ≫ ιStage A m) = cellX A m hN ≫ ιStage A (m + 1) := by
  rw [fill_eq_fillOf A (leastOfNew A m hN)]
  rfl

end Free

open Free

variable {A : SSet.{u}}

/-- The stage maps of the strict extension. -/
noncomputable def extStage (K : ChosenKan.{u}) (x : A ⟶ K.X) : ∀ m, X A m ⟶ K.X
  | 0 => x
  | m + 1 => descX A m (extStage K x m)
      (fun h => K.fill (h.1.map ≫ extStage K x m)) (fun h => K.fill_spec _)

lemma extStage_succ (K : ChosenKan.{u}) (x : A ⟶ K.X) (m : ℕ) :
    extStage K x (m + 1) = descX A m (extStage K x m)
      (fun h => K.fill (h.1.map ≫ extStage K x m)) (fun h => K.fill_spec _) := rfl

lemma incl_extStage (K : ChosenKan.{u}) (x : A ⟶ K.X) (m : ℕ) :
    incl A m ≫ extStage K x (m + 1) = extStage K x m := by
  rw [extStage_succ, incl_descX]

/-- The strict extension `x̄ : F A ⟶ K` of `x : A ⟶ U K`. -/
noncomputable def lift (K : ChosenKan.{u}) (x : A ⟶ K.X) : free A ⟶ K where
  hom := descStages A (extStage K x) (incl_extStage K x)
  strict {n i} h := by
    have e1 : (free A).fill h =
        cellX A (least A h).m (leastNew A h) ≫ ιStage A ((least A h).m + 1) := rfl
    rw [e1, Category.assoc, ιStage_descStages, extStage_succ, cellX_descX]
    show K.fill ((least A h).g ≫ extStage K x (least A h).m) =
      K.fill (h ≫ descStages A (extStage K x) (incl_extStage K x))
    congr 1
    conv_rhs => rw [← (least A h).fac]
    rw [Category.assoc, ιStage_descStages]

@[reassoc (attr := simp)]
lemma unit_lift (K : ChosenKan.{u}) (x : A ⟶ K.X) : unit A ≫ (lift K x).hom = x :=
  ιStage_descStages A (extStage K x) (incl_extStage K x) 0

/-- **Uniqueness of strict extensions.** -/
lemma lift_unique (K : ChosenKan.{u}) (x : A ⟶ K.X) (f : free A ⟶ K)
    (hf : unit A ≫ f.hom = x) : f = lift K x := by
  ext : 1
  apply obj_hom_ext
  intro m
  change ιStage A m ≫ f.hom = ιStage A m ≫ descStages A (extStage K x) (incl_extStage K x)
  rw [ιStage_descStages]
  induction m with
  | zero => exact hf
  | succ m ih =>
    apply X_succ_hom_ext A m
    · rw [incl_ιStage_assoc, ih, incl_extStage]
    · intro hN
      rw [extStage_succ, cellX_descX, ← Category.assoc, ← fill_new,
        show Free.fill A (hN.1.map ≫ ιStage A m) = (free A).fill (hN.1.map ≫ ιStage A m) from rfl,
        f.strict, Category.assoc, ih]

lemma hom_ext_of_unit {K : ChosenKan.{u}} {f g : free A ⟶ K}
    (h : unit A ≫ f.hom = unit A ≫ g.hom) : f = g :=
  (lift_unique K _ f h).trans (lift_unique K _ g rfl).symm

/-- **The universal property.** Strict maps `F A ⟶ K` correspond to simplicial maps
`A ⟶ U K` by restriction along the unit. -/
noncomputable def homEquiv (A : SSet.{u}) (K : ChosenKan.{u}) : (free A ⟶ K) ≃ (A ⟶ K.X) where
  toFun f := unit A ≫ f.hom
  invFun x := lift K x
  left_inv f := (lift_unique K _ f rfl).symm
  right_inv x := unit_lift K x

lemma homEquiv_naturality (A : SSet.{u}) (K L : ChosenKan.{u}) (g : K ⟶ L) (h : free A ⟶ K) :
    homEquiv A L (h ≫ g) = homEquiv A K h ≫ ChosenKan.forget.map g := by
  show unit A ≫ (h ≫ g).hom = (unit A ≫ h.hom) ≫ g.hom
  rw [ChosenKan.comp_hom, Category.assoc]

/-- The free functor `F : SSet ⥤ ChosenKan`. -/
noncomputable def freeFunctor : SSet.{u} ⥤ ChosenKan.{u} :=
  Adjunction.leftAdjointOfEquiv (G := ChosenKan.forget) (F_obj := free) homEquiv
    homEquiv_naturality

/-- **The adjunction `F ⊣ U`.** -/
noncomputable def adjunction : freeFunctor.{u} ⊣ ChosenKan.forget.{u} :=
  Adjunction.adjunctionOfEquivLeft _ _

lemma lift_comp_strict {K L : ChosenKan.{u}} (x : A ⟶ K.X) (g : K ⟶ L) :
    lift K x ≫ g = lift L (x ≫ g.hom) :=
  lift_unique L _ _ (by simp)

/-! ### The unit is an anodyne extension -/

section Anodyne

open HomotopicalAlgebra modelCategoryQuillen

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (t : A ⟶ E) (b : (free A).X ⟶ B)
  (w : t ≫ p = unit A ≫ b)

omit [Fibration p] in
lemma liftSq (m : ℕ) (l : { l : X A m ⟶ E // l ≫ p = ιStage A m ≫ b }) (h : (stage A m).New) :
    CommSq (h.1.map ≫ l.1) Λ[h.1.n + 1, h.1.i].ι p (cellX A m h ≫ ιStage A (m + 1) ≫ b) :=
  ⟨by rw [Category.assoc, l.2, horn_cellX_assoc, incl_ιStage_assoc]⟩

/-- Stage-wise lifts against a Kan fibration. -/
noncomputable def liftStage : ∀ m, { l : X A m ⟶ E // l ≫ p = ιStage A m ≫ b }
  | 0 => ⟨t, w⟩
  | m + 1 =>
    ⟨descX A m (liftStage m).1 (fun h => (liftSq p b m (liftStage m) h).lift)
      (fun h => (liftSq p b m (liftStage m) h).fac_left), by
      apply X_succ_hom_ext A m
      · rw [incl_descX_assoc, (liftStage m).2, incl_ιStage_assoc]
      · intro h
        rw [cellX_descX_assoc, (liftSq p b m (liftStage m) h).fac_right]⟩

lemma incl_liftStage (m : ℕ) :
    incl A m ≫ (liftStage p t b w (m + 1)).1 = (liftStage p t b w m).1 :=
  incl_descX A m (liftStage p t b w m).1 (fun h => (liftSq p b m (liftStage p t b w m) h).lift)
    (fun h => (liftSq p b m (liftStage p t b w m) h).fac_left)

/-- **The unit is an anodyne extension**: it has the left lifting property with respect to
every Kan fibration (Mathlib's `SSet.anodyneExtensions`). -/
theorem unit_anodyne (A : SSet.{u}) : anodyneExtensions (unit A) := by
  intro E B p hp
  rw [← HomotopicalAlgebra.fibration_iff] at hp
  refine ⟨fun {t b} sq => ⟨⟨{
    l := descStages A (fun m => (liftStage p t b sq.w m).1) (incl_liftStage p t b sq.w)
    fac_left := ιStage_descStages A _ _ 0
    fac_right := obj_hom_ext A (fun m => by
      rw [ιStage_descStages_assoc]
      exact (liftStage p t b sq.w m).2) }⟩⟩⟩

end Anodyne

end NaturalCoherence
