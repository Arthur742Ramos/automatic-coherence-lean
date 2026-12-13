import NaturalCoherence.WeakContractible

/-!
# The obstruction to natural fillers

* `weaklyContractible_of_isContractibleKan_free`: the converse of the bridge, so that
  `weaklyContractible_iff_isContractibleKan_free : WeaklyContractible A ↔ IsContractibleKan (U F A)`.
* `exists_naturalFiller_iff`: a uniform boundary `b` has a strictly natural filler iff `b`
  itself extends along `∂Δ[n] ⟶ Δ[n]` in `U F A` (the universal instance is the only obstruction).
* `forall_exists_naturalFiller_iff`: **every** uniform boundary of every dimension has a strictly
  natural filler iff `A` is weakly contractible.
* `disc T`, `discKan T`: a discrete simplicial set, and the same with its (unique) chosen fillers.
* `not_exists_naturalFiller_twoPointBoundary`: for the input shape `∂Δ[1]` (two points) the
  uniform `1`-boundary `twoPointBoundary` given by the unit has no strictly natural filler (tested
  on `discKan (ULift Bool)`); hence (`not_weaklyContractible_boundaryOne`) `∂Δ[1]` is not weakly
  contractible.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra

open modelCategoryQuillen

universe u

namespace NaturalCoherence

variable {A : SSet.{u}}

/-! ### An empty input has an empty free replacement -/

lemma isEmpty_obj_of_isEmpty_vertices {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌))
    (k : SimplexCategoryᵒᵖ) : IsEmpty (X.obj k) :=
  ⟨fun a => h.false (X.map (SimplexCategory.const ⦋0⦌ k.unop 0).op a)⟩

/-- The map to the empty simplicial set from a simplicial set without vertices. -/
def toEmptyOfIsEmpty {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) : X ⟶ Free.emptySSet where
  app k := ↾fun a => ((isEmpty_obj_of_isEmpty_vertices h k).false a).elim
  naturality k _ _ := by
    ext a
    exact ((isEmpty_obj_of_isEmpty_vertices h k).false a).elim

/-- Stage maps to the empty simplicial set. -/
noncomputable def stageToEmpty (A : SSet.{u}) (h : A ⟶ Free.emptySSet) :
    ∀ m, Free.X A m ⟶ Free.emptySSet
  | 0 => h
  | m + 1 => Free.descX A m (stageToEmpty A h m)
      (fun hN => (Free.not_horn_to_empty (hN.1.map ≫ stageToEmpty A h m)).elim)
      (fun hN => (Free.not_horn_to_empty (hN.1.map ≫ stageToEmpty A h m)).elim)

/-- If `U F A` is a contractible Kan complex, `A` has a vertex. -/
lemma nonempty_vertices_of_isContractibleKan_free (h : IsContractibleKan (free A).X) :
    Nonempty (A _⦋0⦌) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨g⟩ := h.nonempty
  let φ : (free A).X ⟶ Free.emptySSet :=
    Free.descStages A (stageToEmpty A (toEmptyOfIsEmpty hne))
      (fun m => Free.incl_descX A m _ _ _)
  exact ((g ≫ φ).app _ (yonedaEquiv (𝟙 _)) : PEmpty).elim

/-! ### The converse of the bridge -/

lemma IsContractibleKan.rlp_toPt {W : SSet.{u}} (hW : IsContractibleKan W) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toPt W) := by
  have : toPt W = terminal.from W ≫ (terminalIsoIsTerminal stdSimplex.isTerminalObj₀).hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [this]
  exact MorphismProperty.comp_mem _ _ _ hW (MorphismProperty.rlp_of_isIso _ _)

/-- Postcomposition `Fun(B, W) ⟶ Fun(B, Δ[0])` is a trivial fibration when `W` is contractible. -/
lemma ihom_map_toPt_rlp (B : SSet.{u}) {W : SSet.{u}} (hW : IsContractibleKan W) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((ihom B).map (toPt W)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  let sq₁₂ := Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet.{u}) (initial.to B)
    ∂Δ[m].ι initialIsInitial
  have key := (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to B) (toPt W)
      initialIsInitial)).1
  apply key
  have : Mono sq₁₂.ι := by
    change Mono (B ◁ ∂Δ[m].ι)
    exact ⟨fun u v huv => by
      apply CartesianMonoidalCategory.hom_ext
      · simpa using huv =≫ fst _ _
      · have := huv =≫ snd _ _
        simp only [Category.assoc, whiskerLeft_snd] at this
        simp only [← Category.assoc] at this
        exact (cancel_mono _).1 this⟩
  exact hW.rlp_toPt _ this

/-- **Converse of the bridge.** If `U F A` is a contractible Kan complex, `A` is weakly
contractible. -/
theorem weaklyContractible_of_isContractibleKan_free (hR : IsContractibleKan (free A).X) :
    WeaklyContractible A := by
  set R := (free A).X
  obtain ⟨a⟩ := nonempty_vertices_of_isContractibleKan_free hR
  obtain ⟨r₀⟩ := hR.nonempty
  -- the identity of `R` is connected to a constant map in `Fun(R, R)`
  have hcontr : π₀.mk (vtx (𝟙 R)) = π₀.mk (vtx (toPt R ≫ r₀)) := by
    obtain ⟨γ⟩ := nonempty_edge_of_rlp _ (ihom_map_toPt_rlp R hR)
      (e₀ := vtx (𝟙 R)) (e₁ := vtx (toPt R ≫ r₀))
      (Edge.ofEq (Edge.id _) rfl (by
        rw [ihom_map_vtx, ihom_map_vtx]
        congr 1))
    exact π₀.sound γ
  intro Z _
  have hZ : Fibration (terminal.from Z) := by
    change IsFibrant Z
    infer_instance
  constructor
  · intro c c' h
    induction c using π₀.rec with | mk u =>
    induction c' using π₀.rec with | mk u' =>
    have := congrArg (mapπ₀ ((MonoidalClosed.pre (yonedaEquiv.symm a)).app Z)) h
    simp only [mapπ₀_mk] at this
    rw [← vtx_ev u, ← vtx_ev u', pre_app_vtx, pre_app_vtx, pre_app_vtx, pre_app_vtx,
      ← Category.assoc, ← Category.assoc,
      show yonedaEquiv.symm a ≫ toPt A = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp, Category.id_comp] at this
    simpa only [vtx_ev] using this
  · intro c
    induction c using π₀.rec with | mk w =>
    have sq : CommSq (ev w) (unit A) (terminal.from Z) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have := unit_anodyne A _ ((HomotopicalAlgebra.fibration_iff _).1 hZ)
    refine ⟨π₀.mk (vtx (r₀ ≫ sq.lift)), ?_⟩
    have h₁ := congrArg (mapπ₀ ((MonoidalClosed.pre (unit A)).app Z))
      (congrArg (mapπ₀ ((ihom R).map sq.lift)) hcontr)
    simp only [mapπ₀_mk, ihom_map_vtx, pre_app_vtx, Category.id_comp, sq.fac_left,
      vtx_ev] at h₁
    rw [mapπ₀_mk, pre_app_vtx, h₁, Category.assoc, ← Category.assoc (unit A) (toPt R),
      show unit A ≫ toPt R = toPt A from stdSimplex.isTerminalObj₀.hom_ext _ _]

/-- **Weak contractibility of the input is exactly contractibility of its free replacement.** -/
theorem weaklyContractible_iff_isContractibleKan_free :
    WeaklyContractible A ↔ IsContractibleKan (free A).X :=
  ⟨isContractibleKan_free, weaklyContractible_of_isContractibleKan_free⟩

/-! ### The obstruction -/

variable {n : ℕ}

/-- A natural filler of a uniform boundary `b`. -/
def IsNaturalFiller (b : UniformBoundary A n) (ω : NatOp A (Δ[n] : SSet.{u})) : Prop :=
  ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X), ∂Δ[n].ι ≫ ω.op K x = b.eval K x

/-- **The universal instance is the only obstruction.** A uniform boundary has a strictly natural
filler iff it extends along `∂Δ[n] ⟶ Δ[n]` in `U F A`, iff its simplicial set of natural fillers
has a vertex. -/
theorem exists_naturalFiller_iff (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔ ∃ σ : Δ[n] ⟶ (free A).X, ∂Δ[n].ι ≫ σ = b := by
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω.op (free A) (unit A), by rw [hω, b.eval_universal]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨(NatOp.equiv A _).symm σ, fun K x => ?_⟩
    rw [NatOp.equiv_symm_op, ← Category.assoc, hσ]
    rfl

theorem exists_naturalFiller_iff_nonempty (b : UniformBoundary A n) :
    (∃ ω, IsNaturalFiller b ω) ↔ Nonempty (NaturalFillers b 0) := by
  rw [exists_naturalFiller_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(naturalFillersEquiv b 0).symm ⟨fst _ _ ≫ σ, ?_⟩⟩
    rw [← Category.assoc, whiskerRight_fst, Category.assoc, hσ]
  · rintro ⟨F⟩
    obtain ⟨H, hH⟩ := naturalFillersEquiv b 0 F
    refine ⟨CartesianMonoidalCategory.lift (𝟙 _) (toPt _) ≫ H, ?_⟩
    have : ∂Δ[n].ι ≫ CartesianMonoidalCategory.lift (𝟙 _) (toPt _) =
        CartesianMonoidalCategory.lift (𝟙 _) (toPt _) ≫ (∂Δ[n].ι ▷ Δ[0]) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← Category.assoc, this, Category.assoc, hH, ← Category.assoc]
    simp

/-- **Obstruction corollary.** Every uniform boundary, of every dimension, has a strictly natural
filler if and only if the input shape `A` is weakly contractible. -/
theorem forall_exists_naturalFiller_iff :
    (∀ (n : ℕ) (b : UniformBoundary A n), ∃ ω, IsNaturalFiller b ω) ↔ WeaklyContractible A := by
  constructor
  · intro h
    apply weaklyContractible_of_isContractibleKan_free
    unfold IsContractibleKan
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {b t} sq => ?_⟩
    obtain ⟨σ, hσ⟩ := (exists_naturalFiller_iff b).1 (h n b)
    exact ⟨⟨{ l := σ, fac_left := hσ, fac_right := terminal.hom_ext _ _ }⟩⟩
  · intro hA n b
    exact exists_naturalFiller_of_weaklyContractible hA b

/-- In particular, if `A` is not weakly contractible there is a uniform boundary without a
strictly natural filler. -/
theorem exists_boundary_without_naturalFiller (hA : ¬ WeaklyContractible A) :
    ∃ (n : ℕ) (b : UniformBoundary A n), ∀ ω, ¬ IsNaturalFiller b ω := by
  by_contra h
  push Not at h
  exact hA (forall_exists_naturalFiller_iff.1 h)

/-! ### Discrete chosen Kan complexes -/

/-- The discrete (constant) simplicial set on a type `T`. -/
def disc (T : Type u) : SSet.{u} := (Functor.const _).obj T

/-- A vertex of a discrete simplicial set. -/
def discPt {T : Type u} (t : T) : disc T _⦋0⦌ := t

/-- The constant map to a discrete simplicial set. -/
def discConst (X : SSet.{u}) {T : Type u} (t : T) : X ⟶ disc T where
  app _ := ↾fun _ => t

@[simp]
lemma comp_discConst {X Y : SSet.{u}} {T : Type u} (f : X ⟶ Y) (t : T) :
    f ≫ discConst Y t = discConst X t := rfl

lemma discConst_injective {T : Type u} {X : SSet.{u}} (x : X _⦋0⦌) {t t' : T}
    (h : discConst X t = discConst X t') : t = t' :=
  congrArg (fun f : X ⟶ disc T => f.app _ x) h

/-- Every map from a standard simplex to a discrete simplicial set is constant. -/
lemma eq_discConst {T : Type u} {m : ℕ} (f : Δ[m] ⟶ disc T) :
    f = discConst _ (yonedaEquiv f) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply f]
  rfl

/-- Every horn in a discrete simplicial set is constant. -/
lemma horn_eq_discConst {T : Type u} {n : ℕ} {i : Fin (n + 2)}
    (h : (Λ[n + 1, i] : SSet.{u}) ⟶ disc T) : ∃ t : T, h = discConst _ t := by
  let t : ∀ j : Fin (n + 2), j ≠ i → T := fun j hj => yonedaEquiv (horn.ι i j hj ≫ h)
  have ht : ∀ j hj, horn.ι i j hj ≫ h = discConst _ (t j hj) := fun j hj => eq_discConst _
  have hall : ∀ j hj k hk, t j hj = t k hk := by
    cases n with
    | zero =>
      intro j hj k hk
      have : j = k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      subst this; rfl
    | succ n =>
      have key : ∀ j hj k hk, j < k → t j hj = t k hk := by
        intro j hj k hk hjk
        have := (horn.IsCompatible.of_hom h) j k hj hk hjk
        dsimp only at this
        rw [ht, ht, comp_discConst, comp_discConst] at this
        exact discConst_injective (stdSimplex.const n 0 (Opposite.op ⦋0⦌)) this
      intro j hj k hk
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact key j hj k hk hjk
      · rfl
      · exact (key k hk j hj hjk).symm
  refine ⟨t (i.succAbove 0) (Fin.succAbove_ne i 0), horn.hom_ext' fun j hj => ?_⟩
  rw [ht, comp_discConst, hall]

/-- A discrete simplicial set, with its (unique) chosen fillers: constant simplices. -/
noncomputable abbrev discKan (T : Type u) : ChosenKan.{u} where
  X := disc T
  fill h := discConst _ (horn_eq_discConst h).choose
  fill_spec h := by rw [comp_discConst, ← (horn_eq_discConst h).choose_spec]

/-! ### An explicit obstruction: two points -/

/-- The uniform `1`-boundary on the input shape `∂Δ[1]` (two points) given by the unit. -/
noncomputable abbrev twoPointBoundary : UniformBoundary (∂Δ[1] : SSet.{u}) 1 := unit _

/-- **No strictly natural edge between two independent points.** The uniform boundary
`twoPointBoundary` has no strictly natural filler: in the discrete chosen Kan complex on
`Bool`, the input picking `false` and `true` has no edge between them. -/
theorem not_exists_naturalFiller_twoPointBoundary :
    ¬ ∃ ω, IsNaturalFiller (twoPointBoundary.{u}) ω := by
  rintro ⟨ω, hω⟩
  let x : (∂Δ[1] : SSet.{u}) ⟶ disc (ULift.{u} Bool) :=
    BoundaryOne.desc (discPt (ULift.up false)) (discPt (ULift.up true))
  have h := hω (discKan (ULift.{u} Bool)) x
  obtain ⟨t, ht⟩ : ∃ t : ULift.{u} Bool, ω.op (discKan _) x = discConst _ t :=
    ⟨_, eq_discConst (ω.op (discKan (ULift.{u} Bool)) x)⟩
  rw [UniformBoundary.eval, unit_lift, ht] at h
  change discConst _ t = x at h
  have h₀ := congrArg (boundary.ι (1 : Fin 2) ≫ ·) h
  have h₁ := congrArg (boundary.ι (0 : Fin 2) ≫ ·) h
  simp only [comp_discConst, x] at h₀ h₁
  rw [BoundaryOne.ι_one_desc] at h₀
  rw [BoundaryOne.ι_zero_desc] at h₁
  have := congrArg yonedaEquiv (h₀.symm.trans h₁)
  simp only [Equiv.apply_symm_apply] at this
  exact absurd (congrArg ULift.down this) (by decide)

/-- Consequently, `∂Δ[1]` is not weakly contractible. -/
theorem not_weaklyContractible_boundaryOne : ¬ WeaklyContractible (∂Δ[1] : SSet.{u}) :=
  fun h => not_exists_naturalFiller_twoPointBoundary
    (exists_naturalFiller_of_weaklyContractible h _)

end NaturalCoherence

namespace NaturalCoherence

/-- **A positive instance.** `Δ[0]` is weakly contractible. -/
theorem weaklyContractible_stdSimplex_zero : WeaklyContractible (Δ[0] : SSet.{u}) := by
  intro Z _
  have h : toPt (Δ[0] : SSet.{u}) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, MonoidalClosed.pre_id]
  have : mapπ₀ ((𝟙 (ihom (Δ[0] : SSet.{u})) : ihom Δ[0] ⟶ ihom Δ[0]).app Z) = id :=
    funext fun c => mapπ₀_id_apply c
  rw [this]
  exact Function.bijective_id

end NaturalCoherence
