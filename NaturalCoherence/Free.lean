import NaturalCoherence.ChosenKan
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The free chosen Kan complex

For a simplicial set `A` we construct the free chosen Kan complex `F A` with unit
`ι : A ⟶ U (F A)`, intensionally, in stages:

* `X 0 = A`;
* `X (m + 1)` is obtained from `X m` by attaching **exactly one** `(n+1)`-simplex along every
  horn `Λ[n + 1, i] ⟶ X m` that does **not** factor through the previous stage (for `m = 0`:
  every horn of `A`).  This is a single pushout of a coproduct of horn inclusions.
* `F A` is the sequential colimit.

Every horn of `F A` factors through a finite stage (horns are finite, hence finitely presentable),
there is a least such stage, and the factorization there is a *new* horn of that stage. Its chosen
filler is the simplex attached for it.  All stage inclusions and colimit injections are monic.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

namespace Free

/-- A stage of the construction: the current simplicial set together with the previous one. -/
structure Stage : Type (u + 1) where
  prev : SSet.{u}
  cur : SSet.{u}
  inc : prev ⟶ cur

namespace Stage

variable (S : Stage.{u})

/-- Horns of the current stage that do not factor through the previous stage. -/
abbrev New : Type u :=
  { h : HornIn S.cur // ¬ ∃ g : (Λ[h.n + 1, h.i] : SSet.{u}) ⟶ S.prev, g ≫ S.inc = h.map }

/-- The coproduct of the new horns. -/
noncomputable abbrev hornSum : SSet.{u} := ∐ fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})

/-- The coproduct of the corresponding standard simplices. -/
noncomputable abbrev simplexSum : SSet.{u} := ∐ fun h : S.New => (Δ[h.1.n + 1] : SSet.{u})

/-- The coproduct of the horn inclusions. -/
noncomputable def attach : S.hornSum ⟶ S.simplexSum :=
  Limits.Sigma.map fun h => Λ[h.1.n + 1, h.1.i].ι

/-- The new horns, glued into the current stage. -/
noncomputable def glue : S.hornSum ⟶ S.cur :=
  Sigma.desc fun h => h.1.map

/-- The next simplicial set: attach one simplex along every new horn. -/
noncomputable abbrev next : SSet.{u} := pushout S.glue S.attach

/-- The inclusion of the current stage into the next one. -/
noncomputable def toNext : S.cur ⟶ S.next := pushout.inl _ _

/-- The simplex attached along a new horn. -/
noncomputable def cell (h : S.New) : Δ[h.1.n + 1] ⟶ S.next :=
  Sigma.ι (fun h : S.New => (Δ[h.1.n + 1] : SSet.{u})) h ≫ pushout.inr _ _

@[reassoc]
lemma ι_glue (h : S.New) :
    Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.glue = h.1.map :=
  Sigma.ι_comp_desc _ _

@[reassoc]
lemma ι_attach (h : S.New) :
    Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.attach =
      Λ[h.1.n + 1, h.1.i].ι ≫ Sigma.ι (fun h : S.New => (Δ[h.1.n + 1] : SSet.{u})) h :=
  Limits.Sigma.ι_map _ _

@[reassoc]
lemma horn_cell (h : S.New) : Λ[h.1.n + 1, h.1.i].ι ≫ S.cell h = h.1.map ≫ S.toNext := by
  calc Λ[h.1.n + 1, h.1.i].ι ≫ S.cell h
      = (Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.attach) ≫
          pushout.inr S.glue S.attach := by
        rw [ι_attach]; simp only [cell, Category.assoc]
    _ = Sigma.ι (fun h : S.New => (Λ[h.1.n + 1, h.1.i] : SSet.{u})) h ≫ S.glue ≫
          pushout.inl S.glue S.attach := by
        rw [Category.assoc, ← pushout.condition]
    _ = h.1.map ≫ S.toNext := by
        rw [← Category.assoc, ι_glue]; rfl

/-- The next stage. -/
noncomputable def step : Stage.{u} := ⟨S.cur, S.next, S.toNext⟩

instance mono_attach : Mono S.attach := by
  unfold attach; infer_instance

instance mono_toNext : Mono S.toNext := by
  have := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{u})
    (IsPushout.of_hasPushout S.glue S.attach) (S.mono_attach)
  exact this

/-- Maps out of the next stage: a map out of the current stage together with an extension of
each new horn. -/
noncomputable def descNext {Y : SSet.{u}} (x : S.cur ⟶ Y)
    (c : ∀ h : S.New, Δ[h.1.n + 1] ⟶ Y)
    (hc : ∀ h : S.New, Λ[h.1.n + 1, h.1.i].ι ≫ c h = h.1.map ≫ x) : S.next ⟶ Y :=
  pushout.desc x (Sigma.desc c) (by
    apply Sigma.hom_ext
    intro h
    rw [ι_glue_assoc, ι_attach_assoc, Sigma.ι_comp_desc]
    exact (hc h).symm)

@[reassoc (attr := simp)]
lemma toNext_descNext {Y : SSet.{u}} (x : S.cur ⟶ Y) (c : ∀ h : S.New, Δ[h.1.n + 1] ⟶ Y)
    (hc) : S.toNext ≫ S.descNext x c hc = x :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma cell_descNext {Y : SSet.{u}} (x : S.cur ⟶ Y) (c : ∀ h : S.New, Δ[h.1.n + 1] ⟶ Y)
    (hc) (h : S.New) : S.cell h ≫ S.descNext x c hc = c h := by
  rw [cell, Category.assoc, descNext, pushout.inr_desc]
  exact Sigma.ι_comp_desc _ _

lemma next_hom_ext {Y : SSet.{u}} {f g : S.next ⟶ Y} (h₁ : S.toNext ≫ f = S.toNext ≫ g)
    (h₂ : ∀ h : S.New, S.cell h ≫ f = S.cell h ≫ g) : f = g := by
  apply pushout.hom_ext h₁
  apply Sigma.hom_ext
  intro h
  have := h₂ h
  simp only [cell, Category.assoc] at this
  exact this

end Stage

variable (A : SSet.{u})

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- The unique map out of the empty simplicial set. -/
def emptyTo (Y : SSet.{u}) : emptySSet ⟶ Y where
  app _ := ↾fun (x : PEmpty) => x.elim
  naturality _ _ _ := by ext (x : PEmpty); exact x.elim

/-- No horn of dimension `≥ 1` maps to the empty simplicial set. -/
lemma not_horn_to_empty {n : ℕ} {i : Fin (n + 2)}
    (g : (Λ[n + 1, i] : SSet.{u}) ⟶ emptySSet) : False :=
  (g.app _ (horn.face i (i.succAbove 0) (Fin.succAbove_ne i 0))).elim

/-- The stages of the free construction on `A`. -/
noncomputable def stage : ℕ → Stage.{u}
  | 0 => ⟨emptySSet, A, emptyTo A⟩
  | m + 1 => (stage m).step

/-- The `m`-th stage simplicial set. -/
noncomputable abbrev X (m : ℕ) : SSet.{u} := (stage A m).cur

lemma stage_succ_prev (m : ℕ) : (stage A (m + 1)).prev = X A m := rfl

/-- The inclusion of stage `m` into stage `m + 1`. -/
noncomputable def incl (m : ℕ) : X A m ⟶ X A (m + 1) := (stage A m).toNext

lemma stage_succ_inc (m : ℕ) : (stage A (m + 1)).inc = incl A m := rfl

instance mono_incl (m : ℕ) : Mono (incl A m) := (stage A m).mono_toNext

/-- The simplex attached at stage `m + 1` along a new horn of stage `m`. -/
noncomputable def cellX (m : ℕ) (hN : (stage A m).New) : Δ[hN.1.n + 1] ⟶ X A (m + 1) :=
  (stage A m).cell hN

@[reassoc]
lemma horn_cellX (m : ℕ) (hN : (stage A m).New) :
    Λ[hN.1.n + 1, hN.1.i].ι ≫ cellX A m hN = hN.1.map ≫ incl A m :=
  (stage A m).horn_cell hN

/-- Maps out of stage `m + 1`. -/
noncomputable def descX {Y : SSet.{u}} (m : ℕ) (x : X A m ⟶ Y)
    (c : ∀ h : (stage A m).New, Δ[h.1.n + 1] ⟶ Y)
    (hc : ∀ h : (stage A m).New, Λ[h.1.n + 1, h.1.i].ι ≫ c h = h.1.map ≫ x) :
    X A (m + 1) ⟶ Y :=
  (stage A m).descNext x c hc

@[reassoc (attr := simp)]
lemma incl_descX {Y : SSet.{u}} (m : ℕ) (x : X A m ⟶ Y)
    (c : ∀ h : (stage A m).New, Δ[h.1.n + 1] ⟶ Y) (hc) :
    incl A m ≫ descX A m x c hc = x :=
  (stage A m).toNext_descNext x c hc

@[reassoc (attr := simp)]
lemma cellX_descX {Y : SSet.{u}} (m : ℕ) (x : X A m ⟶ Y)
    (c : ∀ h : (stage A m).New, Δ[h.1.n + 1] ⟶ Y) (hc) (h : (stage A m).New) :
    cellX A m h ≫ descX A m x c hc = c h :=
  (stage A m).cell_descNext x c hc h

lemma X_succ_hom_ext {Y : SSet.{u}} (m : ℕ) {f g : X A (m + 1) ⟶ Y}
    (h₁ : incl A m ≫ f = incl A m ≫ g)
    (h₂ : ∀ h : (stage A m).New, cellX A m h ≫ f = cellX A m h ≫ g) : f = g :=
  (stage A m).next_hom_ext h₁ h₂

/-- The sequential diagram of stages. -/
noncomputable abbrev diagram : ℕ ⥤ SSet.{u} := Functor.ofSequence (incl A)

lemma diagram_map_mono {i j : ℕ} (f : i ⟶ j) : Mono ((diagram A).map f) := by
  have hij : i ≤ j := leOfHom f
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero =>
    have : f = 𝟙 _ := Subsingleton.elim _ _
    subst this; rw [CategoryTheory.Functor.map_id]; infer_instance
  | succ k ih =>
    have : f = homOfLE (Nat.le_add_right i k) ≫ homOfLE (Nat.le_add_right (i + k) 1) :=
      Subsingleton.elim _ _
    rw [this, Functor.map_comp]
    have h1 := ih (homOfLE (Nat.le_add_right i k)) (Nat.le_add_right i k)
    have h2 : (diagram A).map (homOfLE (Nat.le_add_right (i + k) 1)) = incl A (i + k) :=
      Functor.ofSequence_map_homOfLE_succ _ _
    rw [h2]
    exact @mono_comp _ _ _ _ _ _ h1 _ (mono_incl A (i + k))

/-- The free chosen Kan complex, as a simplicial set: the colimit of the stages. -/
noncomputable def obj : SSet.{u} := colimit (diagram A)

/-- The colimit injection of stage `m`. -/
noncomputable def ιStage (m : ℕ) : X A m ⟶ obj A := colimit.ι (diagram A) m

@[reassoc (attr := simp)]
lemma incl_ιStage (m : ℕ) : incl A m ≫ ιStage A (m + 1) = ιStage A m := by
  have := colimit.w (diagram A) (homOfLE (Nat.le_add_right m 1))
  rw [Functor.ofSequence_map_homOfLE_succ] at this
  exact this

lemma map_ιStage {i j : ℕ} (f : i ⟶ j) : (diagram A).map f ≫ ιStage A j = ιStage A i :=
  colimit.w (diagram A) f

attribute [local instance] Cardinal.fact_isRegular_aleph0

instance : IsCardinalFiltered ℕ Cardinal.aleph0 :=
  (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance

/-- Every map from a finite simplicial set to `F A` factors through a finite stage. -/
lemma exists_factor {Y : SSet.{u}} [Y.Finite] (f : Y ⟶ obj A) :
    ∃ (m : ℕ) (g : Y ⟶ X A m), g ≫ ιStage A m = f :=
  IsCardinalPresentable.exists_hom_of_isColimit (κ := Cardinal.aleph0)
    (colimit.isColimit (diagram A)) f

/-- The colimit injections are monomorphisms. -/
instance mono_ιStage (m : ℕ) : Mono (ιStage A m) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro a b hab
  induction k using Opposite.rec with | op k =>
  obtain ⟨k⟩ := k
  let a' : Δ[k] ⟶ X A m := SSet.yonedaEquiv.symm a
  let b' : Δ[k] ⟶ X A m := SSet.yonedaEquiv.symm b
  have h : a' ≫ ιStage A m = b' ≫ ιStage A m := by
    apply SSet.yonedaEquiv.injective
    simp only [a', b', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hab
  obtain ⟨j, v, hv⟩ := IsCardinalPresentable.exists_eq_of_isColimit' (κ := Cardinal.aleph0)
    (colimit.isColimit (diagram A)) a' b' h
  have hm := diagram_map_mono A v
  have : a' = b' := hm.right_cancellation _ _ hv
  simpa [a', b'] using congrArg SSet.yonedaEquiv this

/-- The horn data of a horn of `F A` at its least stage. -/
structure Least {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) where
  m : ℕ
  g : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m
  fac : g ≫ ιStage A m = h
  least : ∀ m' < m, ¬ ∃ g' : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m', g' ≫ ιStage A m' = h

lemma exists_stage {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    ∃ m, ∃ g : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m, g ≫ ιStage A m = h :=
  exists_factor A h

/-- The least stage through which a horn factors. -/
noncomputable def least {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Least A h := by
  classical
  let m := Nat.find (exists_stage A h)
  exact
    { m := m
      g := (Nat.find_spec (exists_stage A h)).choose
      fac := (Nat.find_spec (exists_stage A h)).choose_spec
      least := fun m' hm' => Nat.find_min (exists_stage A h) hm' }

/-- The factorization at the least stage is a new horn of that stage. -/
lemma least_isNew {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A)
    (L : Least A h) :
    ¬ ∃ g' : (Λ[n + 1, i] : SSet.{u}) ⟶ (stage A L.m).prev, g' ≫ (stage A L.m).inc = L.g := by
  rintro ⟨g', hg'⟩
  obtain ⟨m, g, fac, least⟩ := L
  cases m with
  | zero =>
    -- the previous stage of stage 0 is empty; a horn of dimension `≥ 1` is nonempty.
    exact not_horn_to_empty g'
  | succ m =>
    apply least m (Nat.lt_succ_self m)
    obtain ⟨g'', hg''⟩ : ∃ g'' : (Λ[n + 1, i] : SSet.{u}) ⟶ X A m, g'' ≫ incl A m = g :=
      ⟨g', hg'⟩
    refine ⟨g'', ?_⟩
    rw [← fac, ← hg'', Category.assoc, incl_ιStage]

/-- A horn of `F A`, read as a new horn of its least stage. -/
noncomputable abbrev leastNew {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    (stage A (least A h).m).New :=
  ⟨⟨n, i, (least A h).g⟩, least_isNew A h (least A h)⟩

/-- The chosen filler of a horn of `F A`: the simplex attached for it at its least stage. -/
noncomputable def fill {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Δ[n + 1] ⟶ obj A :=
  cellX A (least A h).m (leastNew A h) ≫ ιStage A ((least A h).m + 1)

lemma fill_spec {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ obj A) :
    Λ[n + 1, i].ι ≫ fill A h = h := by
  have h₁ : Λ[n + 1, i].ι ≫ cellX A (least A h).m (leastNew A h) =
      (least A h).g ≫ incl A (least A h).m :=
    horn_cellX A (least A h).m (leastNew A h)
  calc Λ[n + 1, i].ι ≫ fill A h
      = (Λ[n + 1, i].ι ≫ cellX A (least A h).m (leastNew A h)) ≫
          ιStage A ((least A h).m + 1) := (Category.assoc _ _ _).symm
    _ = ((least A h).g ≫ incl A (least A h).m) ≫ ιStage A ((least A h).m + 1) :=
        congrArg (· ≫ ιStage A ((least A h).m + 1)) h₁
    _ = h := by rw [Category.assoc, incl_ιStage, (least A h).fac]

end Free

/-- The free chosen Kan complex `F A` on a simplicial set `A`. -/
noncomputable abbrev free (A : SSet.{u}) : ChosenKan.{u} where
  X := Free.obj A
  fill := Free.fill A
  fill_spec := Free.fill_spec A

/-- The unit `ι_A : A ⟶ U (F A)`. -/
noncomputable abbrev unit (A : SSet.{u}) : A ⟶ (free A).X := Free.ιStage A 0

instance mono_unit (A : SSet.{u}) : Mono (unit A) := Free.mono_ιStage A 0

end NaturalCoherence
