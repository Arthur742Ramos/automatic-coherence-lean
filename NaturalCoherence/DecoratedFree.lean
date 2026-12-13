import NaturalCoherence.DecoratedSmallObject
import NaturalCoherence.NativeDecoratedExample
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# The free decorated chosen Kan complex (transfinite, length `ω₁`)

`DecoratedSmallObject.lean` builds an algebraic fibrant replacement with Mathlib's small object
argument. That iteration attaches a cell for *every* decorated horn at *every* stage, so a horn
that already has a filler gets more cells later, and there is no strict universal property.

Here we build the **free** object. Stages are indexed by `J = (ℵ₁).ord.ToType` (length `ω₁`).
At each successor step we attach **exactly one** `(n+1)`-simplex along every decorated horn
`dom n i ℕ ⟶ X_j` that is *new*: it does not factor through any earlier stage. Old horns get no
new cell and no filler equation is imposed on them.

At a limit stage `λ` a decorated horn can be new although each of its countably many simplices
comes from an earlier stage, because no single earlier stage need contain all of them. So
newness cannot be read off from `X_λ` and the image of one earlier stage. We therefore iterate in
the comma category `Comma (𝟭 Type) DHornF`, whose objects are a simplicial set `X` together with
a type `D` and a map `D → DHorn X` (the decorated horns that already have a filler). The
successor of `(D, X)` attaches one cell for every decorated horn of `X` outside the image of `D`,
and records *all* decorated horns of `X` as filled. Colimits of this comma category are computed
componentwise, so at a limit stage the recorded horns are exactly those factoring through some
earlier stage (`mem_range_iff`).

Main results, for `A : SSet.{0}`:

* `obj A`, `unit A : A ⟶ obj A`, `freeFill A : DecoratedFill (obj A)`;
* `mono_ιs`, `mono_unit`: all stage inclusions and the unit are monomorphisms;
* `anodyne_unit`: the unit is an anodyne extension;
* `cellEquiv`: **exactly one cell per decorated horn**: the attached cells (pairs of a stage
  and a new decorated horn there) are in bijection with the decorated horns of `obj A`;
  `fill_cell`: the chosen filler of a horn is the cell attached for it;
* `lift`, `unit_lift`, `lift_strict`, `lift_unique`, `homEquiv`: **strict universal
  property**: for every simplicial set `K` with chosen decorated fillers, maps `A ⟶ K` extend
  uniquely to maps `obj A ⟶ K` preserving the chosen decorated fillers;
* `kanComplex_obj`, `toReplacement` (the strict comparison with the algebraic replacement of
  `DecoratedSmallObject.lean`), `nativeFree` (the native reading), and the test
  `free_fill_depends_on_extra` (the free fillers depend on the extras).

**Scope.** The universal property is for decorated fillers on ordinary simplicial sets
(`DecoratedStrict`); its native form for arbitrary native Kan complexes is not proved here.
The construction is noncomputable (Mathlib's iteration and the least stages use choice).
-/

open CategoryTheory Limits Simplicial SSet Opposite
open CategoryTheory.SmallObject
open HigherLambdaModel.Lambda.ExtensionalKan

noncomputable section

namespace NaturalCoherence

namespace DecoratedFree

open Decorated NativeDecorated

/-! ### Decorated horns as a functor -/

/-- A countably decorated horn in `X`: a map `Λ[n+1,i] ⨿ ∐ℕ Δ[n] ⟶ X`. -/
structure DHorn (X : SSet.{0}) : Type where
  n : ℕ
  i : Fin (n + 2)
  map : dom n i ℕ ⟶ X

/-- Pushing decorated horns forward. -/
def DHorn.push {X Y : SSet.{0}} (f : X ⟶ Y) (g : DHorn X) : DHorn Y := ⟨g.n, g.i, g.map ≫ f⟩

@[simp] lemma DHorn.push_n {X Y : SSet.{0}} (f : X ⟶ Y) (g : DHorn X) : (g.push f).n = g.n := rfl
@[simp] lemma DHorn.push_i {X Y : SSet.{0}} (f : X ⟶ Y) (g : DHorn X) : (g.push f).i = g.i := rfl
@[simp] lemma DHorn.push_map {X Y : SSet.{0}} (f : X ⟶ Y) (g : DHorn X) :
    (g.push f).map = g.map ≫ f := rfl

/-- Decorated horns of a fixed shape, compared through pushing forward. -/
lemma DHorn.exists_of_push_eq {X Y : SSet.{0}} (f : X ⟶ Y) (g : DHorn X) {n : ℕ}
    {i : Fin (n + 2)} {m : dom n i ℕ ⟶ Y} (h : g.push f = ⟨n, i, m⟩) :
    ∃ m' : dom n i ℕ ⟶ X, m' ≫ f = m := by
  obtain ⟨gn, gi, gm⟩ := g
  simp only [DHorn.push, DHorn.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  exact ⟨gm, eq_of_heq h⟩

@[simp] lemma DHorn.push_id {X : SSet.{0}} (g : DHorn X) : g.push (𝟙 X) = g := by
  cases g; simp [DHorn.push]

@[simp] lemma DHorn.push_push {X Y Z : SSet.{0}} (f : X ⟶ Y) (f' : Y ⟶ Z) (g : DHorn X) :
    (g.push f).push f' = g.push (f ≫ f') := by
  cases g; simp [DHorn.push]

/-- The functor of decorated horns. -/
abbrev DHornF : SSet.{0} ⥤ Type where
  obj X := DHorn X
  map f := ↾(DHorn.push f)
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext g; exact DHorn.push_id g
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext h; exact (DHorn.push_push f g h).symm

@[simp] lemma DHornF_obj (X : SSet.{0}) : DHornF.obj X = DHorn X := rfl

@[simp] lemma DHornF_map_apply {X Y : SSet.{0}} (f : X ⟶ Y) (g : DHorn X) :
    DHornF.map f g = g.push f := rfl

/-- The category in which the construction is iterated: a simplicial set `X` together with a
type of *already filled* decorated horns, mapping to the decorated horns of `X`. -/
abbrev C := Comma (𝟭 Type) DHornF

/-- The compatibility of a morphism of `C` with the filled horns, elementwise. -/
lemma Cw_apply {P Q : C} (φ : P ⟶ Q) (d : P.left) : Q.hom (φ.left d) = (P.hom d).push φ.right :=
  types_congr_hom φ.w d

/-! ### One step: attach one cell per new decorated horn -/

namespace Step

variable (P : C)

/-- A decorated horn of `P.right` is filled if it is in the image of `P.left`. -/
def Filled (g : DHorn P.right) : Prop := ∃ d : P.left, P.hom d = g

/-- New decorated horns: those not yet filled. -/
abbrev New : Type := { g : DHorn P.right // ¬ Filled P g }

/-- The ordinary horn part of a new decorated horn. -/
noncomputable abbrev hornPart (g : New P) : (Λ[g.1.n + 1, g.1.i] : SSet.{0}) ⟶ P.right :=
  coprod.inl ≫ g.1.map

noncomputable abbrev hornSum : SSet.{0} := ∐ fun g : New P => (Λ[g.1.n + 1, g.1.i] : SSet.{0})

noncomputable abbrev simplexSum : SSet.{0} := ∐ fun g : New P => (Δ[g.1.n + 1] : SSet.{0})

/-- The coproduct of the horn inclusions. -/
noncomputable def attach : hornSum P ⟶ simplexSum P :=
  Limits.Sigma.map fun g => Λ[g.1.n + 1, g.1.i].ι

/-- The new horns glued into `P.right`. -/
noncomputable def glue : hornSum P ⟶ P.right := Sigma.desc fun g => hornPart P g

/-- The next simplicial set. -/
noncomputable abbrev next : SSet.{0} := pushout (glue P) (attach P)

noncomputable def toNext : P.right ⟶ next P := pushout.inl _ _

/-- The simplex attached along a new decorated horn. -/
noncomputable def cell (g : New P) : Δ[g.1.n + 1] ⟶ next P :=
  Sigma.ι (fun g : New P => (Δ[g.1.n + 1] : SSet.{0})) g ≫ pushout.inr _ _

@[reassoc]
lemma horn_cell (g : New P) : Λ[g.1.n + 1, g.1.i].ι ≫ cell P g = hornPart P g ≫ toNext P := by
  have h1 : Sigma.ι (fun g : New P => (Λ[g.1.n + 1, g.1.i] : SSet.{0})) g ≫ attach P =
      Λ[g.1.n + 1, g.1.i].ι ≫ Sigma.ι (fun g : New P => (Δ[g.1.n + 1] : SSet.{0})) g :=
    Limits.Sigma.ι_map _ _
  have h2 : Sigma.ι (fun g : New P => (Λ[g.1.n + 1, g.1.i] : SSet.{0})) g ≫ glue P =
      hornPart P g := Sigma.ι_comp_desc _ _
  calc Λ[g.1.n + 1, g.1.i].ι ≫ cell P g
      = (Sigma.ι (fun g : New P => (Λ[g.1.n + 1, g.1.i] : SSet.{0})) g ≫ attach P) ≫
          pushout.inr _ _ := by rw [h1]; simp only [cell, Category.assoc]
    _ = Sigma.ι (fun g : New P => (Λ[g.1.n + 1, g.1.i] : SSet.{0})) g ≫ glue P ≫
          pushout.inl _ _ := by rw [Category.assoc, ← pushout.condition]
    _ = hornPart P g ≫ toNext P := by rw [← Category.assoc, h2]; rfl

instance mono_attach : Mono (attach P) := by unfold attach; infer_instance

instance mono_toNext : Mono (toNext P) :=
  MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{0})
    (IsPushout.of_hasPushout (glue P) (attach P)) (mono_attach P)

lemma anodyne_attach : anodyneExtensions (attach P) := by
  have : anodyneExtensions.{0}.IsStableUnderColimitsOfShape (Discrete (New P)) := by
    unfold anodyneExtensions; infer_instance
  exact MorphismProperty.colimMap _ (fun ⟨g⟩ => anodyneExtensions.horn_ι _)

lemma anodyne_toNext : anodyneExtensions (toNext P) :=
  MorphismProperty.of_isPushout (P := anodyneExtensions)
    (IsPushout.of_hasPushout (glue P) (attach P)) (anodyne_attach P)

/-- Maps out of the next stage. -/
noncomputable def descNext {Y : SSet.{0}} (x : P.right ⟶ Y)
    (c : ∀ g : New P, Δ[g.1.n + 1] ⟶ Y)
    (hc : ∀ g : New P, Λ[g.1.n + 1, g.1.i].ι ≫ c g = hornPart P g ≫ x) : next P ⟶ Y :=
  pushout.desc x (Sigma.desc c) (by
    apply Sigma.hom_ext
    intro g
    simp only [glue, attach, Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc,
      Sigma.ι_comp_desc]
    exact (hc g).symm)

@[reassoc (attr := simp)]
lemma toNext_descNext {Y : SSet.{0}} (x : P.right ⟶ Y) (c : ∀ g : New P, Δ[g.1.n + 1] ⟶ Y)
    (hc) : toNext P ≫ descNext P x c hc = x :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma cell_descNext {Y : SSet.{0}} (x : P.right ⟶ Y) (c : ∀ g : New P, Δ[g.1.n + 1] ⟶ Y)
    (hc) (g : New P) : cell P g ≫ descNext P x c hc = c g := by
  rw [cell, Category.assoc, descNext, pushout.inr_desc]
  exact Sigma.ι_comp_desc _ _

lemma next_hom_ext {Y : SSet.{0}} {f g : next P ⟶ Y} (h₁ : toNext P ≫ f = toNext P ≫ g)
    (h₂ : ∀ h : New P, cell P h ≫ f = cell P h ≫ g) : f = g := by
  apply pushout.hom_ext h₁
  apply Sigma.hom_ext
  intro h
  have := h₂ h
  simp only [cell, Category.assoc] at this
  exact this

/-- The successor object: all decorated horns of `P.right` are now filled. -/
abbrev succ : C where
  left := DHorn P.right
  right := next P
  hom := DHornF.map (toNext P)

/-- The map to the successor. -/
abbrev toSucc : P ⟶ succ P where
  left := P.hom
  right := toNext P
  w := rfl

end Step

/-- The successor structure. -/
abbrev Φ (A : SSet.{0}) : SuccStruct C where
  X₀ := { left := PEmpty, right := A, hom := ↾PEmpty.elim }
  succ := Step.succ
  toSucc := Step.toSucc

/-! ### The stages -/

/-- The well-order of length `ω₁`. -/
abbrev J : Type := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

instance : NoMaxOrder J := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le

variable (A : SSet.{0})

/-- The stages, in the comma category. -/
noncomputable abbrev St : J ⥤ C := (Φ A).iterationFunctor J

/-- The simplicial set of stage `j`. -/
noncomputable abbrev Xs : J ⥤ SSet.{0} := St A ⋙ Comma.snd _ _

instance : PreservesWellOrderContinuousOfShape J (Comma.snd (𝟭 Type) DHornF) where

/-- The free decorated chosen Kan complex, as a simplicial set. -/
noncomputable def obj : SSet.{0} := colimit (Xs A)

/-- The colimit injection of stage `j`. -/
noncomputable def ιs (j : J) : ((St A).obj j).right ⟶ obj A := colimit.ι (Xs A) j

@[reassoc (attr := simp)]
lemma map_ιs {i j : J} (f : i ⟶ j) : ((St A).map f).right ≫ ιs A j = ιs A i :=
  colimit.w (Xs A) f

/-- Stage `⊥` is `A`. -/
noncomputable def botIso : ((St A).obj ⊥).right ≅ A :=
  (Comma.snd _ _).mapIso ((Φ A).iterationFunctorObjBotIso J)

/-- The unit `A ⟶ obj A`. -/
noncomputable def unit : A ⟶ obj A := (botIso A).inv ≫ ιs A ⊥

/-- Stage `⊥` has no filled horns. -/
lemma isEmpty_bot_left : IsEmpty ((St A).obj ⊥).left :=
  ⟨fun d => (((Comma.fst _ _).mapIso ((Φ A).iterationFunctorObjBotIso J)).hom d : PEmpty).elim⟩

/-- The successor iso `St (succ j) ≅ succ (St j)`. -/
noncomputable def succIso (j : J) : (St A).obj (Order.succ j) ≅ Step.succ ((St A).obj j) :=
  (Φ A).iterationFunctorObjSuccIso j (not_isMax j)

lemma St_map_succ (j : J) :
    (St A).map (homOfLE (Order.le_succ j)) = Step.toSucc _ ≫ (succIso A j).inv :=
  (Φ A).iterationFunctor_map_succ j (not_isMax j)

lemma Xs_map_succ (j : J) :
    ((St A).map (homOfLE (Order.le_succ j))).right = Step.toNext _ ≫ (succIso A j).inv.right := by
  rw [St_map_succ]; rfl

@[reassoc (attr := simp)]
lemma succIso_inv_hom_right (j : J) :
    (succIso A j).inv.right ≫ (succIso A j).hom.right = 𝟙 _ := by
  rw [← Comma.comp_right, Iso.inv_hom_id]; rfl

@[reassoc (attr := simp)]
lemma succIso_hom_inv_right (j : J) :
    (succIso A j).hom.right ≫ (succIso A j).inv.right = 𝟙 _ := by
  rw [← Comma.comp_right, Iso.hom_inv_id]; rfl

/-- New decorated horns at stage `j`. -/
abbrev NewAt (j : J) : Type := Step.New ((St A).obj j)

/-- The cell attached at stage `succ j` along a new decorated horn of stage `j`. -/
noncomputable def cellS (j : J) (g : NewAt A j) : (Δ[g.1.n + 1] : SSet.{0}) ⟶ ((St A).obj (Order.succ j)).right :=
  Step.cell _ g ≫ (succIso A j).inv.right

@[reassoc]
lemma horn_cellS (j : J) (g : NewAt A j) :
    Λ[g.1.n + 1, g.1.i].ι ≫ cellS A j g =
      (coprod.inl ≫ g.1.map) ≫ ((St A).map (homOfLE (Order.le_succ j))).right := by
  rw [cellS, Step.horn_cell_assoc, Xs_map_succ, Category.assoc]

lemma succ_hom_ext (j : J) {Y : SSet.{0}} {f g : ((St A).obj (Order.succ j)).right ⟶ Y}
    (h₁ : ((St A).map (homOfLE (Order.le_succ j))).right ≫ f = ((St A).map (homOfLE (Order.le_succ j))).right ≫ g)
    (h₂ : ∀ h : NewAt A j, cellS A j h ≫ f = cellS A j h ≫ g) : f = g := by
  have : (succIso A j).inv.right ≫ f = (succIso A j).inv.right ≫ g := by
    apply Step.next_hom_ext
    · rw [Xs_map_succ, Category.assoc, Category.assoc] at h₁
      exact h₁
    · intro h
      have := h₂ h
      rw [cellS, Category.assoc, Category.assoc] at this
      exact this
  calc f = (succIso A j).hom.right ≫ (succIso A j).inv.right ≫ f := by
        rw [succIso_hom_inv_right_assoc]
    _ = (succIso A j).hom.right ≫ (succIso A j).inv.right ≫ g := by rw [this]
    _ = g := by rw [succIso_hom_inv_right_assoc]

/-! ### Filled horns are exactly the horns of earlier stages -/

lemma Xs_map_comp_succ {i j : J} (hij : i < j) :
    ((St A).map (homOfLE hij.le)).right =
      Step.toNext _ ≫ (succIso A i).inv.right ≫
        ((St A).map (homOfLE (Order.succ_le_of_lt hij))).right := by
  rw [← Category.assoc, ← Xs_map_succ, ← Comma.comp_right, ← Functor.map_comp]; rfl

/-- A horn coming from an earlier stage is filled. -/
lemma mem_range_of_lt {i j : J} (hij : i < j) (g : DHorn (((St A).obj i).right)) :
    Step.Filled ((St A).obj j) (g.push (((St A).map (homOfLE hij.le)).right)) := by
  have hs : Order.succ i ≤ j := Order.succ_le_of_lt hij
  refine ⟨((St A).map (homOfLE hs)).left ((succIso A i).inv.left g), ?_⟩
  have e2 : ((St A).obj (Order.succ i)).hom ((succIso A i).inv.left g) =
      (g.push (Step.toNext _)).push (succIso A i).inv.right := Cw_apply (succIso A i).inv g
  calc ((St A).obj j).hom (((St A).map (homOfLE hs)).left ((succIso A i).inv.left g))
      = (((St A).obj (Order.succ i)).hom ((succIso A i).inv.left g)).push
          ((St A).map (homOfLE hs)).right := Cw_apply _ _
    _ = ((g.push (Step.toNext _)).push (succIso A i).inv.right).push
          ((St A).map (homOfLE hs)).right := by rw [e2]
    _ = g.push (((St A).map (homOfLE hij.le)).right) := by
        rw [DHorn.push_push, DHorn.push_push, Xs_map_comp_succ A hij]

/-- A filled horn comes from an earlier stage. -/
lemma exists_lt_of_mem_range {j : J} (d : ((St A).obj j).left) :
    ∃ (i : J) (hij : i < j) (g' : DHorn (((St A).obj i).right)),
      g'.push (((St A).map (homOfLE hij.le)).right) = ((St A).obj j).hom d := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact ((isEmpty_bot_left A).false d).elim
  | succ j hj _ =>
    refine ⟨j, Order.lt_succ_of_not_isMax hj, (succIso A j).hom.left d, ?_⟩
    have e : ((succIso A j).hom.left d).push (Step.toNext _) =
        (((St A).obj (Order.succ j)).hom d).push (succIso A j).hom.right :=
      Cw_apply (succIso A j).hom d
    rw [Xs_map_succ, ← DHorn.push_push, e, DHorn.push_push, succIso_hom_inv_right,
      DHorn.push_id]
  | isSuccLimit j hj _ =>
    have hc := (St A).isColimitOfIsWellOrderContinuous j hj
    have hc' := isColimitOfPreserves (Comma.fst (𝟭 Type) DHornF) hc
    obtain ⟨⟨i, hi⟩, d', rfl⟩ := Types.jointly_surjective_of_isColimit hc' d
    exact ⟨i, hi, ((St A).obj i).hom d', (Cw_apply ((St A).map (homOfLE hi.le)) d').symm⟩

/-! ### Monomorphisms -/

instance : MorphismProperty.IsStableUnderTransfiniteComposition.{0}
    (MorphismProperty.monomorphisms SSet.{0}) where

/-- The unit as a transfinite composition, for any property of the step maps. -/
def transfinite (W : MorphismProperty SSet.{0}) [W.IsMultiplicative] [W.RespectsIso]
    (hW : ∀ P : C, W (Step.toNext P)) :
    W.TransfiniteCompositionOfShape J (unit A) where
  F := Xs A
  isoBot := botIso A
  incl := (colimit.cocone (Xs A)).ι
  isColimit := colimit.isColimit _
  fac := rfl
  map_mem j _ := by
    have : IsIso (succIso A j).inv.right :=
      inferInstanceAs (IsIso ((Comma.snd _ _).map (succIso A j).inv))
    change W (((St A).map (homOfLE (Order.le_succ j))).right)
    rw [Xs_map_succ]
    exact W.comp_mem _ _ (hW _) (W.of_isIso _)

instance mono_Xs_map {i j : J} (f : i ⟶ j) : Mono (((St A).map f).right) :=
  (transfinite A (MorphismProperty.monomorphisms _) (fun P => Step.mono_toNext P)).mem_map f

instance mono_ιs (j : J) : Mono (ιs A j) :=
  (transfinite A (MorphismProperty.monomorphisms _) (fun P => Step.mono_toNext P)).mem_incl_app j

instance mono_unit : Mono (unit A) := by unfold unit; infer_instance

/-- **The unit is an anodyne extension.** -/
theorem anodyne_unit : anodyneExtensions (unit A) := by
  have : anodyneExtensions.{0}.IsStableUnderTransfiniteCompositionOfShape J := by
    unfold anodyneExtensions; infer_instance
  have : anodyneExtensions.{0}.RespectsIso := by unfold anodyneExtensions; infer_instance
  have : anodyneExtensions.{0}.IsMultiplicative := by unfold anodyneExtensions; infer_instance
  exact MorphismProperty.transfiniteCompositionsOfShape_le _ J _
    (transfinite A anodyneExtensions (fun P => Step.anodyne_toNext P)).mem

/-! ### Least stages and the chosen fillers -/

/-- Every decorated horn of `obj A` factors through some stage. -/
lemma exists_stage {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) :
    ∃ (j : J) (g' : dom n i ℕ ⟶ ((St A).obj j).right), g' ≫ ιs A j = g :=
  exists_factor_dom_aleph_one (colimit.isColimit (Xs A)) g

/-- The least stage of a decorated horn of `obj A`. -/
def least {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) : J :=
  wellFounded_lt.min {j | ∃ g' : dom n i ℕ ⟶ ((St A).obj j).right, g' ≫ ιs A j = g}
    (exists_stage A g)

lemma least_spec {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) :
    ∃ g' : dom n i ℕ ⟶ ((St A).obj (least A g)).right, g' ≫ ιs A (least A g) = g :=
  wellFounded_lt.min_mem _ (exists_stage A g)

lemma least_le {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) {j : J}
    (g' : dom n i ℕ ⟶ ((St A).obj j).right) (h : g' ≫ ιs A j = g) : least A g ≤ j :=
  not_lt.1 fun hlt => wellFounded_lt.not_lt_min
    {j | ∃ g' : dom n i ℕ ⟶ ((St A).obj j).right, g' ≫ ιs A j = g}
    (show j ∈ {j | ∃ g' : dom n i ℕ ⟶ ((St A).obj j).right, g' ≫ ιs A j = g} from ⟨g', h⟩) hlt

/-- The factorization at the least stage. -/
def atLeast {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) :
    dom n i ℕ ⟶ ((St A).obj (least A g)).right :=
  (least_spec A g).choose

@[reassoc (attr := simp)]
lemma atLeast_ιs {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) :
    atLeast A g ≫ ιs A (least A g) = g :=
  (least_spec A g).choose_spec

/-- **Newness at the least stage.** -/
lemma atLeast_new {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) :
    ¬ Step.Filled ((St A).obj (least A g)) ⟨n, i, atLeast A g⟩ := by
  rintro ⟨d, hd⟩
  obtain ⟨k, hk, g', hg'⟩ := exists_lt_of_mem_range A d
  rw [hd] at hg'
  obtain ⟨m', hm'⟩ := DHorn.exists_of_push_eq _ g' hg'
  have : least A g ≤ k := least_le A g m' (by rw [← map_ιs A (homOfLE hk.le), ← Category.assoc,
    hm', atLeast_ιs])
  exact lt_irrefl _ (lt_of_le_of_lt this hk)

/-- A decorated horn of `obj A` as a new horn of its least stage. -/
def leastNew {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) : NewAt A (least A g) :=
  ⟨⟨n, i, atLeast A g⟩, atLeast_new A g⟩

/-- The cell of a stage and a new horn there, in `obj A`. -/
def cellObj (c : Σ j, NewAt A j) : (Δ[c.2.1.n + 1] : SSet.{0}) ⟶ obj A :=
  cellS A c.1 c.2 ≫ ιs A (Order.succ c.1)

lemma horn_cellObj (c : Σ j, NewAt A j) :
    Λ[c.2.1.n + 1, c.2.1.i].ι ≫ cellObj A c = coprod.inl ≫ c.2.1.map ≫ ιs A c.1 := by
  obtain ⟨j, g⟩ := c
  dsimp only [cellObj]
  rw [← Category.assoc, horn_cellS, Category.assoc, Category.assoc, map_ιs]

/-- The chosen filler of a decorated horn of `obj A`: the cell attached for it. -/
def fillDom {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) : (Δ[n + 1] : SSet.{0}) ⟶ obj A :=
  cellObj A ⟨least A g, leastNew A g⟩

lemma horn_fillDom {n : ℕ} {i : Fin (n + 2)} (g : dom n i ℕ ⟶ obj A) :
    Λ[n + 1, i].ι ≫ fillDom A g = coprod.inl ≫ g := by
  refine (horn_cellObj A ⟨least A g, leastNew A g⟩).trans ?_
  change coprod.inl ≫ atLeast A g ≫ ιs A (least A g) = _
  rw [atLeast_ιs]

/-- **The chosen decorated fillers of the free object.** -/
def freeFill : DecoratedFill (obj A) where
  fill {n i} φ e := fillDom A ((domEquiv n i ℕ _).symm (φ, e))
  fill_spec {n i} φ e := by rw [horn_fillDom, domEquiv_symm_inl]

/-! ### Exactly one cell per decorated horn -/

/-- Two cells attached for the same decorated horn of `obj A` coincide: same stage, same new
horn. -/
lemma cell_unique {j j' : J} (g : NewAt A j) (g' : NewAt A j')
    (h : (g.1.push (ιs A j) : DHorn (obj A)) = g'.1.push (ιs A j')) :
    (⟨j, g⟩ : Σ j, NewAt A j) = ⟨j', g'⟩ := by
  obtain ⟨⟨n, i, m⟩, hg⟩ := g
  obtain ⟨⟨n', i', m'⟩, hg'⟩ := g'
  simp only [DHorn.push, DHorn.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  have h : m ≫ ιs A j = m' ≫ ιs A j' := eq_of_heq h
  -- neither stage can be strictly smaller
  have key : ∀ {j j' : J} (m : dom n i ℕ ⟶ ((St A).obj j).right) (m' : dom n i ℕ ⟶ ((St A).obj j').right),
      m ≫ ιs A j = m' ≫ ιs A j' → j < j' →
      Step.Filled ((St A).obj j') ⟨n, i, m'⟩ := by
    intro j j' m m' h hlt
    have : m ≫ ((St A).map (homOfLE hlt.le)).right = m' := by
      rw [← cancel_mono (ιs A j'), Category.assoc, map_ιs, h]
    rw [← this]
    exact mem_range_of_lt A hlt ⟨n, i, m⟩
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exact (hg' (key m m' h hlt)).elim
  · have : m = m' := by rw [← cancel_mono (ιs A j)]; exact h
    subst this
    rfl
  · exact (hg (key m' m h.symm hlt)).elim

/-- **Exactly one cell per decorated horn.** The cells of the construction (a stage together
with a new decorated horn of that stage) correspond bijectively to the decorated horns of
`obj A`. -/
noncomputable def cellEquiv : (Σ j, NewAt A j) ≃ DHorn (obj A) :=
  Equiv.ofBijective (fun c => c.2.1.push (ιs A c.1))
    ⟨fun c c' h => by obtain ⟨j, g⟩ := c; obtain ⟨j', g'⟩ := c'; exact cell_unique A g g' h,
     fun g => ⟨⟨least A g.map, leastNew A g.map⟩, by
       obtain ⟨n, i, m⟩ := g
       simp [DHorn.push, leastNew]⟩⟩

/-- The least stage and least factorization of a horn coming from a new horn. -/
lemma leastNew_of_new {j : J} (g : NewAt A j) :
    (⟨least A (g.1.map ≫ ιs A j), leastNew A (g.1.map ≫ ιs A j)⟩ : Σ j, NewAt A j) =
      ⟨j, g⟩ := by
  apply cell_unique
  obtain ⟨⟨n, i, m⟩, hg⟩ := g
  simp [DHorn.push, leastNew]

/-- **The chosen filler of a new horn is the cell attached for it.** -/
lemma fill_cell {j : J} (g : NewAt A j) :
    fillDom A (g.1.map ≫ ιs A j) = cellObj A ⟨j, g⟩ := by
  have h := leastNew_of_new A g
  have key : ∀ (c : Σ j, NewAt A j) (_ : c = ⟨j, g⟩),
      HEq (cellObj A c) (cellObj A ⟨j, g⟩) := by
    rintro c rfl
    rfl
  exact eq_of_heq (key _ h)

/-- The chosen filler of the decorated horn of `obj A` determined by a new horn. -/
lemma freeFill_fill_cell {j : J} (g : NewAt A j) :
    (freeFill A).fill (domEquiv _ _ ℕ _ (g.1.map ≫ ιs A j)).1
      (domEquiv _ _ ℕ _ (g.1.map ≫ ιs A j)).2 = cellObj A ⟨j, g⟩ := by
  refine Eq.trans ?_ (fill_cell A g)
  change fillDom A ((domEquiv _ _ ℕ _).symm (_, _)) = _
  rw [Prod.mk.eta, Equiv.symm_apply_apply]

/-! ### The strict universal property -/

lemma domEquiv_comp {n : ℕ} {i : Fin (n + 2)} {E : Type} {X Y : SSet.{0}} (g : dom n i E ⟶ X)
    (f : X ⟶ Y) :
    domEquiv n i E Y (g ≫ f) =
      ((domEquiv n i E X g).1 ≫ f, fun k => f.app _ ((domEquiv n i E X g).2 k)) := by
  simp [domEquiv, SSet.yonedaEquiv_comp]

section Universal

variable {K : SSet.{0}} (DK : DecoratedFill K)

/-- The image in `K` of the cell attached along a decorated horn `g`, given the image `f` of
the stage: the chosen filler in `K` of the image horn. -/
def cellImage {X : SSet.{0}} (f : X ⟶ K) (g : DHorn X) : (Δ[g.n + 1] : SSet.{0}) ⟶ K :=
  DK.fill (domEquiv _ _ ℕ K (g.map ≫ f)).1 (domEquiv _ _ ℕ K (g.map ≫ f)).2

/-- The canonical extension over one step: every new cell goes to the chosen filler in `K`. -/
def extSucc (j : J) (f : ((St A).obj j).right ⟶ K) : ((St A).obj (Order.succ j)).right ⟶ K :=
  (succIso A j).hom.right ≫ Step.descNext _ f (fun g => cellImage DK f g.1)
    (fun g => by rw [cellImage, DK.fill_spec]; simp [domEquiv])

@[reassoc (attr := simp)]
lemma map_extSucc (j : J) (f : ((St A).obj j).right ⟶ K) :
    ((St A).map (homOfLE (Order.le_succ j))).right ≫ extSucc A DK j f = f := by
  rw [Xs_map_succ, extSucc, Category.assoc, succIso_inv_hom_right_assoc, Step.toNext_descNext]

@[reassoc (attr := simp)]
lemma cellS_extSucc (j : J) (f : ((St A).obj j).right ⟶ K) (g : NewAt A j) :
    cellS A j g ≫ extSucc A DK j f = cellImage DK f g.1 := by
  rw [cellS, extSucc, Category.assoc, succIso_inv_hom_right_assoc, Step.cell_descNext]

/-- Maps from the stages to `K`, as a functor `Jᵒᵖ ⥤ Type`. -/
abbrev homs : Jᵒᵖ ⥤ Type := (Xs A).op ⋙ yoneda.obj K

/-- The transfinite induction data: canonical extension at successors, gluing at limits. -/
def inductionData : (homs A (K := K)).WellOrderInductionData where
  succ j _ f := extSucc A DK j f
  map_succ j _ f := map_extSucc A DK j f
  lift j hj x := ((Xs A).isColimitOfIsWellOrderContinuous j hj).desc
    { pt := K
      ι :=
        { app := fun i => x.val (op i)
          naturality := fun _ _ φ => (x.property φ.op).trans (Category.comp_id _).symm } }
  map_lift j hj _ i hi :=
    ((Xs A).isColimitOfIsWellOrderContinuous j hj).fac _ ⟨i, hi⟩

/-- The compatible family of maps from the stages determined by `x : A ⟶ K`. -/
def sec (x : A ⟶ K) : (homs A (K := K)).sections :=
  (inductionData A DK).sectionsMk ((botIso A).hom ≫ x)

lemma sec_bot (x : A ⟶ K) : (sec A DK x).val (op ⊥) = (botIso A).hom ≫ x :=
  (inductionData A DK).sectionsMk_val_op_bot _

lemma sec_map (x : A ⟶ K) {i j : J} (φ : i ⟶ j) :
    ((St A).map φ).right ≫ (sec A DK x).val (op j) = (sec A DK x).val (op i) :=
  (sec A DK x).property φ.op

lemma sec_succ (x : A ⟶ K) (j : J) :
    (sec A DK x).val (op (Order.succ j)) = extSucc A DK j ((sec A DK x).val (op j)) := by
  have hj : j < Order.succ j := Order.lt_succ_of_not_isMax (not_isMax j)
  have e := (default : (inductionData A DK).Extension ((botIso A).hom ≫ x)
    (Order.succ j)).map_succ j hj
  have h1 : (homOfLE (Order.succ_le_of_lt hj) : Order.succ j ⟶ Order.succ j) = 𝟙 _ := rfl
  rw [h1, op_id, FunctorToTypes.map_id_apply] at e
  refine e.trans ?_
  change extSucc A DK j (((St A).map (homOfLE hj.le)).right ≫ (sec A DK x).val (op (Order.succ j))) = _
  rw [sec_map]

/-- **The extension.** -/
def lift (x : A ⟶ K) : obj A ⟶ K :=
  colimit.desc (Xs A)
    { pt := K
      ι :=
        { app := fun j => (sec A DK x).val (op j)
          naturality := fun _ _ φ => (sec_map A DK x φ).trans (Category.comp_id _).symm } }

@[reassoc (attr := simp)]
lemma ιs_lift (x : A ⟶ K) (j : J) : ιs A j ≫ lift A DK x = (sec A DK x).val (op j) :=
  colimit.ι_desc _ _

@[simp]
lemma unit_lift (x : A ⟶ K) : unit A ≫ lift A DK x = x := by
  rw [unit, Category.assoc, ιs_lift, sec_bot, Iso.inv_hom_id_assoc]

/-- The extension sends every attached cell to the chosen filler of the image horn. -/
lemma cellObj_lift (x : A ⟶ K) (c : Σ j, NewAt A j) :
    cellObj A c ≫ lift A DK x = cellImage DK (ιs A c.1 ≫ lift A DK x) c.2.1 := by
  obtain ⟨j, g⟩ := c
  rw [cellObj, Category.assoc, ιs_lift, sec_succ, cellS_extSucc, ιs_lift]

/-- **The extension preserves the chosen decorated fillers.** -/
theorem lift_strict (x : A ⟶ K) : DecoratedStrict (lift A DK x) (freeFill A) DK := by
  intro n i h e
  let G := (domEquiv n i ℕ _).symm (h, e)
  have h1 : cellObj A ⟨least A G, leastNew A G⟩ ≫ lift A DK x =
      DK.fill (domEquiv _ _ ℕ K (G ≫ lift A DK x)).1 (domEquiv _ _ ℕ K (G ≫ lift A DK x)).2 := by
    refine (cellObj_lift A DK x _).trans ?_
    change DK.fill (domEquiv _ _ ℕ K (atLeast A G ≫ ιs A (least A G) ≫ lift A DK x)).1
      (domEquiv _ _ ℕ K (atLeast A G ≫ ιs A (least A G) ≫ lift A DK x)).2 = _
    rw [atLeast_ιs_assoc]
  refine h1.trans ?_
  rw [domEquiv_comp, Equiv.apply_symm_apply]

/-- A filler-preserving map sends every attached cell to the chosen filler of the image horn. -/
lemma cellObj_strict {φ : obj A ⟶ K} (hφ : DecoratedStrict φ (freeFill A) DK)
    (c : Σ j, NewAt A j) :
    cellObj A c ≫ φ = cellImage DK (ιs A c.1 ≫ φ) c.2.1 := by
  obtain ⟨j, g⟩ := c
  rw [← freeFill_fill_cell, hφ, cellImage, ← Category.assoc, domEquiv_comp (g.1.map ≫ ιs A j)]

/-- **Uniqueness.** Two filler-preserving maps out of `obj A` that agree on `A` are equal. -/
theorem hom_ext_of_strict {f f' : obj A ⟶ K} (hf : DecoratedStrict f (freeFill A) DK)
    (hf' : DecoratedStrict f' (freeFill A) DK) (hu : unit A ≫ f = unit A ≫ f') : f = f' := by
  apply colimit.hom_ext
  intro j
  change ιs A j ≫ f = ιs A j ≫ f'
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    rw [unit, Category.assoc, Category.assoc, cancel_epi] at hu
    exact hu
  | succ j _ ih =>
    apply succ_hom_ext
    · rw [map_ιs_assoc, map_ιs_assoc, ih]
    · intro g
      have h1 := cellObj_strict A DK hf ⟨j, g⟩
      have h2 := cellObj_strict A DK hf' ⟨j, g⟩
      simp only [cellObj] at h1 h2
      rw [← Category.assoc, h1, ← Category.assoc, h2]
      change cellImage DK (ιs A j ≫ f) g.1 = cellImage DK (ιs A j ≫ f') g.1
      rw [ih]
  | isSuccLimit j hj ih =>
    apply ((Xs A).isColimitOfIsWellOrderContinuous j hj).hom_ext
    rintro ⟨i, hi⟩
    calc _ = (((St A).map (homOfLE hi.le)).right ≫ ιs A j) ≫ f := (Category.assoc _ _ _).symm
      _ = ιs A i ≫ f := by rw [map_ιs]
      _ = ιs A i ≫ f' := ih i hi
      _ = (((St A).map (homOfLE hi.le)).right ≫ ιs A j) ≫ f' := by rw [map_ιs]
      _ = _ := Category.assoc _ _ _

theorem lift_unique (x : A ⟶ K) (f : obj A ⟶ K) (hf : DecoratedStrict f (freeFill A) DK)
    (hu : unit A ≫ f = x) : f = lift A DK x :=
  hom_ext_of_strict A DK hf (lift_strict A DK x) (by rw [hu, unit_lift])

/-- **The strict universal property of the free decorated chosen Kan complex.** -/
def homEquiv : { f : obj A ⟶ K // DecoratedStrict f (freeFill A) DK } ≃ (A ⟶ K) where
  toFun f := unit A ≫ f.1
  invFun x := ⟨lift A DK x, lift_strict A DK x⟩
  left_inv f := Subtype.ext (lift_unique A DK _ f.1 f.2 rfl).symm
  right_inv x := unit_lift A DK x

end Universal

/-! ### Consequences -/

open SSet.modelCategoryQuillen in
/-- The free object is a Kan complex (use the decorated fillers with constant extras). -/
theorem kanComplex_obj : SSet.KanComplex (obj A) := by
  change HomotopicalAlgebra.Fibration (Limits.terminal.from (obj A))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro X Y h hh
  unfold SSet.modelCategoryQuillen.J at hh
  simp only [MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨k⟩⟩ := hh
  constructor
  intro f g sq
  exact ⟨⟨(freeFill A).fill f
    (fun _ => f.app _ (SSet.horn.face k (k.succAbove 0) (Fin.succAbove_ne _ _))),
    (freeFill A).fill_spec _ _, Limits.terminal.hom_ext _ _⟩⟩

/-- The unique filler-preserving comparison map to the algebraic fibrant replacement of
`DecoratedSmallObject.lean`, under `A`. -/
def toReplacement : obj A ⟶ replacement A := lift A (replacementFill A) (replacementι A)

lemma unit_toReplacement : unit A ≫ toReplacement A = replacementι A :=
  unit_lift A _ _

lemma toReplacement_strict : DecoratedStrict (toReplacement A) (freeFill A) (replacementFill A) :=
  lift_strict A _ _

/-- The free object read as a native Kan complex (native chosen fillers transported from the
free decorated fillers by the strict data bridge `fillEquiv`). -/
def nativeFree : KanComplex :=
  ((NativeDecorated.fillEquiv (ordinaryNative (obj A))).symm
    ((freeFill A).transport (ordinaryNativeIso (obj A)).symm)).kan

/-- The native unit. -/
def nativeFreeUnit : NativeSimplicialMap (ordinaryNative A) (nativeFree A).toSimplicialSet :=
  ordinaryNativeMap (unit A)

/-- **The free fillers depend on the extras.** There are a simplicial set `A`, an ordinary horn
of `obj A` and two families of extras with different chosen fillers. (Map to the native Kan
complex `indiscTwisted` of `NativeDecoratedExample.lean`, whose decorated fillers depend on the
extras, by the strict extension of the identity.) -/
theorem free_fill_depends_on_extra :
    ∃ (A : SSet.{0}) (h : (Λ[1, 0] : SSet.{0}) ⟶ obj A) (e e' : ℕ → obj A _⦋0⦌),
      (freeFill A).fill h e ≠ (freeFill A).fill h e' := by
  obtain ⟨h, e, e', hne⟩ := indisc_decorated_fill_depends_on_extra
  let X := indiscTwisted.toSimplicialSet.ordinary
  let DK := fillEquiv _ indiscTwisted.nativeFill
  have hu : ∀ y, (lift X DK (𝟙 X)).app _ ((unit X).app (op ⦋0⦌) y) = y := fun y => by
    rw [← types_comp_apply ((unit X).app _) ((lift X DK (𝟙 X)).app _), ← NatTrans.comp_app,
      unit_lift]
    rfl
  refine ⟨X, h ≫ unit X, fun k => (unit X).app _ (e k), fun k => (unit X).app _ (e' k),
    fun heq => hne ?_⟩
  have := congrArg (· ≫ lift X DK (𝟙 X)) heq
  simp only at this
  rw [lift_strict, lift_strict, Category.assoc, unit_lift, Category.comp_id] at this
  simpa only [hu] using this

end DecoratedFree

end NaturalCoherence

end
