import NaturalCoherence.LambdaChurchRosser
import AutomaticCoherence.HigherLambdaModel.Lambda.ReflexiveObjectCollapse
import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanHigher

/-!
# Full-object-function retracts collapse; restricted retracts and the order obstruction

Scope labels.

* **Full retract** (`FullRetract X`): evaluation `ev : X → (X → X)` and abstraction
  `ab : (X → X) → X` with `ev (ab f) = f` for **every** function `f : X → X`. This is the shape
  of the repository's `ReflexiveKanComplex` (fields `F`, `G`, `eta`) on objects.
  - `FullRetract.unique`: the carrier is a **singleton** (not only a subsingleton: `ab id` is a
    point). `nonempty_fullRetract_iff`, `nonempty_fullExtRetract_iff`: such a retract (also
    with `ab (ev x) = x`) exists **iff** the carrier is a singleton.
  - On Kan complexes: `ReflexiveKanComplex.objUnique`;
    `exists_reflexive_iff`/`exists_extensional_iff`: a native Kan complex `K` underlies a
    reflexive (resp. extensional) Kan complex iff `K.Obj` is a singleton. `pointKan` is such a
    `K`, so the interface is not vacuous.
  - **Non-separation of the full semantics**: `full_theoryEq` (every two terms have equal
    interpretations in every `ExtensionalKanComplex`), and `full_not_separating`: the
    repository's interpretation identifies `tru` and `fls`, while Church–Rosser
    (`LambdaChurchRosser.lean`) proves `¬ tru =βη fls`. `conv_sound` (via the repository's own
    `betaEtaStep_sound`) holds, but completeness fails in every full model.
* **Restricted retract** (`AdmRetract X`): `ab` is only defined on an admissibility predicate.
  - `AdmRetract.lawvere`: if `x ↦ g (ev x x)` is admissible, then `g` has a fixed point.
    `AdmRetract.subsingleton_of_forall_adm`: admitting all functions recovers the collapse.
    `constRetract`: a nontrivial restricted retract on `Bool` (admissible = constant), so
    restriction does remove the collapse.
  - **Conditional order-hypothesis obstruction** (`OrderedAdmRetract`): if the admissible
    functions include all maps monotone for a relation `le`, and `ev` is monotone in both
    arguments, then every monotone self-map has a fixed point (`fixed_of_monotone`). If moreover
    `le` is reflexive, symmetric and transitive, the carrier is a subsingleton
    (`subsingleton_of_symmetric`). The relation "there is a path" on the objects of a native Kan
    complex is such a relation (`pathRel_refl/symm/trans`), so a monotone-admissible retract
    for it collapses (`kan_pathRel_collapse`).
  - Nothing is claimed about CHPOs with an antisymmetric order and Scott-continuous
    admissibility, nor about a geometric `K∞`: the theorems above are conditional on the stated
    order hypotheses only.
-/

namespace NaturalCoherence.Lambda

open HigherLambdaModel.Lambda HigherLambdaModel.Lambda.ExtensionalKan

universe u

/-! ## Full retracts -/

/-- Evaluation and abstraction with `ev (ab f) = f` for **all** functions `f : X → X`. -/
structure FullRetract (X : Type u) where
  ev : X → X → X
  ab : (X → X) → X
  ev_ab : ∀ (f : X → X) (x : X), ev (ab f) x = f x

/-- A full retract that is also extensional: `ab (ev x) = x`. -/
structure FullExtRetract (X : Type u) extends FullRetract X where
  ab_ev : ∀ x : X, ab (ev x) = x

namespace FullRetract

variable {X : Type u}

/-- Diagonalization: a full retract has at most one point. -/
theorem subsingleton (R : FullRetract X) : Subsingleton X := by
  classical
  constructor
  intro a b
  let d : X → X := fun x => if R.ev x x = a then b else a
  have h := R.ev_ab d (R.ab d)
  by_cases hx : R.ev (R.ab d) (R.ab d) = a
  · have : R.ev (R.ab d) (R.ab d) = b := by rw [h]; simp only [d, hx, ite_true]
    exact hx.symm.trans this
  · have : R.ev (R.ab d) (R.ab d) = a := by rw [h]; simp only [d, hx, ite_false]
    exact absurd this hx

/-- A full retract has a point: the abstraction of the identity. -/
theorem nonempty (R : FullRetract X) : Nonempty X := ⟨R.ab id⟩

/-- **The carrier of a full retract is a singleton.** -/
@[instance_reducible] noncomputable def unique (R : FullRetract X) : Unique X :=
  haveI := R.subsingleton
  { default := R.ab id, uniq := fun _ => Subsingleton.elim _ _ }

end FullRetract

/-- The unique full (extensional) retract on a singleton. -/
def FullExtRetract.ofUnique (X : Type u) [Unique X] : FullExtRetract X where
  ev _ x := x
  ab _ := default
  ev_ab _ _ := Subsingleton.elim _ _
  ab_ev _ := Subsingleton.elim _ _

/-- **A full retract exists iff the carrier is a singleton.** -/
theorem nonempty_fullRetract_iff (X : Type u) : Nonempty (FullRetract X) ↔ Nonempty (Unique X) :=
  ⟨fun ⟨R⟩ => ⟨R.unique⟩, fun ⟨_⟩ => ⟨(FullExtRetract.ofUnique X).toFullRetract⟩⟩

theorem nonempty_fullExtRetract_iff (X : Type u) :
    Nonempty (FullExtRetract X) ↔ Nonempty (Unique X) :=
  ⟨fun ⟨R⟩ => ⟨R.unique⟩, fun ⟨_⟩ => ⟨FullExtRetract.ofUnique X⟩⟩

/-! ## The repository's reflexive Kan complexes -/

/-- The object-level full retract of a reflexive Kan complex. -/
def reflexiveFullRetract (K : ReflexiveKanComplex) : FullRetract K.Obj where
  ev := K.F
  ab := K.G
  ev_ab := K.eta

/-- The objects of a reflexive Kan complex form a singleton. -/
@[instance_reducible] noncomputable def reflexiveObjUnique (K : ReflexiveKanComplex) : Unique K.Obj :=
  (reflexiveFullRetract K).unique

/-- The reflexive structure carried by any native Kan complex with one object. -/
def reflexiveOfUnique (K : KanComplex) [Unique K.Obj] : ReflexiveKanComplex where
  toKanComplex := K
  F _ x := x
  G _ := default
  eta _ _ := @Subsingleton.elim K.Obj _ _ _

/-- The extensional structure carried by any native Kan complex with one object. -/
def extensionalOfUnique (K : KanComplex) [Unique K.Obj] : ExtensionalKanComplex where
  toReflexiveKanComplex := reflexiveOfUnique K
  epsilon _ := @Subsingleton.elim K.Obj _ _ _

/-- **A native Kan complex underlies a reflexive Kan complex iff it has exactly one object.** -/
theorem exists_reflexive_iff (K : KanComplex) :
    (∃ R : ReflexiveKanComplex, R.toKanComplex = K) ↔ Nonempty (Unique K.Obj) := by
  constructor
  · rintro ⟨R, rfl⟩; exact ⟨reflexiveObjUnique R⟩
  · rintro ⟨h⟩; exact ⟨reflexiveOfUnique K, rfl⟩

/-- **A native Kan complex underlies an extensional Kan complex iff it has exactly one
object.** -/
theorem exists_extensional_iff (K : KanComplex) :
    (∃ E : ExtensionalKanComplex, E.toKanComplex = K) ↔ Nonempty (Unique K.Obj) := by
  constructor
  · rintro ⟨E, rfl⟩; exact ⟨reflexiveObjUnique E.toReflexiveKanComplex⟩
  · rintro ⟨h⟩; exact ⟨extensionalOfUnique K, rfl⟩

/-- The one-point simplicial set. -/
def pointSSet : SimplicialSet where
  Simplex _ := PUnit
  face _ _ _ := PUnit.unit
  degen _ _ _ := PUnit.unit
  face_degen0_eq _ := rfl
  face_degen0_succ _ := rfl
  face_face _ _ _ _ _ _ := rfl
  face_degen_lt _ _ _ _ _ _ := rfl
  face_degen_eq _ _ _ _ := rfl
  face_degen_succ _ _ _ _ := rfl
  face_degen_gt _ _ _ _ _ _ := rfl
  degen_degen _ _ _ _ _ _ := rfl

/-- The one-point native Kan complex. -/
def pointKan : KanComplex where
  toSimplicialSet := pointSSet
  fill _ := PUnit.unit
  fill_spec _ _ _ _ := rfl

instance : Unique pointKan.Obj := inferInstanceAs (Unique PUnit)

/-- The interface is not vacuous: the point is an extensional Kan complex. -/
def pointExtensional : ExtensionalKanComplex := extensionalOfUnique pointKan

/-! ## The full semantics identifies all terms -/

/-- In a reflexive Kan complex every two terms have the same interpretation. -/
theorem full_interpret_eq (K : ReflexiveKanComplex) (ρ : Valuation K) (M N : Term) :
    interpret K ρ M = interpret K ρ N :=
  haveI := reflexiveObjUnique K
  Subsingleton.elim _ _

/-- In an extensional Kan complex the theory relates every two terms. -/
theorem full_theoryEq (K : ExtensionalKanComplex) (M N : Term) : TheoryEq K M N :=
  fun ρ => full_interpret_eq K.toReflexiveKanComplex ρ M N

/-- Soundness of the repository's βη-conversion, from its own `betaEtaStep_sound`. -/
theorem conv_sound (K : ExtensionalKanComplex) {M N : Term} (h : BetaEtaConv M N) :
    TheoryEq K M N := by
  induction h with
  | refl M => exact fun _ => rfl
  | step s _ ih => exact fun ρ => (betaEtaStep_sound K _ _ s ρ).trans (ih ρ)
  | stepInv s _ ih => exact fun ρ => (betaEtaStep_sound K _ _ s ρ).symm.trans (ih ρ)

/-- **The full semantics is sound but does not separate**: every extensional Kan complex
identifies `tru` and `fls`, which are not βη-convertible (Church–Rosser). -/
theorem full_not_separating (K : ExtensionalKanComplex) :
    TheoryEq K Term.tru Term.fls ∧ ¬ BetaEtaConv Term.tru Term.fls :=
  ⟨full_theoryEq K _ _, tru_not_conv_fls⟩

/-- Completeness (`TheoryEq K M N → M =βη N`) fails in every extensional Kan complex. -/
theorem full_not_complete (K : ExtensionalKanComplex) :
    ¬ ∀ M N : Term, TheoryEq K M N → BetaEtaConv M N :=
  fun h => tru_not_conv_fls (h _ _ (full_theoryEq K _ _))

/-! ## Restricted retracts and Lawvere's obstruction -/

/-- Evaluation, and abstraction defined only on admissible functions. -/
structure AdmRetract (X : Type u) where
  Adm : (X → X) → Prop
  ev : X → X → X
  ab : (f : X → X) → Adm f → X
  ev_ab : ∀ (f : X → X) (h : Adm f) (x : X), ev (ab f h) x = f x

namespace AdmRetract

variable {X : Type u}

/-- **Lawvere**: if the diagonal `x ↦ g (ev x x)` is admissible then `g` has a fixed point. -/
theorem lawvere (R : AdmRetract X) (g : X → X) (hg : R.Adm (fun x => g (R.ev x x))) :
    ∃ x, g x = x :=
  ⟨R.ev (R.ab _ hg) (R.ab _ hg), (R.ev_ab _ hg _).symm⟩

/-- A type on which every self-map has a fixed point is a subsingleton. -/
theorem subsingleton_of_forall_fixed (hfix : ∀ g : X → X, ∃ x, g x = x) : Subsingleton X := by
  classical
  constructor
  intro a b
  obtain ⟨x, hx⟩ := hfix (fun x => if x = a then b else a)
  by_cases hxa : x = a
  · simp only [hxa, ite_true] at hx; exact hx.symm
  · simp only [hxa, ite_false] at hx; exact absurd hx.symm hxa

/-- The obstruction, exactly: if every diagonal is admissible, the carrier is a subsingleton. -/
theorem subsingleton_of_diagonal_adm (R : AdmRetract X)
    (h : ∀ g : X → X, R.Adm (fun x => g (R.ev x x))) : Subsingleton X :=
  subsingleton_of_forall_fixed fun g => R.lawvere g (h g)

/-- Admitting all functions gives back the collapse of full retracts. -/
theorem subsingleton_of_forall_adm (R : AdmRetract X) (h : ∀ f, R.Adm f) : Subsingleton X :=
  R.subsingleton_of_diagonal_adm fun _ => h _

/-- A full retract is a restricted retract admitting everything. -/
def ofFull (R : FullRetract X) : AdmRetract X where
  Adm _ := True
  ev := R.ev
  ab f _ := R.ab f
  ev_ab f _ x := R.ev_ab f x

end AdmRetract

/-- A nontrivial restricted retract: on `Bool`, the admissible functions are the constants. -/
def constRetract : AdmRetract Bool where
  Adm f := ∀ x y, f x = f y
  ev a _ := a
  ab f _ := f true
  ev_ab _ h x := h true x

theorem constRetract_nontrivial : ¬ Subsingleton Bool := fun _ =>
  Bool.noConfusion (Subsingleton.elim (α := Bool) true false)

/-- The constant-admissible retract does not admit every function (as it must not). -/
theorem constRetract_not_forall_adm : ¬ ∀ f, constRetract.Adm f := fun h =>
  constRetract_nontrivial (constRetract.subsingleton_of_forall_adm h)

/-! ## The order-hypothesis obstruction -/

/-- A restricted retract whose admissible functions include every `le`-monotone map, with
evaluation monotone in both arguments. No property of `le` is assumed in the structure. -/
structure OrderedAdmRetract (X : Type u) extends AdmRetract X where
  le : X → X → Prop
  ev_mono : ∀ {a a' b b' : X}, le a a' → le b b' → le (ev a b) (ev a' b')
  adm_of_mono : ∀ f : X → X, (∀ {x y : X}, le x y → le (f x) (f y)) → Adm f

namespace OrderedAdmRetract

variable {X : Type u}

/-- Every monotone self-map has a fixed point. -/
theorem fixed_of_monotone (R : OrderedAdmRetract X) (g : X → X)
    (hg : ∀ {x y : X}, R.le x y → R.le (g x) (g y)) : ∃ x, g x = x :=
  R.lawvere g (R.adm_of_mono _ fun hxy => hg (R.ev_mono hxy hxy))

/-- **Conditional order obstruction**: if `le` is reflexive, symmetric and transitive, the
carrier is a subsingleton. -/
theorem subsingleton_of_symmetric (R : OrderedAdmRetract X)
    (hrefl : ∀ a, R.le a a) (hsymm : ∀ {a b}, R.le a b → R.le b a)
    (htrans : ∀ {a b c}, R.le a b → R.le b c → R.le a c) : Subsingleton X := by
  classical
  constructor
  intro a b
  by_contra hab
  by_cases hrel : R.le a b
  · -- one class containing `a ≠ b`: the swap-to-`a`/`b` map is monotone and fixed-point free
    obtain ⟨x, hx⟩ := R.fixed_of_monotone (fun x => if x = a then b else a) (by
      intro x y _
      by_cases hx : x = a <;> by_cases hy : y = a <;> simp only [hx, hy, ite_true, ite_false]
      · exact hrefl b
      · exact hsymm hrel
      · exact hrel
      · exact hrefl a)
    by_cases hxa : x = a
    · simp only [hxa, ite_true] at hx; exact hab hx.symm
    · simp only [hxa, ite_false] at hx; exact hxa hx.symm
  · -- two classes: send the class of `a` to `b` and everything else to `a`
    obtain ⟨x, hx⟩ := R.fixed_of_monotone (fun x => if R.le x a then b else a) (by
      intro x y hxy
      have hiff : R.le x a ↔ R.le y a :=
        ⟨fun h => htrans (hsymm hxy) h, fun h => htrans hxy h⟩
      by_cases hx : R.le x a
      · simp only [hx, hiff.1 hx, ite_true]; exact hrefl b
      · have hy : ¬ R.le y a := fun h => hx (hiff.2 h)
        simp only [hx, hy, ite_false]; exact hrefl a)
    by_cases hxa : R.le x a
    · simp only [hxa, ite_true] at hx; subst hx; exact hrel (hsymm hxa)
    · simp only [hxa, ite_false] at hx; subst hx; exact hxa (hrefl _)

end OrderedAdmRetract

/-! ## The path relation of a native Kan complex -/

/-- `a` and `b` are joined by a native path. -/
def pathRel (K : KanComplex) (a b : K.Obj) : Prop := Nonempty (K.PathSpace a b)

theorem pathRel_refl (K : KanComplex) (a : K.Obj) : pathRel K a a := ⟨K.reflPath a⟩

theorem pathRel_symm (K : KanComplex) {a b : K.Obj} (h : pathRel K a b) : pathRel K b a :=
  h.elim fun p => ⟨K.invPath p⟩

theorem pathRel_trans (K : KanComplex) {a b c : K.Obj} (h₁ : pathRel K a b)
    (h₂ : pathRel K b c) : pathRel K a c :=
  h₁.elim fun p => h₂.elim fun q => ⟨K.compPath p q⟩

/-- **Order obstruction for the path order**: a restricted retract on the objects of a native
Kan complex whose admissible functions include all path-preserving maps, with path-preserving
evaluation, has at most one object. -/
theorem kan_pathRel_collapse (K : KanComplex) (R : OrderedAdmRetract K.Obj)
    (hle : R.le = pathRel K) : Subsingleton K.Obj := by
  refine R.subsingleton_of_symmetric (fun a => hle ▸ pathRel_refl K a)
    (fun h => hle ▸ pathRel_symm K (hle ▸ h)) (fun h₁ h₂ => hle ▸ pathRel_trans K (hle ▸ h₁) (hle ▸ h₂))

end NaturalCoherence.Lambda
