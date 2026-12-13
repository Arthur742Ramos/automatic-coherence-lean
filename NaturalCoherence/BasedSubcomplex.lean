import NaturalCoherence.HomotopyDiagonal

/-!
# The based-vertex (Eilenberg) subcomplex

For a simplicial set `Y` and a vertex `y₀`, `basedSubcomplex y₀ : Y.Subcomplex` consists of the
simplices **all of whose vertices are `y₀`**. For `Y = Sing T` and `y₀` the constant simplex at
`t₀ ∈ T` this is the based-vertex singular subcomplex `S(T, t₀)` (instantiated in
`NaturalCoherence.GeometricExamples`).

* `basedSubcomplex_kanComplex`: if `Y` is a Kan complex, so is the subcomplex. Horns of
  dimension `≥ 2` are filled in `Y`: every vertex of `Δ[n + 2]` lies on a face other than the
  missing one, so the filler has all vertices at `y₀` (`allAt_of_faces`). Horns of dimension
  `1` (`Λ[1, i]`, a single vertex, whose filler in `Y` may have an arbitrary new endpoint) are
  filled instead by the **degenerate edge** inside the subcomplex.
* `basedSubcomplex_vertex_unique` (the vertex formula): the subcomplex has exactly one vertex,
  `y₀`; hence it is connected (`basedSubcomplex_isConnected`).
* The positive `π` bridge (`homotopyClassesEquiv`): for every `n ≥ 1`, the inclusion induces a
  bijection `HomotopyClasses (basedSubcomplex y₀) n b₀ ≃ HomotopyClasses Y n y₀` of the
  underlying pointed sets of `πₙ` (no Kan hypothesis is needed): pointed `n`-simplices and the
  `(n + 1)`-simplices relating them have all their vertices on faces that are pointed or
  constant. In degree `0` there is no such bijection in general (the subcomplex is connected).

Not formalized: the group structure on `HomotopyClasses` (the repository only has the
underlying pointed sets) and the comparison of the simplicial `πₙ (Sing T, t₀)` with the
topological homotopy groups of `T` (not available in the pinned Mathlib).
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

namespace Based

variable {Y : SSet.{u}} (y₀ : Y _⦋0⦌)

/-- The based-vertex subcomplex: simplices all of whose vertices are `y₀`. -/
def basedSubcomplex : Y.Subcomplex where
  obj m := {s | ∀ j : Fin (m.unop.len + 1), Y.map (SimplexCategory.const ⦋0⦌ m.unop j).op s = y₀}
  map {m m'} θ s hs j := by
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp, SimplexCategory.const_comp]
    exact hs _

variable {y₀}

lemma mem_basedSubcomplex_zero_iff (x : Y _⦋0⦌) :
    x ∈ (basedSubcomplex y₀).obj (Opposite.op ⦋0⦌) ↔ x = y₀ := by
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (by ext i; fin_cases i; rfl)
  constructor
  · intro h
    have := h 0
    rwa [e, op_id, Functor.map_id_apply] at this
  · rintro rfl j
    fin_cases j
    rw [Fin.zero_eta, e, op_id, Functor.map_id_apply]

/-- The distinguished vertex of the subcomplex. -/
def basePt (y₀ : Y _⦋0⦌) : (basedSubcomplex y₀ : SSet.{u}) _⦋0⦌ :=
  ⟨y₀, (mem_basedSubcomplex_zero_iff y₀).2 rfl⟩

/-- **Vertex formula**: the based subcomplex has exactly one vertex. -/
instance basedSubcomplex_vertex_unique (y₀ : Y _⦋0⦌) :
    Unique ((basedSubcomplex y₀ : SSet.{u}) _⦋0⦌) where
  default := basePt y₀
  uniq x := Subtype.ext ((mem_basedSubcomplex_zero_iff x.1).1 x.2)

/-- The based subcomplex is connected. -/
instance basedSubcomplex_isConnected (y₀ : Y _⦋0⦌) : (basedSubcomplex y₀ : SSet.{u}).IsConnected := by
  rw [isConnected_iff]
  refine ⟨⟨fun c c' => ?_⟩, ⟨basePt y₀⟩⟩
  induction c using π₀.rec with | mk x =>
  induction c' using π₀.rec with | mk x' =>
  rw [Subsingleton.elim x x']

/-! ### Maps with all vertices at `y₀` -/

/-- All vertices of `φ : Δ[m] ⟶ Y` are `y₀`. -/
def AllAt (y₀ : Y _⦋0⦌) {m : ℕ} (φ : Δ[m] ⟶ Y) : Prop :=
  ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌, φ.app _ v = y₀

lemma range_le_of_allAt {m : ℕ} {φ : Δ[m] ⟶ Y} (h : AllAt y₀ φ) :
    Subcomplex.range φ ≤ basedSubcomplex y₀ := by
  rintro k _ ⟨s, rfl⟩ j
  change Y.map _ (φ.app k s) = y₀
  rw [← ConcreteCategory.comp_apply, ← φ.naturality, ConcreteCategory.comp_apply]
  exact h _

lemma allAt_comp_ι {m : ℕ} (g : Δ[m] ⟶ (basedSubcomplex y₀ : SSet.{u})) :
    AllAt y₀ (g ≫ (basedSubcomplex y₀).ι) := fun v =>
  (mem_basedSubcomplex_zero_iff _).1 (g.app _ v).2

/-- Every vertex `k` of `Δ[m + 1]` lies on the face `δ l` for each `l ≠ k`. -/
lemma vertex_mem_face {m : ℕ} (v : (Δ[m + 1] : SSet.{u}) _⦋0⦌) (l : Fin (m + 2))
    (hl : l ≠ stdSimplex.objEquiv v 0) :
    ∃ w : (Δ[m] : SSet.{u}) _⦋0⦌, (stdSimplex.δ l).app _ w = v := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hl.symm
  refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ k), ?_⟩
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i
  exact congrArg Fin.val hk

/-- If every vertex of `Δ[m + 1]` avoids some face `δ l` with `S l`, and those faces have all
vertices at `y₀`, so does `φ`. -/
lemma allAt_of_faces {m : ℕ} (φ : Δ[m + 1] ⟶ Y) (S : Fin (m + 2) → Prop)
    (hS : ∀ k : Fin (m + 2), ∃ l, S l ∧ l ≠ k) (h : ∀ l, S l → AllAt y₀ (stdSimplex.δ l ≫ φ)) :
    AllAt y₀ φ := by
  intro v
  obtain ⟨l, hSl, hl⟩ := hS (stdSimplex.objEquiv v 0)
  obtain ⟨w, rfl⟩ := vertex_mem_face v l hl
  exact h l hSl w

/-- In dimension `≥ 1` every vertex lies on some face. -/
lemma exists_ne (m : ℕ) (k : Fin (m + 2)) : ∃ l : Fin (m + 2), True ∧ l ≠ k := by
  by_cases hk : k = 0
  · exact ⟨1, trivial, by rw [hk]; exact Fin.zero_lt_one.ne'⟩
  · exact ⟨0, trivial, Ne.symm hk⟩

/-- In dimension `≥ 2`, every vertex lies on a face other than a given one. -/
lemma exists_ne_ne (n : ℕ) (i k : Fin (n + 3)) : ∃ l : Fin (n + 3), l ≠ i ∧ l ≠ k := by
  by_contra h
  push Not at h
  have key : ∀ l : Fin (n + 3), l.val = i.val ∨ l.val = k.val := fun l => by
    by_cases hl : l = i
    · exact Or.inl (by rw [hl])
    · exact Or.inr (by rw [h l hl])
  have h0 := key ⟨0, by omega⟩
  have h1 := key ⟨1, by omega⟩
  have h2 := key ⟨2, by omega⟩
  simp only at h0 h1 h2
  omega

/-- The lift of a map with all vertices at `y₀` into the based subcomplex. -/
def liftOf {m : ℕ} (φ : Δ[m] ⟶ Y) (h : AllAt y₀ φ) : Δ[m] ⟶ (basedSubcomplex y₀ : SSet.{u}) :=
  Subcomplex.lift φ (range_le_of_allAt h)

@[simp]
lemma liftOf_ι {m : ℕ} (φ : Δ[m] ⟶ Y) (h : AllAt y₀ φ) :
    liftOf φ h ≫ (basedSubcomplex y₀).ι = φ := rfl

/-! ### The Kan property -/

lemma isCompatible_comp {X Z : SSet.{u}} {n : ℕ} {i : Fin (n + 3)}
    {f : ∀ (j : Fin (n + 3)) (_ : j ≠ i), Δ[n + 1] ⟶ X} (hf : horn.IsCompatible f) (g : X ⟶ Z) :
    horn.IsCompatible (fun j hj => f j hj ≫ g) := by
  rw [horn.isCompatible_iff] at hf ⊢
  intro j k hj hk hjk
  rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]

/-- **The based-vertex subcomplex of a Kan complex is a Kan complex.** -/
instance basedSubcomplex_kanComplex [KanComplex Y] (y₀ : Y _⦋0⦌) :
    KanComplex (basedSubcomplex y₀ : SSet.{u}) := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    -- `Λ[1, i]` is one vertex: fill with the degenerate edge inside the subcomplex.
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := ⟨if i = 0 then 1 else 0, by
      fin_cases i <;> simp⟩
    refine ⟨toPt _ ≫ f j hj, fun k hk => ?_⟩
    have : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    subst this
    rw [← Category.assoc, show stdSimplex.δ k ≫ toPt Δ[1] = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  | succ n =>
    obtain ⟨φ, hφ⟩ := (isCompatible_comp hf (basedSubcomplex y₀).ι).exists_lift_of_kanComplex
    have hall : AllAt y₀ φ := allAt_of_faces φ (fun l => l ≠ i) (fun k => exists_ne_ne n i k)
      (fun l hl => by rw [hφ l hl]; exact allAt_comp_ι _)
    refine ⟨liftOf φ hall, fun j hj => ?_⟩
    rw [← cancel_mono (basedSubcomplex y₀).ι, Category.assoc, liftOf_ι, hφ j hj]

/-! ### The positive `π` bridge -/

/-- A pointed simplex from its faces. -/
def ptSimplexOfδ {X : SSet.{u}} {x : X _⦋0⦌} {n : ℕ} (σ : Δ[n + 1] ⟶ X)
    (h : ∀ i, stdSimplex.δ i ≫ σ = const x) : X.PtSimplex (n + 1) x where
  map := σ
  comm := by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, boundary.ι_ι, h i]
    rfl

lemma allAt_const {m : ℕ} : AllAt y₀ (const y₀ : (Δ[m] : SSet.{u}) ⟶ Y) := fun _ => by
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (by ext i; fin_cases i; rfl)
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y₀ = y₀
  rw [e, op_id, Functor.map_id_apply]

/-- Push a pointed simplex along a map. -/
def pushPt {X Z : SSet.{u}} (g : X ⟶ Z) {x : X _⦋0⦌} {n : ℕ} (f : X.PtSimplex (n + 1) x) :
    Z.PtSimplex (n + 1) (g.app _ x) :=
  ptSimplexOfδ (f.map ≫ g) (fun i => by rw [← Category.assoc, PtSimplex.δ_map, const_comp])

/-- Push a relation along a map. -/
def pushRel {X Z : SSet.{u}} (g : X ⟶ Z) {x : X _⦋0⦌} {n : ℕ}
    {f f' : X.PtSimplex (n + 1) x} (h : PtSimplex.RelStruct₀ f f') :
    PtSimplex.RelStruct₀ (pushPt g f) (pushPt g f') where
  map := h.map ≫ g
  δ_castSucc_map := by rw [← Category.assoc, h.δ_castSucc_map]; rfl
  δ_succ_map := by rw [← Category.assoc, h.δ_succ_map]; rfl
  δ_map_of_lt j hj := by rw [← Category.assoc, h.δ_map_of_lt j hj, const_comp]
  δ_map_of_gt j hj := by rw [← Category.assoc, h.δ_map_of_gt j hj, const_comp]

variable (y₀) in
/-- A pointed `(n + 1)`-simplex of `Y` at `y₀` has all vertices at `y₀`. -/
lemma allAt_ptSimplex {n : ℕ} (f : Y.PtSimplex (n + 1) y₀) : AllAt y₀ f.map :=
  allAt_of_faces _ (fun _ => True) (exists_ne n) (fun l _ => by
    rw [PtSimplex.δ_map]; exact allAt_const)

/-- Pull a pointed simplex of `Y` back into the based subcomplex. -/
def pullPt {n : ℕ} (f : Y.PtSimplex (n + 1) y₀) :
    (basedSubcomplex y₀ : SSet.{u}).PtSimplex (n + 1) (basePt y₀) :=
  ptSimplexOfδ (liftOf f.map (allAt_ptSimplex y₀ f)) (fun i => by
    rw [← cancel_mono (basedSubcomplex y₀).ι, Category.assoc, liftOf_ι, PtSimplex.δ_map,
      const_comp]
    rfl)

lemma relStruct_faces {n : ℕ} {f g : Y.PtSimplex (n + 1) y₀} (h : PtSimplex.RelStruct₀ f g)
    (l : Fin (n + 3)) : AllAt y₀ (stdSimplex.δ l ≫ h.map) := by
  by_cases h0 : l = (0 : Fin (n + 2)).castSucc
  · subst h0; rw [h.δ_castSucc_map]; exact allAt_ptSimplex y₀ f
  · by_cases h1 : l = (0 : Fin (n + 2)).succ
    · subst h1; rw [h.δ_succ_map]; exact allAt_ptSimplex y₀ g
    · rw [h.δ_map_of_gt l (by
        rw [Fin.lt_def]
        have h0' : l.val ≠ 0 := fun e => h0 (Fin.ext (by simpa using e))
        have h1' : l.val ≠ 1 := fun e => h1 (Fin.ext (by simpa using e))
        simp only [Fin.succ_zero_eq_one, Fin.val_one]
        omega)]
      exact allAt_const

/-- Pull a relation back into the based subcomplex. -/
def pullRel {n : ℕ} {f g : Y.PtSimplex (n + 1) y₀} (h : PtSimplex.RelStruct₀ f g) :
    PtSimplex.RelStruct₀ (pullPt f) (pullPt g) where
  map := liftOf h.map (allAt_of_faces _ (fun _ => True) (exists_ne (n + 1))
    (fun l _ => relStruct_faces h l))
  δ_castSucc_map := by
    rw [← cancel_mono (basedSubcomplex y₀).ι, Category.assoc, liftOf_ι, h.δ_castSucc_map]; rfl
  δ_succ_map := by
    rw [← cancel_mono (basedSubcomplex y₀).ι, Category.assoc, liftOf_ι, h.δ_succ_map]; rfl
  δ_map_of_lt j hj := absurd hj (by simp)
  δ_map_of_gt j hj := by
    rw [← cancel_mono (basedSubcomplex y₀).ι, Category.assoc, liftOf_ι, h.δ_map_of_gt j hj,
      const_comp]
    rfl

/-- Push a pointed simplex of the based subcomplex into `Y`. -/
def pushB {n : ℕ} (f : (basedSubcomplex y₀ : SSet.{u}).PtSimplex (n + 1) (basePt y₀)) :
    Y.PtSimplex (n + 1) y₀ :=
  pushPt (basedSubcomplex y₀).ι f

lemma pushPt_pullPt {n : ℕ} (f : Y.PtSimplex (n + 1) y₀) :
    pushB (pullPt f) = f := by
  apply RelativeMorphism.ext
  rfl

lemma pullPt_pushPt {n : ℕ} (f : (basedSubcomplex y₀ : SSet.{u}).PtSimplex (n + 1) (basePt y₀)) :
    pullPt (pushB f) = f := by
  apply RelativeMorphism.ext
  rw [← cancel_mono (basedSubcomplex y₀).ι]
  rfl

variable (y₀) in
/-- **Positive `π` bridge.** For `n ≥ 1` the based subcomplex and `Y` have the same homotopy
classes of pointed `n`-simplices at `y₀` (underlying sets of `πₙ`). No Kan hypothesis. -/
noncomputable def homotopyClassesEquiv (n : ℕ) :
    HomotopyClasses (basedSubcomplex y₀ : SSet.{u}) (n + 1) (basePt y₀) ≃
      HomotopyClasses Y (n + 1) y₀ where
  toFun := Quot.map pushB (fun _ _ ⟨h⟩ => ⟨pushRel (basedSubcomplex y₀).ι h⟩)
  invFun := Quot.map pullPt (fun _ _ ⟨h⟩ => ⟨pullRel h⟩)
  left_inv c := by
    induction c using Quot.ind
    exact congrArg (Quot.mk _) (pullPt_pushPt _)
  right_inv c := by
    induction c using Quot.ind
    exact congrArg (Quot.mk _) (pushPt_pullPt _)

end Based

end NaturalCoherence
