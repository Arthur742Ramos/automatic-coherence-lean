import NaturalCoherence.JoyalCore

/-!
# Maximality of the core; realized components are the path components

Two closing statements about the core `core X` of a simplicial set (`QuasiCore.lean`), on top of
Joyal's theorem (`JoyalCore.kanComplex_core`).

## Maximality of the core

* `isInvEdge_of_kanComplex`: **every edge of a Kan complex is invertible** (`IsInvEdge`, an
  `Edge.InvStruct`). Proof: a `Λ[2, 0]` filler gives a right inverse `r` of every edge `e`
  (`exists_rightInv`); applied to `r` it gives `r` a right inverse too, so the class of `e` is an
  isomorphism of the homotopy category and `isInvEdge_iff_isIso` applies.
* `isInvEdge_map`: invertible edges are preserved by every simplicial map (`InvStruct.map`).
* **`range_le_core`**: the image of every simplicial map from a Kan complex lies in the core;
  **`le_core_of_kanComplex`**: every Kan subcomplex of `X` is contained in `core X`.
* **`isGreatest_core`**: for a quasicategory `X`, `core X` is the greatest Kan subcomplex of `X`
  (the existence half is Joyal's theorem, `JoyalCore.kanComplex_core`).

## Realized components (any simplicial set `K`)

The simplicial component `Comp x` (`QuasiCoreKan.compSub`: simplices with all vertices in the
`π₀`-class of `x`) is compared with the topological path components of `|K|`, for Mathlib's
realization `SSet.toTop`.

* `π₀Disc K`: Mathlib's simplicial `π₀ K` with the discrete topology. `classOf s`: the class of
  the vertex `0` of a simplex; all vertices of a simplex have this class (`vtx_class`).
* **`realizedπ₀ K : C(|K|, π₀Disc K)`** (in the `ℝ≥0` model `nnToTop`), glued by chart descent
  (`RealizationChartMap.descend`) from the constant charts `Δᵃ → {classOf s}`: every point of a
  realized simplex goes to the class of its vertices (`realizedπ₀_char`).
* `compRetract x : K ⟶ Comp x`, a simplicial retraction of `(compSub x).ι` (identity on the
  component, constant at `x` elsewhere; a simplicial map because membership in `compSub x` only
  depends on `classOf`), `ι_compRetract`.
* `pathConnectedSpace_nnToTop_comp`: `|Comp x|` is path connected (every point is joined to a
  realized vertex inside its simplex; vertices with equal `π₀`-class in `Comp x` are joined
  along realized edges, `π₀_comp_eq`).
* **`range_realize_ι`**: the range of `|ι| : |Comp x| ⟶ |K|` is the fibre of the realized `π₀`
  map over the class of `x`, hence clopen (`isClopen_range_toTop_ι`).
* **`pathComponent_eq_range`** and **`compHomeoPathComponent`**: for every point `q` of
  `|Comp x|`, the path component of `|ι| q` in `|K|` is exactly the range of `|ι|`, and
  `|Comp x| ≃ₜ pathComponent (|ι| q)` (the homeomorphism is `|ι|` itself, with continuous inverse
  `|compRetract x|`). `exists_pathComponent_eq`: every path component of `|K|` arises this way.
  `vertexPt_pathComponent_eq_iff`: realized vertices lie in the same path component iff they have
  the same simplicial `π₀`-class.

No hypothesis on `K` is used for this section.

## The core application

* **`core_pathComponent_contractibleSpace`**: for a quasicategory `X` with empty or contractible
  mapping spaces (`EmptyOrContractibleMaps X`, the conditional hypothesis of STATUS section 39),
  every path component of `|core X|` is a `ContractibleSpace`, and it is homeomorphic (by the
  realized inclusion) to `|Comp x|` for a vertex `x` (`core_compHomeoPathComponent`). The
  contraction of `|Comp x|` is section 45's; no Whitehead theorem is used.
* `nerve_core_pathComponent_contractibleSpace`: unconditional for nerves of preorders.
-/

open CategoryTheory Simplicial SSet Opposite Topology

universe u

namespace NaturalCoherence.CoreComponents

open QuasiCore

/-! ### Edges of Kan complexes are invertible -/

section KanEdges

variable {K : SSet.{u}} [KanComplex K]

/-- A `Λ[2, 0]` filler: every edge of a Kan complex has a right inverse up to a `2`-simplex. -/
theorem exists_rightInv {x y : K _⦋0⦌} (e : Edge x y) :
    ∃ r : Edge y x, Nonempty (Edge.CompStruct e r (Edge.id x)) := by
  have hsq : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (Edge.id x).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      (Edge.id x).src_eq]
  let σ₀ : (Λ[2, 0] : SSet.{u}) ⟶ K := horn₂₀.isPushout.desc _ _ hsq
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (n := 1) (i := 0) σ₀
  let s : K _⦋2⦌ := yonedaEquiv τ
  have h2 : K.δ 2 s = e.edge := by
    rw [← JoyalCore.face_of_eq hτ 2 (by decide)]
    change yonedaEquiv (horn₂₀.ι₀₁ ≫ σ₀) = _
    rw [horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]
  have h1 : K.δ 1 s = (Edge.id x).edge := by
    rw [← JoyalCore.face_of_eq hτ 1 (by decide)]
    change yonedaEquiv (horn₂₀.ι₀₂ ≫ σ₀) = _
    rw [horn₂₀.isPushout.inr_desc, Equiv.apply_symm_apply]
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, c, hc⟩ := Edge.CompStruct.exists_of_simplex s
  have he₀₁ : e₀₁.edge = e.edge := by rw [← c.d₂, hc, h2]
  have he₀₂ : e₀₂.edge = (Edge.id x).edge := by rw [← c.d₁, hc, h1]
  have hx₁ : x₁ = y := by rw [← e₀₁.tgt_eq, he₀₁, e.tgt_eq]
  have hx₂ : x₂ = x := by rw [← e₀₂.tgt_eq, he₀₂, (Edge.id x).tgt_eq]
  exact ⟨e₁₂.ofEq hx₁ hx₂, ⟨c.ofEq he₀₁ rfl he₀₂⟩⟩

/-- **Every edge of a Kan complex is invertible.** -/
theorem isInvEdge_of_kanComplex (s : K _⦋1⦌) : IsInvEdge s := by
  let e := Edge.mk' s
  obtain ⟨r, ⟨c⟩⟩ := exists_rightInv e
  obtain ⟨r', ⟨c'⟩⟩ := exists_rightInv r
  have h₁ : hoHom e ≫ hoHom r = 𝟙 _ := by rw [hoHom_comp c, hoHom_id]
  have h₂ : hoHom r ≫ hoHom r' = 𝟙 _ := by rw [hoHom_comp c', hoHom_id]
  have h₃ : hoHom e = hoHom r' := by
    rw [← Category.comp_id (hoHom e), ← h₂, ← Category.assoc, h₁, Category.id_comp]
  have : IsIso (hoHom e) := ⟨hoHom r, h₁, by rw [h₃, h₂]⟩
  exact (isInvEdge_iff_isIso e).2 this

end KanEdges

/-! ### Maximality of the core -/

section Maximal

/-- **Invertible edges are preserved by simplicial maps.** -/
theorem isInvEdge_map {X Y : SSet.{u}} (φ : X ⟶ Y) {e : X _⦋1⦌} (he : IsInvEdge e) :
    IsInvEdge (φ.app _ e) := by
  obtain ⟨I⟩ := he
  exact ⟨(I.map φ).ofEq rfl⟩

/-- **The image of a simplicial map from a Kan complex lies in the core.** -/
theorem range_le_core {K X : SSet.{u}} [KanComplex K] (φ : K ⟶ X) :
    Subcomplex.range φ ≤ core X := by
  rintro m _ ⟨s, rfl⟩ g
  rw [← NatTrans.naturality_apply φ g.op s]
  exact isInvEdge_map φ (isInvEdge_of_kanComplex _)

/-- **Every Kan subcomplex lies in the core.** -/
theorem le_core_of_kanComplex {X : SSet.{u}} (A : X.Subcomplex) [KanComplex (A : SSet.{u})] :
    A ≤ core X := by
  intro m s hs
  exact range_le_core A.ι _ ⟨⟨s, hs⟩, rfl⟩

/-- **The core of a quasicategory is its greatest Kan subcomplex.** -/
theorem isGreatest_core (X : SSet.{u}) [X.Quasicategory] :
    IsGreatest (Set.ofPred fun A : X.Subcomplex => KanComplex A.toSSet) (core X) :=
  ⟨JoyalCore.kanComplex_core X, fun A hA => by
    have : KanComplex (A : SSet.{u}) := hA
    exact le_core_of_kanComplex A⟩

/-- A Kan subcomplex containing the core is the core. -/
theorem eq_core_of_kanComplex_of_le {X : SSet.{u}} (A : X.Subcomplex) [KanComplex (A : SSet.{u})]
    (h : core X ≤ A) : A = core X :=
  le_antisymm (le_core_of_kanComplex A) h

end Maximal

/-! ### Vertices and the simplicial `π₀`-class of a simplex -/

section Classes

variable {K : SSet.{u}}

/-- The vertex `k` of a simplex. -/
abbrev vtx {a : SimplexCategory} (s : K.obj (op a)) (k : Fin (a.len + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ a k).op s

/-- **All vertices of a simplex lie in the same simplicial component.** -/
lemma vtx_class {a : SimplexCategory} (s : K.obj (op a)) (k : Fin (a.len + 1)) :
    π₀.mk (vtx s k) = π₀.mk (vtx s 0) := by
  let g : ⦋1⦌ ⟶ a := SimplexCategory.mkOfLe (n := a.len) 0 k (Fin.zero_le k)
  have h := π₀.sound (Edge.mk' (K.map g.op s))
  have e1 : K.δ 1 (K.map g.op s) = vtx s 0 := by
    change K.map (SimplexCategory.δ 1).op (K.map g.op s) = _
    rw [mapmap]
    have : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋0⦌ a 0 := by
      ext i; fin_cases i; rfl
    rw [this]
  have e0 : K.δ 0 (K.map g.op s) = vtx s k := by
    change K.map (SimplexCategory.δ 0).op (K.map g.op s) = _
    rw [mapmap]
    have : SimplexCategory.δ 0 ≫ g = SimplexCategory.const ⦋0⦌ a k := by
      ext i; fin_cases i; rfl
    rw [this]
  rw [e1, e0] at h
  exact h.symm

/-- `π₀` with the discrete topology. -/
def π₀Disc (K : SSet.{u}) : Type u := π₀ K

instance : TopologicalSpace (π₀Disc K) := ⊥

instance : DiscreteTopology (π₀Disc K) := ⟨rfl⟩

/-- The class of a vertex in `π₀Disc K`. -/
def cls (v : K _⦋0⦌) : π₀Disc K := π₀.mk v

/-- The simplicial component of a simplex (the class of any of its vertices). -/
def classOf {a : SimplexCategory} (s : K.obj (op a)) : π₀Disc K := π₀.mk (vtx s 0)

lemma classOf_eq_vtx {a : SimplexCategory} (s : K.obj (op a)) (k : Fin (a.len + 1)) :
    classOf s = cls (vtx s k) :=
  (vtx_class s k).symm

lemma classOf_map {a b : SimplexCategory} (f : a ⟶ b) (s : K.obj (op b)) :
    classOf (K.map f.op s) = classOf s := by
  unfold classOf vtx
  rw [mapmap, SimplexCategory.const_comp]
  exact (classOf_eq_vtx s _).symm

lemma classOf_zero (v : K _⦋0⦌) : classOf v = cls v := by
  unfold classOf vtx
  rw [map_const_zero_zero]
  rfl

/-- Membership in the component is a condition on `classOf`. -/
lemma mem_compSub_iff {x : K _⦋0⦌} {a : SimplexCategory} (s : K.obj (op a)) :
    s ∈ (compSub x).obj (op a) ↔ classOf s = cls x := by
  constructor
  · intro h; exact h 0
  · intro h k
    exact (classOf_eq_vtx s k).symm.trans h

end Classes

/-! ### The realized `π₀` map -/

section RealizedPi0

variable (K : SSet.{u})

/-- Constant charts: a realized simplex goes to the class of its vertices. -/
def realizedπ₀Charts : RealizationChartMap K (π₀Disc K) where
  chart _ s := ContinuousMap.const _ (classOf s)
  agree f s _ := classOf_map f s

/-- **The realized `π₀` map** `|K| ⟶ π₀ K` (discrete), in the `ℝ≥0` model. -/
noncomputable def realizedπ₀ : C(SSet.nnToTop.obj K, π₀Disc K) :=
  (realizedπ₀Charts K).descend

variable {K}

theorem realizedπ₀_char (a : SimplexCategory) (s : K.obj (op a)) (w : a.toTopObj) :
    realizedπ₀ K (K.characteristicMapAt a s w) = classOf s := by
  unfold realizedπ₀
  rw [RealizationChartMap.descend_characteristic]
  rfl

end RealizedPi0

/-! ### The retraction onto a component -/

section Retract

variable {K : SSet.{u}} (x : K _⦋0⦌)

/-- The constant simplex at the base vertex of `Comp x`. -/
def compConst (m : SimplexCategoryᵒᵖ) : (Comp x).obj m :=
  (Comp x).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (compBase x)

open Classical in
/-- **The simplicial retraction** `K ⟶ Comp x`: identity on the component, constant at `x`
elsewhere. -/
noncomputable def compRetract : K ⟶ Comp x where
  app m := ↾fun s => if h : s ∈ (compSub x).obj m then ⟨s, h⟩ else compConst x m
  naturality m m' f := by
    ext s
    change (if h : K.map f s ∈ (compSub x).obj m' then (⟨K.map f s, h⟩ : (Comp x).obj m')
        else compConst x m') =
      (Comp x).map f (if h : s ∈ (compSub x).obj m then ⟨s, h⟩ else compConst x m)
    have hiff : K.map f s ∈ (compSub x).obj m' ↔ s ∈ (compSub x).obj m := by
      rw [show f = f.unop.op from rfl, mem_compSub_iff, mem_compSub_iff, classOf_map]
    by_cases h : s ∈ (compSub x).obj m
    · simp only [h, hiff.2 h, ↓reduceDIte]
      rfl
    · have h' : K.map f s ∉ (compSub x).obj m' := fun h' => h (hiff.1 h')
      simp only [h, h', ↓reduceDIte]
      unfold compConst
      change _ = (Comp x).map f ((Comp x).map _ _)
      rw [← FunctorToTypes.map_comp_apply]
      congr 2

open Classical in
lemma compRetract_app_of_mem {m : SimplexCategoryᵒᵖ} (s : (Comp x).obj m) :
    (compRetract x).app m s.1 = s := by
  change (if h : s.1 ∈ (compSub x).obj m then (⟨s.1, h⟩ : (Comp x).obj m)
      else compConst x m) = s
  simp only [s.2, ↓reduceDIte]
  rfl

@[simp]
theorem ι_compRetract : (compSub x).ι ≫ compRetract x = 𝟙 _ := by
  ext m s
  exact compRetract_app_of_mem x s

end Retract

/-! ### Path connectedness of the realized component -/

section PathConnected

variable {L : SSet.{u}}

/-- The realized vertex. -/
noncomputable def vertexPt (L : SSet.{u}) (v : L _⦋0⦌) : SSet.nnToTop.obj L :=
  L.characteristicMapAt ⦋0⦌ v default

lemma joined_char {a : SimplexCategory} (s : L.obj (op a)) (w w' : a.toTopObj) :
    Joined (L.characteristicMapAt a s w) (L.characteristicMapAt a s w') :=
  (PathConnectedSpace.joined w w').map (L.characteristicMapAt a s).continuous

lemma char_vertex {a : SimplexCategory} (s : L.obj (op a)) (k : Fin (a.len + 1)) :
    L.characteristicMapAt a s (SimplexCategory.toTopMap (SimplexCategory.const ⦋0⦌ a k) default) =
      vertexPt L (vtx s k) :=
  (L.characteristicMapAt_naturality _ s default).symm

lemma joined_vtx {a : SimplexCategory} (s : L.obj (op a)) (w : a.toTopObj) (k : Fin (a.len + 1)) :
    Joined (L.characteristicMapAt a s w) (vertexPt L (vtx s k)) := by
  rw [← char_vertex]
  exact joined_char s _ _

lemma vtx_edge_zero (e : L _⦋1⦌) : vtx e 0 = L.δ 1 e := by
  unfold vtx
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by ext i; fin_cases i; rfl]
  rfl

lemma vtx_edge_one (e : L _⦋1⦌) : vtx e 1 = L.δ 0 e := by
  unfold vtx
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by ext i; fin_cases i; rfl]
  rfl

/-- Vertices joined by an edge are joined by a path between the realized vertices. -/
lemma joined_of_edge {v w : L _⦋0⦌} (e : Edge v w) : Joined (vertexPt L v) (vertexPt L w) := by
  let w : ⦋1⦌.toTopObj := SimplexCategory.toTopMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) default
  have h := (joined_vtx e.edge w 0).symm.trans (joined_vtx e.edge w 1)
  rwa [vtx_edge_zero, vtx_edge_one, e.src_eq, e.tgt_eq] at h

/-- **Vertices in the same simplicial component have path-joined realizations.** -/
theorem joined_of_π₀_eq {v w : L _⦋0⦌} (h : π₀.mk v = π₀.mk w) :
    Joined (vertexPt L v) (vertexPt L w) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ hab => exact joined_of_edge hab.some
  | refl => exact Joined.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {K : SSet.{u}}

/-- Two vertices of `Comp x` lie in the same component **of `Comp x`**. -/
theorem π₀_comp_eq {x : K _⦋0⦌} (a b : (Comp x) _⦋0⦌) : π₀.mk a = π₀.mk b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have hab : π₀.mk a = π₀.mk b := (mem_compSub_zero.1 ha).trans (mem_compSub_zero.1 hb).symm
  rw [π₀.mk_eq_mk_iff] at hab
  induction hab with
  | rel v w hvw =>
    obtain ⟨e⟩ := hvw
    have hmem := edge_mem_compSub (x := x) e.edge (by rw [e.src_eq]; exact mem_compSub_zero.1 ha)
      (by rw [e.tgt_eq]; exact mem_compSub_zero.1 hb)
    exact π₀.sound (Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
  | refl => rfl
  | symm v w _ ih => exact (ih hb ha).symm
  | trans v u w h₁ _ ih₁ ih₂ =>
    have hu : u ∈ (compSub x).obj (op ⦋0⦌) :=
      mem_compSub_zero.2 (((π₀.mk_eq_mk_iff v u).2 h₁).symm.trans (mem_compSub_zero.1 ha))
    exact (ih₁ ha hu).trans (ih₂ hu hb)

/-- **The realized component is path connected** (no hypothesis on `K`). -/
theorem pathConnectedSpace_nnToTop_comp (x : K _⦋0⦌) :
    PathConnectedSpace (SSet.nnToTop.obj (Comp x)) := by
  have key : ∀ p, Joined p (vertexPt (Comp x) (compBase x)) := by
    intro p
    obtain ⟨n, s, w, rfl⟩ := (Comp x).exists_characteristic_preimage p
    exact (joined_vtx s w 0).trans (joined_of_π₀_eq (π₀_comp_eq _ _))
  exact ⟨⟨vertexPt _ (compBase x)⟩, fun p q => (key p).trans (key q).symm⟩

/-- The same for Mathlib's realization `SSet.toTop`. -/
theorem pathConnectedSpace_toTop_comp (x : K _⦋0⦌) :
    PathConnectedSpace (SSet.toTop.obj (Comp x)) := by
  have := pathConnectedSpace_nnToTop_comp x
  exact (TopCat.homeoOfIso (SSet.nnToTopIso.app (Comp x))).surjective.pathConnectedSpace
    (TopCat.homeoOfIso (SSet.nnToTopIso.app (Comp x))).continuous

end PathConnected

/-! ### A topological lemma: clopen path-connected retracts are path components -/

section Topology

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous map with a continuous left inverse is a homeomorphism onto its range. -/
def homeoRange (i : C(Y, Z)) (r : C(Z, Y)) (h : ∀ y, r (i y) = y) : Y ≃ₜ Set.range i where
  toFun y := ⟨i y, y, rfl⟩
  invFun z := r z
  left_inv y := h y
  right_inv := by
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (congrArg i (h y))
  continuous_toFun := i.continuous.subtype_mk _
  continuous_invFun := r.continuous.comp continuous_subtype_val

/-- A path-connected clopen range is the path component of each of its points. -/
theorem pathComponent_eq_range_of_isClopen [PathConnectedSpace Y] (i : C(Y, Z))
    (hc : IsClopen (Set.range i)) (y : Y) : pathComponent (i y) = Set.range i := by
  apply le_antisymm
  · exact (pathComponent_subset_component _).trans
      (hc.connectedComponent_subset (Set.mem_range_self y))
  · rintro _ ⟨y', rfl⟩
    exact (PathConnectedSpace.joined y y').map i.continuous

end Topology

/-! ### Realized components are the path components -/

section Components

variable {K : SSet.{u}} (x : K _⦋0⦌)

/-- **The range of the realized inclusion is the fibre of the realized `π₀` map** (`ℝ≥0`
model). -/
theorem range_realize_ι :
    Set.range (SSet.nnToTop.map (compSub x).ι) = realizedπ₀ K ⁻¹' {cls x} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨n, s, w, rfl⟩ := (Comp x).exists_characteristic_preimage q
    rw [SSet.characteristicMapAt_map, Set.mem_preimage, realizedπ₀_char, Set.mem_singleton_iff]
    exact (mem_compSub_iff (x := x) s.1).1 s.2
  · intro hp
    obtain ⟨n, s, w, rfl⟩ := K.exists_characteristic_preimage p
    rw [Set.mem_preimage, realizedπ₀_char, Set.mem_singleton_iff] at hp
    refine ⟨(Comp x).characteristicMapAt _ ⟨s, (mem_compSub_iff s).2 hp⟩ w, ?_⟩
    rw [SSet.characteristicMapAt_map]
    rfl

theorem isClopen_range_nnToTop_ι : IsClopen (Set.range (SSet.nnToTop.map (compSub x).ι)) := by
  rw [range_realize_ι]
  exact (isClopen_discrete _).preimage (realizedπ₀ K).continuous

/-- The realization comparison isomorphisms. -/
noncomputable abbrev hK (K : SSet.{u}) : SSet.nnToTop.obj K ≃ₜ SSet.toTop.obj K :=
  TopCat.homeoOfIso (SSet.nnToTopIso.app K)

lemma toTop_map_hK {A B : SSet.{u}} (f : A ⟶ B) (p : SSet.nnToTop.obj A) :
    SSet.toTop.map f (hK A p) = hK B (SSet.nnToTop.map f p) := by
  have := SSet.nnToTopIso.hom.naturality f
  exact (congrArg (fun φ => φ p) (congrArg (fun g => ConcreteCategory.hom g) this)).symm

/-- The realized inclusion `|Comp x| ⟶ |K|` (Mathlib's realization). -/
noncomputable abbrev realizeι : C(SSet.toTop.obj (Comp x), SSet.toTop.obj K) :=
  (SSet.toTop.map (compSub x).ι).hom

/-- The realized retraction `|K| ⟶ |Comp x|`. -/
noncomputable abbrev realizeRetract : C(SSet.toTop.obj K, SSet.toTop.obj (Comp x)) :=
  (SSet.toTop.map (compRetract x)).hom

theorem realizeRetract_realizeι (q : SSet.toTop.obj (Comp x)) :
    realizeRetract x (realizeι x q) = q := by
  change (SSet.toTop.map (compSub x).ι ≫ SSet.toTop.map (compRetract x)) q = q
  rw [← Functor.map_comp, ι_compRetract, CategoryTheory.Functor.map_id]
  rfl

/-- **The realized component is clopen in `|K|`** (Mathlib's realization). -/
theorem isClopen_range_toTop_ι : IsClopen (Set.range (realizeι x)) := by
  have e : Set.range (realizeι x) =
      (hK K).symm ⁻¹' Set.range (SSet.nnToTop.map (compSub x).ι) := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(hK (Comp x)).symm q, ?_⟩
      apply (hK K).injective
      rw [Homeomorph.apply_symm_apply, ← toTop_map_hK, Homeomorph.apply_symm_apply]
    · rintro ⟨q, hq⟩
      refine ⟨hK (Comp x) q, ?_⟩
      change SSet.toTop.map (compSub x).ι (hK (Comp x) q) = p
      rw [toTop_map_hK, hq, Homeomorph.apply_symm_apply]
  rw [e]
  exact (isClopen_range_nnToTop_ι x).preimage (hK K).symm.continuous

/-- **The path component of every point of the realized component is the whole realized
component.** -/
theorem pathComponent_eq_range (q : SSet.toTop.obj (Comp x)) :
    pathComponent (realizeι x q) = Set.range (realizeι x) := by
  have := pathConnectedSpace_toTop_comp x
  exact pathComponent_eq_range_of_isClopen (realizeι x) (isClopen_range_toTop_ι x) q

/-- **`|Comp x|` is homeomorphic to the path component of `|ι| q` in `|K|`**, by the realized
inclusion (with continuous inverse the realized retraction). -/
noncomputable def compHomeoPathComponent (q : SSet.toTop.obj (Comp x)) :
    SSet.toTop.obj (Comp x) ≃ₜ pathComponent (realizeι x q) :=
  (homeoRange (realizeι x) (realizeRetract x) (realizeRetract_realizeι x)).trans
    (Homeomorph.setCongr (pathComponent_eq_range x q).symm)

theorem compHomeoPathComponent_apply (q p : SSet.toTop.obj (Comp x)) :
    (compHomeoPathComponent x q p : SSet.toTop.obj K) = realizeι x p := rfl

/-- The realized base vertex of `Comp x`, in Mathlib's realization. -/
noncomputable def basePt : SSet.toTop.obj (Comp x) := hK (Comp x) (vertexPt _ (compBase x))

/-- The realized vertex of `K` in Mathlib's realization. -/
noncomputable def vertexPtTop (K : SSet.{u}) (v : K _⦋0⦌) : SSet.toTop.obj K :=
  hK K (vertexPt K v)

lemma realizeι_basePt : realizeι x (basePt x) = vertexPtTop K x := by
  change SSet.toTop.map (compSub x).ι (hK (Comp x) _) = _
  rw [toTop_map_hK]
  unfold vertexPt vertexPtTop
  rw [SSet.characteristicMapAt_map]
  rfl

/-- **The path component of the realized vertex `x` is homeomorphic to `|Comp x|`.** -/
noncomputable def compHomeoPathComponentVertex :
    SSet.toTop.obj (Comp x) ≃ₜ pathComponent (vertexPtTop K x) :=
  (compHomeoPathComponent x (basePt x)).trans (Homeomorph.setCongr (by rw [realizeι_basePt]))

/-- **Every path component of `|K|` is the realized component of a vertex.** -/
theorem exists_pathComponent_eq (p : SSet.toTop.obj K) :
    ∃ (v : K _⦋0⦌) (q : SSet.toTop.obj (Comp v)), realizeι v q = p ∧
      pathComponent p = Set.range (realizeι v) := by
  obtain ⟨n, s, w, hs⟩ := K.exists_characteristic_preimage ((hK K).symm p)
  let v := vtx s 0
  have hmem : s ∈ (compSub v).obj (op ⦋n⦌) := (mem_compSub_iff s).2 rfl
  let q : SSet.toTop.obj (Comp v) := hK (Comp v) ((Comp v).characteristicMapAt _ ⟨s, hmem⟩ w)
  have hq : realizeι v q = p := by
    change SSet.toTop.map (compSub v).ι (hK (Comp v) _) = p
    rw [toTop_map_hK, SSet.characteristicMapAt_map]
    change hK K (K.characteristicMapAt _ s w) = p
    rw [hs, Homeomorph.apply_symm_apply]
  exact ⟨v, q, hq, hq ▸ pathComponent_eq_range v q⟩

/-- **Realized vertices are in the same path component iff they are in the same simplicial
component.** The path components of `|K|` correspond to Mathlib's simplicial `π₀ K`. -/
theorem vertexPt_mem_pathComponent_iff (v w : K _⦋0⦌) :
    vertexPtTop K w ∈ pathComponent (vertexPtTop K v) ↔ π₀.mk w = π₀.mk v := by
  rw [← realizeι_basePt v, pathComponent_eq_range]
  constructor
  · rintro ⟨q, hq⟩
    have h1 := congrArg (fun p => realizedπ₀ K ((hK K).symm p)) hq
    obtain ⟨q', rfl⟩ := (hK (Comp v)).surjective q
    rw [toTop_map_hK, Homeomorph.symm_apply_apply] at h1
    unfold vertexPtTop vertexPt at h1
    rw [Homeomorph.symm_apply_apply, realizedπ₀_char, classOf_zero] at h1
    have h2 : SSet.nnToTop.map (compSub v).ι q' ∈ Set.range (SSet.nnToTop.map (compSub v).ι) :=
      ⟨q', rfl⟩
    rw [range_realize_ι, Set.mem_preimage, Set.mem_singleton_iff, h1] at h2
    exact h2
  · intro h
    refine ⟨hK (Comp v) (vertexPt _ ⟨w, mem_compSub_zero.2 h⟩), ?_⟩
    change SSet.toTop.map (compSub v).ι (hK (Comp v) _) = _
    rw [toTop_map_hK]
    unfold vertexPt vertexPtTop
    rw [SSet.characteristicMapAt_map]
    rfl

end Components

/-! ### Application: path components of the realized core -/

section Core

variable {X : SSet.{u}} [X.Quasicategory]

/-- **Path components of `|core X|` are the realized components `|Comp x|`**, by the realized
inclusion (no hypothesis beyond the quasicategory is needed for this identification, which holds
for any simplicial set). -/
noncomputable def core_compHomeoPathComponent (x : (core X : SSet.{u}) _⦋0⦌) :
    SSet.toTop.obj (Comp x) ≃ₜ pathComponent (vertexPtTop (core X : SSet.{u}) x) :=
  compHomeoPathComponentVertex x

/-- **Every path component of `|core X|` is contractible**, for a quasicategory `X` with empty or
contractible mapping spaces (the conditional hypothesis `EmptyOrContractibleMaps X`). The
contraction is transported from `|Comp x|` (section 45, through Joyal's theorem) along the
homeomorphism `compHomeoPathComponent`. -/
theorem core_pathComponent_contractibleSpace (h : EmptyOrContractibleMaps X)
    (p : SSet.toTop.obj (core X : SSet.{u})) : ContractibleSpace (pathComponent p) := by
  obtain ⟨v, q, rfl, -⟩ := exists_pathComponent_eq p
  have := JoyalCore.core_comp_realization_contractibleSpace' h v
  exact (compHomeoPathComponent v q).symm.contractibleSpace

/-- The same, at a realized vertex, with the explicit homeomorphism. -/
theorem core_pathComponent_vertex_contractibleSpace (h : EmptyOrContractibleMaps X)
    (x : (core X : SSet.{u}) _⦋0⦌) :
    ContractibleSpace (pathComponent (vertexPtTop (core X : SSet.{u}) x)) := by
  have := JoyalCore.core_comp_realization_contractibleSpace' h x
  exact (core_compHomeoPathComponent x).symm.contractibleSpace

end Core

/-- **Unconditional instance**: for any preorder `P`, every path component of `|core (nerve P)|`
is contractible. -/
theorem nerve_core_pathComponent_contractibleSpace {P : Type u} [Preorder P]
    (p : SSet.toTop.obj (core (nerve P) : SSet.{u})) : ContractibleSpace (pathComponent p) :=
  core_pathComponent_contractibleSpace (nerve_emptyOrContractibleMaps P) p

end NaturalCoherence.CoreComponents
