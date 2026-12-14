import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# Hurewicz classes of pointed simplices

Part 1 of the sphere-model homology tranche (see `SphereModelDegree.lean` for the rest).

For a simplicial set `X`, a vertex `x` and a pointed simplex `f : X.PtSimplex (n + 1) x`
(an `(n + 1)`-simplex all of whose faces are the constant simplex at `x`), the chain

  `ptChain f = ι f - ι (const x)`

of Mathlib's simplicial chain complex `X.chainComplex R` is a cycle in every dimension, for any
coefficient object `R` of any preadditive category with coproducts. Its class is the
**Hurewicz class** `hurewicz R f : R ⟶ X.homology R (n + 1)`.

* `ptChain_d`: `ptChain f` is a cycle.
* `relStructChain_d`: for `ρ : RelStruct₀ f g`, `d (ι ρ - ι const) = ptChain f - ptChain g`.
* `hurewicz_eq_of_relStruct₀`: the Hurewicz class is invariant under `RelStruct₀`, hence under
  the equivalence relation it generates (`hurewicz_eq_of_eqvGen`). No Kan condition is used.
* `hurewicz_const`: the constant simplex has class `0`.
* `hurewicz_pushforward`: naturality along any map of simplicial sets.

These are statements about Mathlib's `SSet.homology` (the alternating face map complex of the
free `R`-object on the simplices).

# The simplicial sphere model `Δ[m]/∂Δ[m]` and its generator

* `sphereModel m`: a `k`-simplex is the base point or a `k`-simplex of `Δ[m]` outside `∂Δ[m]`.
  It has dimension `m` (`HasDimensionLT (m + 1)`), and for `m ≥ 1` its top simplex `ιS` is the
  only nondegenerate `m`-simplex (`eq_ιS_of_mem_nonDegenerate`).
* `proj`, `taut` (the quotient map as a pointed simplex), `classify f` (the classifying map of a
  pointed simplex `f`), and the **transfer lemma** `hurewicz_eq_classify`.
* `homologyIso : H_{n+2}(Δ[n+2]/∂Δ[n+2]; R) ≅ R`, computed on Mathlib's normalized chain complex,
  and **`hurewicz_taut_homologyIso`**: the class of the quotient map is the generator.
  `hurewicz_eq_homologyIso_inv` combines the two.
-/

open CategoryTheory Limits Simplicial HomologicalComplex

universe w v u

namespace NaturalCoherence.SphereModel

open SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)
variable {X : SSet.{w}} {x : X _⦋0⦌}

/-- The constant `k`-simplex at a vertex `x`. -/
noncomputable abbrev cst (k : ℕ) (x : X _⦋0⦌) : X _⦋k⦌ := yonedaEquiv (const x : Δ[k] ⟶ X)

lemma δ_cst (k : ℕ) (x : X _⦋0⦌) (i : Fin (k + 2)) : X.δ i (cst (k + 1) x) = cst k x := by
  rw [cst, ← stdSimplex.yonedaEquiv_δ_comp, comp_const]

/-- The underlying simplex of a pointed simplex. -/
noncomputable abbrev simplexOf {n : ℕ} (f : X.PtSimplex n x) : X _⦋n⦌ := yonedaEquiv f.map

lemma δ_simplexOf {n : ℕ} (f : X.PtSimplex (n + 1) x) (i : Fin (n + 2)) :
    X.δ i (simplexOf f) = cst n x := by
  rw [simplexOf, ← stdSimplex.yonedaEquiv_δ_comp, PtSimplex.δ_map]

/-- The Hurewicz chain `ι f - ι (const x)` of a pointed `(n + 1)`-simplex. -/
noncomputable def ptChain {n : ℕ} (f : X.PtSimplex (n + 1) x) :
    R ⟶ (X.chainComplex R).X (n + 1) :=
  X.ιChainComplex (simplexOf f) - X.ιChainComplex (cst (n + 1) x)

/-- The Hurewicz chain is a cycle. -/
lemma ptChain_d {n : ℕ} (f : X.PtSimplex (n + 1) x) :
    ptChain R f ≫ (X.chainComplex R).d (n + 1) n = 0 := by
  rw [ptChain, Preadditive.sub_comp, ιChainComplex_d, ιChainComplex_d, sub_eq_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [δ_simplexOf, δ_cst]

/-- The Hurewicz class of a pointed `(n + 1)`-simplex in `H_{n+1}(X; R)`. -/
noncomputable def hurewicz [CategoryWithHomology C] {n : ℕ} (f : X.PtSimplex (n + 1) x) :
    R ⟶ X.homology R (n + 1) :=
  (X.chainComplex R).liftCycles (ptChain R f) n (by simp) (ptChain_d R f) ≫
    (X.chainComplex R).homologyπ (n + 1)

/-- The chain `ι ρ - ι const` of a `RelStruct₀`. -/
noncomputable def relStructChain {n : ℕ} {f g : X.PtSimplex (n + 1) x}
    (ρ : PtSimplex.RelStruct₀ f g) : R ⟶ (X.chainComplex R).X (n + 2) :=
  X.ιChainComplex (yonedaEquiv ρ.map) - X.ιChainComplex (cst (n + 2) x)

/-- The boundary of the chain of a `RelStruct₀ f g` is `ptChain f - ptChain g`, in every
dimension. -/
lemma relStructChain_d {n : ℕ} {f g : X.PtSimplex (n + 1) x}
    (ρ : PtSimplex.RelStruct₀ f g) :
    relStructChain R ρ ≫ (X.chainComplex R).d (n + 2) (n + 1) = ptChain R f - ptChain R g := by
  rw [relStructChain, Preadditive.sub_comp, ιChainComplex_d, ιChainComplex_d,
    ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ j : Fin (n + 1),
      X.δ j.succ.succ (yonedaEquiv ρ.map) = cst (n + 1) x := by
    intro j
    rw [← stdSimplex.yonedaEquiv_δ_comp, ρ.δ_map_of_gt _ (by
      rw [Fin.lt_def]; simp)]
  have h0 : X.δ 0 (yonedaEquiv ρ.map) = simplexOf f := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg yonedaEquiv ρ.δ_castSucc_map
  have h1 : X.δ 1 (yonedaEquiv ρ.map) = simplexOf g := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg yonedaEquiv ρ.δ_succ_map
  simp only [Fin.succ_zero_eq_one, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, hrest, δ_cst, sub_self, smul_zero, Finset.sum_const_zero, add_zero, h0, h1,
    ptChain]
  abel

section Homology

variable [CategoryWithHomology C]

lemma liftCycles_sub {n : ℕ} (a b : R ⟶ (X.chainComplex R).X (n + 1))
    (ha : a ≫ (X.chainComplex R).d (n + 1) n = 0) (hb : b ≫ (X.chainComplex R).d (n + 1) n = 0) :
    (X.chainComplex R).liftCycles (a - b) n (by simp) (by
        rw [Preadditive.sub_comp, ha, hb, sub_zero]) =
      (X.chainComplex R).liftCycles a n (by simp) ha -
        (X.chainComplex R).liftCycles b n (by simp) hb := by
  rw [← cancel_mono ((X.chainComplex R).iCycles (n + 1))]
  simp [Preadditive.sub_comp]

/-- Invariance of the Hurewicz class under `RelStruct₀`. -/
theorem hurewicz_eq_of_relStruct₀ {n : ℕ} {f g : X.PtSimplex (n + 1) x}
    (ρ : PtSimplex.RelStruct₀ f g) : hurewicz R f = hurewicz R g := by
  rw [← sub_eq_zero, hurewicz, hurewicz, ← Preadditive.sub_comp,
    ← liftCycles_sub R _ _ (ptChain_d R f) (ptChain_d R g)]
  exact (X.chainComplex R).liftCycles_homologyπ_eq_zero_of_boundary _ n (by simp)
    (relStructChain R ρ) (relStructChain_d R ρ).symm

/-- Invariance under the equivalence relation generated by `RelStruct₀`. -/
theorem hurewicz_eq_of_eqvGen {n : ℕ} {f g : X.PtSimplex (n + 1) x}
    (h : Relation.EqvGen (fun f g : X.PtSimplex (n + 1) x => Nonempty (PtSimplex.RelStruct₀ f g))
      f g) : hurewicz R f = hurewicz R g := by
  induction h with
  | rel _ _ h => exact hurewicz_eq_of_relStruct₀ R h.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The constant pointed simplex has Hurewicz class `0`. -/
theorem hurewicz_const {n : ℕ} :
    hurewicz R (RelativeMorphism.const : X.PtSimplex (n + 1) x) = 0 := by
  have : ptChain R (RelativeMorphism.const : X.PtSimplex (n + 1) x) = 0 := by
    rw [ptChain, sub_eq_zero]; rfl
  rw [hurewicz]
  have h0 : (X.chainComplex R).liftCycles (ptChain R
      (RelativeMorphism.const : X.PtSimplex (n + 1) x)) n (by simp) (ptChain_d R _) = 0 := by
    rw [← cancel_mono ((X.chainComplex R).iCycles (n + 1))]; simp [this]
  rw [h0, zero_comp]


/-- Naturality of the Hurewicz class along any map of simplicial sets. -/
theorem hurewicz_naturality {Y : SSet.{w}} (φ : X ⟶ Y) {n : ℕ} (f : X.PtSimplex (n + 1) x)
    {y : Y _⦋0⦌} (g : Y.PtSimplex (n + 1) y) (hy : φ.app _ x = y) (hfg : f.map ≫ φ = g.map) :
    hurewicz R f ≫ SSet.homologyMap φ R (n + 1) = hurewicz R g := by
  have hc : ptChain R f ≫ (chainComplexMap φ R).f (n + 1) = ptChain R g := by
    rw [ptChain, ptChain, Preadditive.sub_comp, ι_chainComplexMap_f, ι_chainComplexMap_f,
      simplexOf, simplexOf, cst, cst, ← yonedaEquiv_comp, ← yonedaEquiv_comp, hfg, const_comp,
      hy]
  rw [hurewicz, hurewicz, Category.assoc, homologyπ_naturality, liftCycles_comp_cyclesMap_assoc]
  simp only [hc]

end Homology

/-! ## The sphere model `Δ[m]/∂Δ[m]` -/

section Model

variable (m : ℕ)

open Classical in
/-- The simplicial sphere model `Δ[m]/∂Δ[m]`: a `k`-simplex is either the base point (`none`)
or a `k`-simplex of `Δ[m]` that is not in the boundary (a surjection `[k] ⟶ [m]`). -/
noncomputable def sphereModel : SSet.{w} where
  obj k := Option {s : (Δ[m] : SSet.{w}).obj k // s ∉ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k}
  map θ := ↾fun t => t.bind (fun s =>
    if h : (Δ[m] : SSet.{w}).map θ s.1 ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj _ then none
    else some ⟨_, h⟩)
  map_id k := by
    ext t
    rcases t with _ | ⟨s, hs⟩
    · rfl
    · simp [hs]
  map_comp θ θ' := by
    ext t
    rcases t with _ | ⟨s, hs⟩
    · rfl
    · by_cases h1 : (Δ[m] : SSet.{w}).map θ s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj _
      · have h2 := (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).map θ' h1
        simp only [Set.mem_preimage] at h2
        simp [h1, h2]
      · simp [h1]

variable {m}

/-- The base point of the sphere model. -/
def base : (sphereModel.{w} m) _⦋0⦌ := none

lemma map_none {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    (sphereModel.{w} m).map θ none = none := rfl

lemma map_some {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (s : (Δ[m] : SSet.{w}).obj k) (hs : s ∉ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k)
    (hs' : (Δ[m] : SSet.{w}).map θ s ∉ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k') :
    (sphereModel.{w} m).map θ (some ⟨s, hs⟩) = some ⟨_, hs'⟩ := by
  have key : ∀ (d : Decidable ((Δ[m] : SSet.{w}).map θ s ∈
      (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k')),
      (@dite _ _ d (fun _ => (none : (sphereModel.{w} m).obj k'))
        (fun h => some ⟨_, h⟩)) = some ⟨_, hs'⟩ := by
    intro d; simp [hs']
  exact key _

lemma none_mem_degenerate (k : ℕ) :
    (none : (sphereModel.{w} m) _⦋k + 1⦌) ∈ (sphereModel.{w} m).degenerate (k + 1) :=
  (sphereModel.{w} m).σ_mem_degenerate 0 (none : (sphereModel.{w} m) _⦋k⦌)

lemma mem_boundary_of_lt {k : ℕ} (hk : k < m) (s : (Δ[m] : SSet.{w}) _⦋k⦌) :
    s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj _ := by
  rw [boundary_obj_eq_univ k m hk]; trivial

lemma mem_boundary_of_degenerate {k : ℕ} (hk : k ≤ m) (s : (Δ[m] : SSet.{w}) _⦋k⦌)
    (hs : s ∈ (Δ[m] : SSet.{w}).degenerate k) :
    s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj _ := by
  obtain ⟨j, hj, f, y, rfl⟩ := hs
  exact (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).map f.op (mem_boundary_of_lt (by omega) y)

/-- Every simplex of dimension `> m` of the sphere model is degenerate. -/
lemma degenerate_of_lt {k : ℕ} (hk : m < k) (t : (sphereModel.{w} m) _⦋k⦌) :
    t ∈ (sphereModel.{w} m).degenerate k := by
  rcases t with _ | ⟨s, hs⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact none_mem_degenerate k
  · have hd : s ∈ (Δ[m] : SSet.{w}).degenerate k := by
      rw [(Δ[m] : SSet.{w}).degenerate_eq_univ_of_hasDimensionLT (m + 1) k (by omega)]
      trivial
    obtain ⟨j, hj, f, y, rfl⟩ := hd
    have hy : y ∉ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj _ := fun h =>
      hs ((∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).map f.op h)
    exact ⟨j, hj, f, some ⟨y, hy⟩, (map_some f.op y hy hs)⟩

instance : (sphereModel.{w} m).HasDimensionLT (m + 1) where
  degenerate_eq_top k hk := by
    ext t
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    exact degenerate_of_lt (by omega) t

/-- The identity `m`-simplex of `Δ[m]`. -/
noncomputable def topSimplex : (Δ[m] : SSet.{w}) _⦋m⦌ :=
  (stdSimplex.objEquiv (m := Opposite.op ⦋m⦌)).symm (𝟙 ⦋m⦌)

lemma topSimplex_notMem : (topSimplex (m := m) : (Δ[m] : SSet.{w}) _⦋m⦌) ∉
    (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj _ := fun h =>
  (mem_nonDegenerate_iff_notMem_degenerate _ _).1
    (stdSimplex.objEquiv_symm_id_mem_nonDegenerate.{w} m) (by
      exact absurd h (stdSimplex.notMem_boundary.{w} m))

/-- The top simplex of the sphere model. -/
noncomputable def ιS : (sphereModel.{w} m) _⦋m⦌ := some ⟨topSimplex, topSimplex_notMem⟩

lemma ιS_mem_nonDegenerate : (ιS : (sphereModel.{w} m) _⦋m⦌) ∈ (sphereModel.{w} m).nonDegenerate m := by
  rintro ⟨j, hj, f, y, hy⟩
  rcases y with _ | ⟨t, ht⟩
  · have h : (none : (sphereModel.{w} m) _⦋m⦌) = ιS := hy
    simp [ιS] at h
  · exact ht (mem_boundary_of_lt hj t)

/-- For `m ≥ 1`, the only nondegenerate `m`-simplex of the sphere model is `ιS`. -/
lemma eq_ιS_of_mem_nonDegenerate {n : ℕ} (t : (sphereModel.{w} (n + 1)) _⦋n + 1⦌)
    (ht : t ∈ (sphereModel.{w} (n + 1)).nonDegenerate (n + 1)) : t = ιS := by
  rcases t with _ | ⟨s, hs⟩
  · exact absurd (none_mem_degenerate n) ht
  · have hnd : s ∈ (Δ[n + 1] : SSet.{w}).nonDegenerate (n + 1) := fun hd =>
      hs (mem_boundary_of_degenerate le_rfl s hd)
    rw [stdSimplex.nonDegenerate_top_dim] at hnd
    subst hnd
    rfl

lemma map_some_of_mem {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (s : (Δ[m] : SSet.{w}).obj k) (hs : s ∉ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k)
    (hs' : (Δ[m] : SSet.{w}).map θ s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k') :
    (sphereModel.{w} m).map θ (some ⟨s, hs⟩) = none := by
  have key : ∀ (d : Decidable ((Δ[m] : SSet.{w}).map θ s ∈
      (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k')),
      (@dite _ _ d (fun _ => (none : (sphereModel.{w} m).obj k'))
        (fun h => some ⟨_, h⟩)) = none := by
    intro d; simp [hs']
  exact key _

variable (m) in
open Classical in
/-- The quotient map `Δ[m] ⟶ Δ[m]/∂Δ[m]`. -/
noncomputable def proj : (Δ[m] : SSet.{w}) ⟶ sphereModel.{w} m where
  app k := ↾fun s => if h : s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k then none
    else some ⟨s, h⟩
  naturality k k' θ := by
    ext s
    by_cases hs : s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k
    · have h2 := (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).map θ hs
      simp only [Set.mem_preimage] at h2
      simp [hs, h2, map_none]
      rfl
    · by_cases h2 : (Δ[m] : SSet.{w}).map θ s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k'
      · simp [hs, h2, map_some_of_mem θ s hs h2]
        rfl
      · simp [hs, h2, map_some θ s hs h2]
        rfl

lemma proj_app_of_mem {k : SimplexCategoryᵒᵖ} (s : (Δ[m] : SSet.{w}).obj k)
    (hs : s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k) : (proj m).app k s = none := by
  have key : ∀ (d : Decidable (s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k)),
      (@dite _ _ d (fun _ => (none : (sphereModel.{w} m).obj k)) (fun h => some ⟨_, h⟩)) = none := by
    intro d; simp [hs]
  exact key _

lemma proj_app_of_notMem {k : SimplexCategoryᵒᵖ} (s : (Δ[m] : SSet.{w}).obj k)
    (hs : s ∉ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k) :
    (proj m).app k s = some ⟨s, hs⟩ := by
  have key : ∀ (d : Decidable (s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k)),
      (@dite _ _ d (fun _ => (none : (sphereModel.{w} m).obj k)) (fun h => some ⟨_, h⟩)) =
        some ⟨s, hs⟩ := by
    intro d; simp [hs]
  exact key _

variable (m) in
/-- The tautological pointed `m`-simplex of the sphere model: the quotient map. -/
noncomputable def taut : (sphereModel.{w} m).PtSimplex m base where
  map := proj m
  comm := by
    ext k ⟨s, hs⟩
    change (proj m).app k s = _
    rw [proj_app_of_mem s hs]
    rfl

lemma simplexOf_taut : simplexOf (taut.{w} m) = ιS := by
  change yonedaEquiv (𝟙 _ ≫ proj m) = ιS
  rw [yonedaEquiv_comp]
  exact proj_app_of_notMem _ topSimplex_notMem

lemma cst_base (k : ℕ) : cst k (base : (sphereModel.{w} m) _⦋0⦌) = none := rfl

/-- On the boundary, a pointed simplex is constant. -/
lemma PtSimplex.app_of_mem {X : SSet.{w}} {x : X _⦋0⦌} (f : X.PtSimplex m x)
    {k : SimplexCategoryᵒᵖ} (s : (Δ[m] : SSet.{w}).obj k)
    (hs : s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k) :
    f.map.app k s = (const x : (Δ[m] : SSet.{w}) ⟶ X).app k s :=
  congr($(f.comm).app k ⟨s, hs⟩)

/-- The map `Δ[m]/∂Δ[m] ⟶ X` classifying a pointed `m`-simplex. -/
noncomputable def classify {X : SSet.{w}} {x : X _⦋0⦌} (f : X.PtSimplex m x) :
    sphereModel.{w} m ⟶ X where
  app k := ↾fun t => t.elim ((const x : sphereModel.{w} m ⟶ X).app k none) (fun s => f.map.app k s.1)
  naturality k k' θ := by
    ext t
    rcases t with _ | ⟨s, hs⟩
    · change (const x : sphereModel.{w} m ⟶ X).app k' ((sphereModel.{w} m).map θ none) =
        X.map θ ((const x : sphereModel.{w} m ⟶ X).app k none)
      exact congr($((const x : sphereModel.{w} m ⟶ X).naturality θ) none)
    · by_cases h2 : (Δ[m] : SSet.{w}).map θ s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k'
      · change Option.elim ((sphereModel.{w} m).map θ (some ⟨s, hs⟩)) _ _ = X.map θ (f.map.app k s)
        rw [map_some_of_mem θ s hs h2, ← NatTrans.naturality_apply,
          PtSimplex.app_of_mem f _ h2]
        rfl
      · change Option.elim ((sphereModel.{w} m).map θ (some ⟨s, hs⟩)) _ _ = X.map θ (f.map.app k s)
        rw [map_some θ s hs h2, ← NatTrans.naturality_apply]
        rfl

lemma proj_classify {X : SSet.{w}} {x : X _⦋0⦌} (f : X.PtSimplex m x) :
    proj m ≫ classify f = f.map := by
  ext k s
  by_cases hs : s ∈ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj k
  · change Option.elim ((proj m).app k s) _ _ = _
    rw [proj_app_of_mem s hs]
    exact (PtSimplex.app_of_mem f s hs).symm
  · change Option.elim ((proj m).app k s) _ _ = _
    rw [proj_app_of_notMem s hs]
    rfl

lemma classify_base {X : SSet.{w}} {x : X _⦋0⦌} (f : X.PtSimplex m x) :
    (classify f).app _ base = x := by
  exact yonedaEquiv_const x

end Model

section Transfer

variable [CategoryWithHomology C]

/-- **Transfer lemma.** The Hurewicz class of a pointed `(n + 1)`-simplex `f` of any simplicial
set is the image of the tautological class of the sphere model under the classifying map
`Δ[n+1]/∂Δ[n+1] ⟶ X` of `f`. -/
theorem hurewicz_eq_classify {n : ℕ} (f : X.PtSimplex (n + 1) x) :
    hurewicz R f = hurewicz R (taut.{w} (n + 1)) ≫ SSet.homologyMap (classify f) R (n + 1) :=
  (hurewicz_naturality R (classify f) (taut (n + 1)) f (classify_base f) (proj_classify f)).symm

end Transfer

/-! ## The generator of `H_{n+2}(Δ[n+2]/∂Δ[n+2]; R)` -/

section Generator

variable (n : ℕ)

/-- The normalized chains of the sphere model vanish in degree `n + 3`. -/
lemma isZero_normalized_succ :
    IsZero (((sphereModel.{w} (n + 2)).normalizedChainComplex R).X (n + 3)) :=
  (sphereModel.{w} (n + 2)).isZero_normalizedChainComplex_X_of_hasDimensionLT R (n + 3) (n + 3)

/-- The normalized chains of the sphere model vanish in degree `n + 1`. -/
lemma isZero_normalized_pred :
    IsZero (((sphereModel.{w} (n + 2)).normalizedChainComplex R).X (n + 1)) := by
  rw [IsZero.iff_id_eq_zero]
  ext t ht
  exfalso
  rcases t with _ | ⟨s, hs⟩
  · exact ht (none_mem_degenerate n)
  · exact hs (mem_boundary_of_lt (by omega) s)

/-- The normalized chains of the sphere model in degree `n + 2` are one copy of `R`, spanned
by the top simplex `ιS`. -/
noncomputable def topIso : ((sphereModel.{w} (n + 2)).normalizedChainComplex R).X (n + 2) ≅ R where
  hom := Cofan.IsColimit.desc
    ((sphereModel.{w} (n + 2)).isColimitCofanNormalizedChainComplex R (n + 2)) (fun _ => 𝟙 R)
  inv := (sphereModel.{w} (n + 2)).ιNormalizedChainComplex ιS
  hom_inv_id := by
    ext t ht
    obtain rfl := eq_ιS_of_mem_nonDegenerate (n := n + 1) t ht
    have : (sphereModel.{w} (n + 2)).ιNormalizedChainComplex ιS ≫ Cofan.IsColimit.desc
        ((sphereModel.{w} (n + 2)).isColimitCofanNormalizedChainComplex R (n + 2)) (fun _ => 𝟙 R) =
          𝟙 R := Cofan.IsColimit.fac
      ((sphereModel.{w} (n + 2)).isColimitCofanNormalizedChainComplex R (n + 2)) (fun _ => 𝟙 R)
      ⟨ιS, ιS_mem_nonDegenerate⟩
    rw [reassoc_of% this, Category.comp_id]
  inv_hom_id := by
    exact Cofan.IsColimit.fac
      ((sphereModel.{w} (n + 2)).isColimitCofanNormalizedChainComplex R (n + 2)) (fun _ => 𝟙 R)
      ⟨ιS, ιS_mem_nonDegenerate⟩

lemma normalized_d_in :
    ((sphereModel.{w} (n + 2)).normalizedChainComplex R).d (n + 3) (n + 2) = 0 :=
  (isZero_normalized_succ R n).eq_of_src _ _

lemma normalized_d_out :
    ((sphereModel.{w} (n + 2)).normalizedChainComplex R).d (n + 2) (n + 1) = 0 :=
  (isZero_normalized_pred R n).eq_of_tgt _ _

variable [CategoryWithHomology C]

/-- **`H_{n+2}(Δ[n+2]/∂Δ[n+2]; R) ≅ R`**, through the normalized chain complex. -/
noncomputable def homologyIso : (sphereModel.{w} (n + 2)).homology R (n + 2) ≅ R :=
  asIso (HomologicalComplex.homologyMap
      ((sphereModel.{w} (n + 2)).toNormalizedChainComplex R) (n + 2)) ≪≫
    (((sphereModel.{w} (n + 2)).normalizedChainComplex R).isoHomologyπ (n + 3) (n + 2) (by simp)
      (normalized_d_in R n)).symm ≪≫
    ((sphereModel.{w} (n + 2)).normalizedChainComplex R).iCyclesIso (n + 2) (n + 1) (by simp)
      (normalized_d_out R n) ≪≫
    topIso R n

/-- **The generator.** The Hurewicz class of the tautological pointed simplex (the quotient map
`Δ[n+2] ⟶ Δ[n+2]/∂Δ[n+2]`) corresponds to `𝟙 R` under `homologyIso`. -/
theorem hurewicz_taut_homologyIso :
    hurewicz R (taut.{w} (n + 2)) ≫ (homologyIso R n).hom = 𝟙 R := by
  have hchain : ptChain R (taut.{w} (n + 2)) ≫
      ((sphereModel.{w} (n + 2)).toNormalizedChainComplex R).f (n + 2) =
        (sphereModel.{w} (n + 2)).ιNormalizedChainComplex ιS := by
    rw [ptChain, Preadditive.sub_comp, ιChainComplex_toNormalizedChainComplex_f,
      ιChainComplex_toNormalizedChainComplex_f, simplexOf_taut, cst_base,
      ιNormalizedChainComplex_eq_zero _ _ (none_mem_degenerate (n + 1)), sub_zero]
  simp only [homologyIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, iCyclesIso_hom, hurewicz,
    Category.assoc, homologyπ_naturality_assoc, liftCycles_comp_cyclesMap_assoc,
    isoHomologyπ_hom_inv_id_assoc, liftCycles_i_assoc, hchain]
  exact (topIso R n).inv_hom_id

/-- `homologyIso` sends the Hurewicz class of any pointed simplex `f` to the composite through
the classifying map. Combined with the generator, `hurewicz R f` is determined by
`H_{n+2}(classify f)`. -/
theorem hurewicz_eq_homologyIso_inv {X : SSet.{w}} {x : X _⦋0⦌} (f : X.PtSimplex (n + 2) x) :
    hurewicz R f = (homologyIso R n).inv ≫ SSet.homologyMap (classify f) R (n + 2) := by
  rw [hurewicz_eq_classify, (Iso.comp_hom_eq_id _).1 (hurewicz_taut_homologyIso R n)]

end Generator

end NaturalCoherence.SphereModel
