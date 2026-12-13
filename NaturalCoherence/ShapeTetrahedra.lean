import NaturalCoherence.RepresentingShapes

/-!
# Strictly natural recipe tetrahedra at arbitrary native data

* `MixedData.map`, `PentagonData.map`: transport of native data along strict maps.
  `mixedUniv`, `spineUniv`: the universal data in `U F Mixed`, `U F Spine`.
  `mixedUniv_map`, `spineUniv_map` (evaluation lemmas): the strict extension of `x` carries the
  universal data exactly to the data classified by `x`.
* `MixedData.boundary`, `PentagonData.boundary`: the glued prescribed boundaries, with face lemmas
  `boundary_face0 … boundary_face3` (the recipe triangles, in the order `d₀..d₃`) and
  `boundary_map` (naturality in strict maps).
* `mixedGlued`, `pentagonGlued`: the uniform `3`-boundaries over the shapes, glued from the
  prescribed faces at the universal data. `mixedGlued_eval`, `pentagonGlued_eval`. They agree with
  the witness boundaries of `Recipes.lean` (`mixedGlued_eq_mixedBoundary`,
  `pentagonGlued_eq_pentagonBoundary`); that is a theorem, not the definition.
* `exists_naturalFiller_mixedGlued`, `exists_naturalFiller_pentagonGlued`: from the natural-filler
  theorem and contractibility of the shapes. `mixedWitnessOp`, `pentagonWitnessOp`: explicit
  natural fillers from the native witnesses.
* For **any** natural filler `ω` (no uniqueness of choices): `mixedTetOf`, `pentagonCellOf` give,
  at every `K` and native data `D`, a tetrahedron (resp. `Path3`) with exactly the prescribed faces
  at `D`; `mixedTetOf_strict`, `pentagonCellOf_strict`: strict naturality.
  `mixed_natural_tetrahedra`, `pentagon_natural_cells`: the packaged statements.

Scope of the pentagon part: the boundary is that of the inner-right pentagon *front* `3`-cell
(`frontSeedFS2_native`), whose faces are `d₀ = reflPath2 (reflPath e)`, `d₁ = d₃ =
reflPath2 (q · (r · s))` and `d₂` the front `2`-cell. It is not the full pentagon witness.
-/

open CategoryTheory Limits Simplicial SSet

namespace NaturalCoherence

open HigherLambdaModel.Lambda

namespace ChosenKan

variable {K L M : ChosenKan.{0}}

/-! ### Transport of native data and the universal data -/

/-- Native mixed data transported along a strict map. -/
noncomputable def MixedData.map (f : K ⟶ L) (D : MixedData K) : MixedData L :=
  ⟨(Hom.toN f).path D.α, (Hom.toN f).path2 D.η, (Hom.toN f).path D.δ⟩

/-- Native pentagon data transported along a strict map. -/
noncomputable def PentagonData.map (f : K ⟶ L) (D : PentagonData K) : PentagonData L :=
  ⟨(Hom.toN f).path D.p, (Hom.toN f).path D.q, (Hom.toN f).path D.r, (Hom.toN f).path D.s⟩

lemma MixedData.map_comp (f : K ⟶ L) (g : L ⟶ M) (D : MixedData K) :
    D.map (f ≫ g) = (D.map f).map g := MixedData.ext rfl rfl rfl

lemma PentagonData.map_comp (f : K ⟶ L) (g : L ⟶ M) (D : PentagonData K) :
    D.map (f ≫ g) = (D.map f).map g := PentagonData.ext rfl rfl rfl rfl

lemma mixedEquiv_comp (x : Shape.Mixed ⟶ K.X) (f : K ⟶ L) :
    L.mixedEquiv (x ≫ f.hom) = (K.mixedEquiv x).map f :=
  MixedData.ext (SSet.yonedaEquiv_comp _ _) (SSet.yonedaEquiv_comp _ _)
    (SSet.yonedaEquiv_comp _ _)

lemma spineEquiv_comp (x : Shape.Spine ⟶ K.X) (f : K ⟶ L) :
    L.spineEquiv (x ≫ f.hom) = (K.spineEquiv x).map f :=
  PentagonData.ext (SSet.yonedaEquiv_comp _ _) (SSet.yonedaEquiv_comp _ _)
    (SSet.yonedaEquiv_comp _ _) (SSet.yonedaEquiv_comp _ _)

lemma mixedEquiv_symm_map (D : MixedData K) (f : K ⟶ L) :
    L.mixedEquiv.symm (D.map f) = K.mixedEquiv.symm D ≫ f.hom := by
  apply L.mixedEquiv.injective
  rw [Equiv.apply_symm_apply, mixedEquiv_comp, Equiv.apply_symm_apply]

lemma spineEquiv_symm_map (D : PentagonData K) (f : K ⟶ L) :
    L.spineEquiv.symm (D.map f) = K.spineEquiv.symm D ≫ f.hom := by
  apply L.spineEquiv.injective
  rw [Equiv.apply_symm_apply, spineEquiv_comp, Equiv.apply_symm_apply]

/-- The universal mixed data: the native triple `(α, η, δ)` of `U F Mixed` classified by the
unit `Mixed ⟶ U F Mixed`. -/
noncomputable def mixedUniv : MixedData (free Shape.Mixed) := (free _).mixedEquiv (unit _)

/-- The universal pentagon data: the four composable paths of `U F Spine` classified by the
unit. -/
noncomputable def spineUniv : PentagonData (free Shape.Spine) := (free _).spineEquiv (unit _)

/-- **Evaluation lemma (mixed).** The strict extension of `x : Mixed ⟶ U K` carries the universal
data exactly to the data classified by `x`. -/
lemma mixedUniv_map (x : Shape.Mixed ⟶ K.X) : mixedUniv.map (lift K x) = K.mixedEquiv x := by
  rw [mixedUniv, ← mixedEquiv_comp, unit_lift]

/-- **Evaluation lemma (pentagon).** -/
lemma spineUniv_map (x : Shape.Spine ⟶ K.X) : spineUniv.map (lift K x) = K.spineEquiv x := by
  rw [spineUniv, ← spineEquiv_comp, unit_lift]

/-- Every native datum is the transport of the universal one along a strict map. -/
lemma mixedUniv_map_symm (D : MixedData K) : mixedUniv.map (lift K (K.mixedEquiv.symm D)) = D := by
  rw [mixedUniv_map, Equiv.apply_symm_apply]

lemma spineUniv_map_symm (D : PentagonData K) :
    spineUniv.map (lift K (K.spineEquiv.symm D)) = D := by
  rw [spineUniv_map, Equiv.apply_symm_apply]

/-! ### The prescribed recipe boundaries -/

/-- The type of tetrahedra whose faces `d₀, d₁, d₂, d₃` are the mixed-whiskering recipe
triangles at the native data `D`. -/
abbrev MixedTet (D : MixedData K) : Type :=
  K.toNKan.Tetrahedron
    (K.toNKan.reflPath2 (K.toNKan.reflPath D.d)).toTriangle
    (K.toNKan.symmPath2 (K.toNKan.associatorPath2 D.α D.γ D.δ)).toTriangle
    (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).toTriangle
    (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).toTriangle

/-- The type of `3`-cells contracting the inner-right pentagon front `2`-cell at the native data
`D` (faces `d₀ = reflPath2 (reflPath e)`, `d₁ = reflPath2 (q · (r · s))`, `d₂ =` the front
`2`-cell, `d₃ = reflPath2 (q · (r · s))`). -/
abbrev PentagonCell (D : PentagonData K) : Type :=
  K.toNKan.Path3 (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s)
    (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s)))

/-- **The glued prescribed mixed boundary at `D`**: the map `∂Δ[3] ⟶ U K` glued from the four
recipe triangles, in the order `d₀, d₁, d₂, d₃`. -/
noncomputable def MixedData.boundary (D : MixedData K) : (∂Δ[3] : SSet.{0}) ⟶ K.X :=
  K.tetBoundary
    (K.toNKan.reflPath2 (K.toNKan.reflPath D.d)).toTriangle
    (K.toNKan.symmPath2 (K.toNKan.associatorPath2 D.α D.γ D.δ)).toTriangle
    (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).toTriangle
    (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).toTriangle

/-- **The glued prescribed pentagon (inner-right front) boundary at `D`.** -/
noncomputable def PentagonData.boundary (D : PentagonData K) : (∂Δ[3] : SSet.{0}) ⟶ K.X :=
  K.tetBoundary
    (K.toNKan.reflPath2 (K.toNKan.reflPath D.e)).toTriangle
    (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s))).toTriangle
    (K.toNKan.pentagonInnerRightFrontPath2 D.p D.q D.r D.s).toTriangle
    (K.toNKan.reflPath2 (K.toNKan.compPath D.q (K.toNKan.compPath D.r D.s))).toTriangle

section Faces

variable (D : MixedData K) (E : PentagonData K)

@[simp] lemma MixedData.boundary_face0 : SSet.boundary.ι 0 ≫ D.boundary =
    SSet.yonedaEquiv.symm (K.toNKan.reflPath2 (K.toNKan.reflPath D.d)).simplex :=
  K.ι_tetBoundary _ _ _ _ 0
@[simp] lemma MixedData.boundary_face1 : SSet.boundary.ι 1 ≫ D.boundary =
    SSet.yonedaEquiv.symm (K.toNKan.symmPath2 (K.toNKan.associatorPath2 D.α D.γ D.δ)).simplex :=
  K.ι_tetBoundary _ _ _ _ 1
@[simp] lemma MixedData.boundary_face2 : SSet.boundary.ι 2 ≫ D.boundary =
    SSet.yonedaEquiv.symm
      (K.toNKan.whiskerRightPath2 (K.toNKan.whiskerLeftPath2 D.α D.η) D.δ).simplex :=
  K.ι_tetBoundary _ _ _ _ 2
@[simp] lemma MixedData.boundary_face3 : SSet.boundary.ι 3 ≫ D.boundary =
    SSet.yonedaEquiv.symm (K.toNKan.whiskerLeftWhiskerRightMidPath2 D.α D.η D.δ).simplex :=
  K.ι_tetBoundary _ _ _ _ 3

@[simp] lemma PentagonData.boundary_face0 : SSet.boundary.ι 0 ≫ E.boundary =
    SSet.yonedaEquiv.symm (K.toNKan.reflPath2 (K.toNKan.reflPath E.e)).simplex :=
  K.ι_tetBoundary _ _ _ _ 0
@[simp] lemma PentagonData.boundary_face1 : SSet.boundary.ι 1 ≫ E.boundary =
    SSet.yonedaEquiv.symm
      (K.toNKan.reflPath2 (K.toNKan.compPath E.q (K.toNKan.compPath E.r E.s))).simplex :=
  K.ι_tetBoundary _ _ _ _ 1
@[simp] lemma PentagonData.boundary_face2 : SSet.boundary.ι 2 ≫ E.boundary =
    SSet.yonedaEquiv.symm (K.toNKan.pentagonInnerRightFrontPath2 E.p E.q E.r E.s).simplex :=
  K.ι_tetBoundary _ _ _ _ 2
@[simp] lemma PentagonData.boundary_face3 : SSet.boundary.ι 3 ≫ E.boundary =
    SSet.yonedaEquiv.symm
      (K.toNKan.reflPath2 (K.toNKan.compPath E.q (K.toNKan.compPath E.r E.s))).simplex :=
  K.ι_tetBoundary _ _ _ _ 3

/-- A `3`-simplex is a mixed tetrahedron at `D` iff its boundary is the glued boundary. -/
lemma MixedData.nonempty_tet_iff :
    Nonempty (MixedTet D) ↔ ∃ t : (Δ[3] : SSet.{0}) ⟶ K.X, ∂Δ[3].ι ≫ t = D.boundary :=
  K.nonempty_tetrahedron_iff _ _ _ _

end Faces

/-- **The glued boundary is natural in strict maps.** Pushing the glued boundary at `D` along a
strict map gives the glued boundary at the transported data. -/
lemma MixedData.boundary_map (D : MixedData K) (f : K ⟶ L) :
    D.boundary ≫ f.hom = (D.map f).boundary := by
  set F := Hom.toN f
  apply K.tetBoundary_comp
  · exact (F.reflPath2_map _ _ (F.reflPath_map _ _ rfl)).symm
  · exact (F.symmPath2_map _ _ rfl
      (F.compPath_map _ _ _ _ (F.compPath_map _ _ _ _ rfl rfl) rfl)
      (F.associatorPath2_map _ _ _ _ _ _ rfl rfl rfl)).symm
  · exact (F.whiskerRightPath2_map _ _ _ _ rfl (F.compPath_map _ _ _ _ rfl rfl)
      (F.compPath_map _ _ _ _ rfl rfl) (F.whiskerLeftPath2_map _ _ _ _ rfl rfl rfl rfl) rfl).symm
  · exact (F.whiskerLeftWhiskerRightMidPath2_map _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).symm

lemma PentagonData.boundary_map (D : PentagonData K) (f : K ⟶ L) :
    D.boundary ≫ f.hom = (D.map f).boundary := by
  set F := Hom.toN f
  apply K.tetBoundary_comp
  · exact (F.reflPath2_map _ _ (F.reflPath_map _ _ rfl)).symm
  · exact (F.reflPath2_map _ _
      (F.compPath_map _ _ _ _ rfl (F.compPath_map _ _ _ _ rfl rfl))).symm
  · exact (F.pentagonInnerRightFrontPath2_map D.p D.q D.r D.s _ _ _ _ rfl rfl rfl rfl rfl).symm
  · exact (F.reflPath2_map _ _
      (F.compPath_map _ _ _ _ rfl (F.compPath_map _ _ _ _ rfl rfl))).symm

/-! ### Uniform glued boundaries over the representing shapes -/

/-- **The glued mixed boundary over the mixed shape**: the uniform `3`-boundary over `Mixed` whose
faces `d₀, d₁, d₂, d₃` are the four mixed recipe triangles at the universal data. -/
noncomputable def mixedGlued : UniformBoundary Shape.Mixed 3 := mixedUniv.boundary

/-- **The glued pentagon boundary over the spine.** -/
noncomputable def pentagonGlued : UniformBoundary Shape.Spine 3 := spineUniv.boundary

/-- **Evaluation of the glued mixed boundary**: at `(K, x)` it is the glued boundary at the data
classified by `x`. -/
lemma mixedGlued_eval (K : ChosenKan.{0}) (x : Shape.Mixed ⟶ K.X) :
    mixedGlued.eval K x = (K.mixedEquiv x).boundary := by
  rw [UniformBoundary.eval, mixedGlued, MixedData.boundary_map, mixedUniv_map]

lemma pentagonGlued_eval (K : ChosenKan.{0}) (x : Shape.Spine ⟶ K.X) :
    pentagonGlued.eval K x = (K.spineEquiv x).boundary := by
  rw [UniformBoundary.eval, pentagonGlued, PentagonData.boundary_map, spineUniv_map]

/-- The glued mixed boundary is the boundary of the repository's native mixed witness. It is
defined by gluing the prescribed faces; this is a theorem, not the definition. -/
lemma mixedGlued_eq_mixedBoundary :
    mixedGlued = mixedBoundary mixedUniv.α mixedUniv.η mixedUniv.δ :=
  ((free _).tetrahedron_boundary _ _ _ _
    ((free Shape.Mixed).toNKan.mixedNormalizedBoundary_native mixedUniv.α mixedUniv.η
      mixedUniv.δ)).symm

/-- The glued pentagon boundary is the boundary of the repository's native pentagon witness. -/
lemma pentagonGlued_eq_pentagonBoundary :
    pentagonGlued = pentagonBoundary spineUniv.p spineUniv.q spineUniv.r spineUniv.s :=
  ((free _).tetrahedron_boundary _ _ _ _
    ((free Shape.Spine).toNKan.frontSeedFS2_native spineUniv.p spineUniv.q spineUniv.r
      spineUniv.s).toTetrahedron).symm

/-- **Natural-filler theorem applied to the mixed shape.** Since `Mixed` is weakly contractible,
the glued mixed boundary has a strictly natural filler (no uniqueness of choices is used). -/
theorem exists_naturalFiller_mixedGlued :
    ∃ ω : NatOp Shape.Mixed (Δ[3] : SSet.{0}), IsNaturalFiller mixedGlued ω :=
  exists_naturalFiller_of_weaklyContractible Shape.Mixed.weaklyContractible _

/-- **Natural-filler theorem applied to the spine.** -/
theorem exists_naturalFiller_pentagonGlued :
    ∃ ω : NatOp Shape.Spine (Δ[3] : SSet.{0}), IsNaturalFiller pentagonGlued ω :=
  exists_naturalFiller_of_weaklyContractible Shape.Spine.weaklyContractible _

/-- The explicit natural filler of the glued mixed boundary: the native witness in
`U F Mixed`, pushed along strict extensions. -/
noncomputable def mixedWitnessOp : NatOp Shape.Mixed (Δ[3] : SSet.{0}) :=
  (NatOp.equiv _ _).symm (SSet.yonedaEquiv.symm
    ((free Shape.Mixed).toNKan.mixedNormalizedBoundary_native mixedUniv.α mixedUniv.η
      mixedUniv.δ).simplex)

/-- The explicit natural filler of the glued pentagon boundary. -/
noncomputable def pentagonWitnessOp : NatOp Shape.Spine (Δ[3] : SSet.{0}) :=
  (NatOp.equiv _ _).symm (SSet.yonedaEquiv.symm
    ((free Shape.Spine).toNKan.frontSeedFS2_native spineUniv.p spineUniv.q spineUniv.r
      spineUniv.s).simplex)

lemma isNaturalFiller_mixedWitnessOp : IsNaturalFiller mixedGlued mixedWitnessOp := by
  intro K x
  rw [mixedWitnessOp, NatOp.equiv_symm_op, ← Category.assoc, mixedGlued_eq_mixedBoundary]
  rfl

lemma isNaturalFiller_pentagonWitnessOp : IsNaturalFiller pentagonGlued pentagonWitnessOp := by
  intro K x
  rw [pentagonWitnessOp, NatOp.equiv_symm_op, ← Category.assoc,
    pentagonGlued_eq_pentagonBoundary]
  rfl

/-! ### Prescribed tetrahedra at arbitrary native data, from any natural filler -/

section Mixed

variable {ω : NatOp Shape.Mixed (Δ[3] : SSet.{0})} (hω : IsNaturalFiller mixedGlued ω)

/-- **The strictly natural mixed tetrahedron at arbitrary native data.** For any natural filler
`ω` of the glued mixed boundary, any chosen Kan complex `K` and any native data `D = (α, η, δ)` of
`K`, the value of `ω` at the map classifying `D` is a tetrahedron whose faces are exactly the
four mixed recipe triangles at `D`, in the order `d₀, d₁, d₂, d₃`. -/
noncomputable def mixedTetOf (K : ChosenKan.{0}) (D : MixedData K) : MixedTet D :=
  K.tetOfBoundary _ _ _ _ (SSet.yonedaEquiv (ω.op K (K.mixedEquiv.symm D))) (by
    rw [Equiv.symm_apply_apply, hω, mixedGlued_eval, Equiv.apply_symm_apply]
    rfl)

include hω in
lemma mixedTetOf_simplex (K : ChosenKan.{0}) (D : MixedData K) :
    (mixedTetOf hω K D).simplex = SSet.yonedaEquiv (ω.op K (K.mixedEquiv.symm D)) := rfl

/-- **Strict naturality** of `mixedTetOf` in strict maps, with the data transported. -/
theorem mixedTetOf_strict (f : K ⟶ L) (D : MixedData K) :
    f.hom.app _ (mixedTetOf hω K D).simplex = (mixedTetOf hω L (D.map f)).simplex := by
  rw [mixedTetOf_simplex, mixedTetOf_simplex, mixedEquiv_symm_map, ω.nat,
    SSet.yonedaEquiv_comp]

end Mixed

section Pentagon

variable {ω : NatOp Shape.Spine (Δ[3] : SSet.{0})} (hω : IsNaturalFiller pentagonGlued ω)

/-- **The strictly natural pentagon `3`-cell at arbitrary native data.** For any natural filler
`ω` of the glued pentagon boundary, any `K` and any four composable native paths `D` of `K`, the
value of `ω` at the map classifying `D` is a `Path3` from the inner-right pentagon front `2`-cell
at `D` to `reflPath2 (q · (r · s))`, with faces `d₀..d₃` the prescribed ones. -/
noncomputable def pentagonCellOf (K : ChosenKan.{0}) (D : PentagonData K) : PentagonCell D :=
  ExtensionalKan.KanComplex.Tetrahedron.toPath3 K.toNKan
    (K.tetOfBoundary _ _ _ _ (SSet.yonedaEquiv (ω.op K (K.spineEquiv.symm D))) (by
      rw [Equiv.symm_apply_apply, hω, pentagonGlued_eval, Equiv.apply_symm_apply]
      rfl))

include hω in
lemma pentagonCellOf_simplex (K : ChosenKan.{0}) (D : PentagonData K) :
    (pentagonCellOf hω K D).simplex = SSet.yonedaEquiv (ω.op K (K.spineEquiv.symm D)) := rfl

/-- **Strict naturality** of `pentagonCellOf`. -/
theorem pentagonCellOf_strict (f : K ⟶ L) (D : PentagonData K) :
    f.hom.app _ (pentagonCellOf hω K D).simplex = (pentagonCellOf hω L (D.map f)).simplex := by
  rw [pentagonCellOf_simplex, pentagonCellOf_simplex, spineEquiv_symm_map, ω.nat,
    SSet.yonedaEquiv_comp]

end Pentagon

/-- **Mixed tetrahedra, natural in arbitrary data of every `K`.** There is a choice, for every
chosen Kan complex `K` and every native triple `D = (α, η, δ)` of `K`, of a tetrahedron with the
exact mixed recipe faces at `D`, which commutes with every strict map. -/
theorem mixed_natural_tetrahedra :
    ∃ T : ∀ (K : ChosenKan.{0}) (D : MixedData K), MixedTet D,
      ∀ (K L : ChosenKan.{0}) (f : K ⟶ L) (D : MixedData K),
        f.hom.app _ (T K D).simplex = (T L (D.map f)).simplex := by
  obtain ⟨ω, hω⟩ := exists_naturalFiller_mixedGlued
  exact ⟨mixedTetOf hω, fun _ _ f D => mixedTetOf_strict hω f D⟩

/-- **Pentagon front `3`-cells, natural in arbitrary data of every `K`.** These contract the
inner-right pentagon front `2`-cell; see the module doc for the scope. -/
theorem pentagon_natural_cells :
    ∃ T : ∀ (K : ChosenKan.{0}) (D : PentagonData K), PentagonCell D,
      ∀ (K L : ChosenKan.{0}) (f : K ⟶ L) (D : PentagonData K),
        f.hom.app _ (T K D).simplex = (T L (D.map f)).simplex := by
  obtain ⟨ω, hω⟩ := exists_naturalFiller_pentagonGlued
  exact ⟨pentagonCellOf hω, fun _ _ f D => pentagonCellOf_strict hω f D⟩

/-- The explicit witness, evaluated at native data, is the native mixed tetrahedron of `U F Mixed`
pushed along the strict extension of the classifying map. -/
lemma mixedTetOf_witness (K : ChosenKan.{0}) (D : MixedData K) :
    (mixedTetOf isNaturalFiller_mixedWitnessOp K D).simplex =
      (mixedFiller mixedUniv.α mixedUniv.η mixedUniv.δ K (K.mixedEquiv.symm D)).simplex := by
  rw [mixedTetOf_simplex, mixedWitnessOp, NatOp.equiv_symm_op, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

lemma pentagonCellOf_witness (K : ChosenKan.{0}) (D : PentagonData K) :
    (pentagonCellOf isNaturalFiller_pentagonWitnessOp K D).simplex =
      (pentagonFiller spineUniv.p spineUniv.q spineUniv.r spineUniv.s K
        (K.spineEquiv.symm D)).simplex := by
  rw [pentagonCellOf_simplex, pentagonWitnessOp, NatOp.equiv_symm_op, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

end ChosenKan

end NaturalCoherence
