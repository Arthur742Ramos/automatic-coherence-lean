import NaturalCoherence.Recipes
import NaturalCoherence.Examples

/-!
# Representing shapes for the mixed and pentagon recipe boundaries

* `weaklyContractible_of_anodyne`: weak contractibility moves along anodyne monomorphisms.
  `isIso_horn_ι_one`, `anodyne_δ_zero_one`, `anodyne_δ_zero_two`: the vertex inclusions
  `Δ[0] ⟶ Δ[1]` and the face `δ₀ : Δ[1] ⟶ Δ[2]` are anodyne.
* `Shape.glueEdge v j`: a new edge glued along one vertex (a pushout), with `desc`, `hom_ext`,
  `incidence` and `weaklyContractible`.
* `Shape.Pinched`: `Δ[2]` with its face `d₀` collapsed (a pushout). `Pinched.desc` builds a map
  out of it from a `2`-simplex `σ` with `d₀ σ = s₀ c` (the `Path2` condition) and `Pinched.hom_ext`
  says a map is determined by its triangle; the classification is stated as an equivalence only
  for `Mixed` (`Mixed.equiv`). `Pinched.weaklyContractible`.
* `Shape.Mixed`: a left edge glued by its target to the source of the pinched triangle and a right
  edge glued by its source to its target. `Mixed.equiv`: maps `Mixed ⟶ Z` are the simplices
  `(α, σ, δ)` with the two incidences `d₀ α = d₁ d₂ σ` and `d₀ σ = s₀ (d₁ δ)`.
  `Mixed.weaklyContractible`.
* `Shape.Spine`: the `4`-edge spine (iterated edge gluing). `Spine.equiv`: maps `Spine ⟶ Z` are
  four composable edges. `Spine.weaklyContractible`. `Spine.toStdSimplex`: the map to `Δ[4]` sending
  the edges to `{0,1}, {1,2}, {2,3}, {3,4}` (not shown to be a monomorphism).
* For a chosen Kan complex `K`: `ChosenKan.tetBoundary` glues four native triangles with the
  tetrahedron incidences into `∂Δ[3] ⟶ U K` with exact faces (`ι_tetBoundary`).
  `boundary_eq_tetBoundary_iff`, `nonempty_tetrahedron_iff`: a native tetrahedron with prescribed
  faces is exactly an extension of the glued boundary.
* `ChosenKan.MixedData`, `ChosenKan.PentagonData`: native data `(α, η, δ)` and `(p, q, r, s)` of
  `K`. `mixedEquiv : (Mixed ⟶ U K) ≃ MixedData K`, `spineEquiv : (Spine ⟶ U K) ≃ PentagonData K`.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed

universe u

namespace NaturalCoherence

/-! ### Weak contractibility along anodyne extensions -/

/-- If `i : D ⟶ A` is an anodyne monomorphism and `D` is weakly contractible, so is `A`. -/
theorem weaklyContractible_of_anodyne {D A : SSet.{u}} (i : D ⟶ A) [Mono i]
    (hi : anodyneExtensions i) (hD : WeaklyContractible D) : WeaklyContractible A := by
  intro Z _
  have hR := mapπ₀_injective_of_rlp _ (pre_app_rlp_of_anodyne i hi (Z := Z))
  have hcomp : ∀ c, mapπ₀ ((MonoidalClosed.pre i).app Z)
      (mapπ₀ ((MonoidalClosed.pre (toPt A)).app Z) c) =
        mapπ₀ ((MonoidalClosed.pre (toPt D)).app Z) c := by
    intro c
    induction c using π₀.rec with | mk v =>
    simp only [mapπ₀_mk]
    rw [← pre_app_app_comp, show i ≫ toPt A = toPt D from stdSimplex.isTerminalObj₀.hom_ext _ _]
  constructor
  · intro c c' h
    apply (hD Z).1
    rw [← hcomp, ← hcomp, h]
  · intro c
    obtain ⟨d, hd⟩ := (hD Z).2 (mapπ₀ ((MonoidalClosed.pre i).app Z) c)
    exact ⟨d, hR (by rw [hcomp, hd])⟩

/-- `Λ[1, i]` is a single vertex: the face inclusion `Δ[0] ⟶ Λ[1, i]` is an isomorphism. -/
lemma isIso_horn_ι_one (i j : Fin 2) (hij : j ≠ i) :
    IsIso (horn.ι.{u} i j hij : (Δ[0] : SSet.{u}) ⟶ Λ[1, i]) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  constructor
  · intro x y _
    apply stdSimplex.objEquiv.injective
    ext k
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  · rintro ⟨x, hx⟩
    refine ⟨stdSimplex.objMk (OrderHom.const _ 0), ?_⟩
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext k
    rw [mem_horn_iff_notMem_range] at hx
    obtain ⟨j', hj', hr⟩ := hx
    have hk : stdSimplex.asOrderHom x k ≠ j' := fun h => hr ⟨k, h⟩
    change ((j.succAbove 0 : Fin 2) : ℕ) = (stdSimplex.asOrderHom x k : ℕ)
    revert hk
    generalize stdSimplex.asOrderHom x k = t
    fin_cases i <;> fin_cases j <;> fin_cases j' <;> fin_cases t <;> simp_all

/-- The vertex inclusions `Δ[0] ⟶ Δ[1]` are anodyne. -/
lemma anodyne_δ_zero_one (j : Fin 2) :
    anodyneExtensions (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hij : j ≠ j.rev := by fin_cases j <;> decide
  have := isIso_horn_ι_one.{u} j.rev j hij
  rw [← horn.ι_ι j.rev j hij]
  exact MorphismProperty.comp_mem _ _ _ (anodyneExtensions.of_isIso _) (anodyneExtensions.horn_ι _)

/-- The face `δ₀ : Δ[1] ⟶ Δ[2]` (the edge `{1, 2}`) is anodyne: it is a cobase change of the
vertex inclusion followed by the horn inclusion `Λ[2, 2] ⟶ Δ[2]`. -/
lemma anodyne_δ_zero_two :
    anodyneExtensions (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  rw [← horn.ι_ι (2 : Fin 3) 0 (by decide)]
  refine MorphismProperty.comp_mem _ _ _ ?_ (anodyneExtensions.horn_ι _)
  exact MorphismProperty.of_isPushout horn₂₂.isPushout.flip (anodyne_δ_zero_one 0)

/-! ### Representing shapes: generic edge gluing -/

lemma yoneda_σ_comp {X : SSet.{0}} {n : ℕ} (j : Fin (n + 1)) (b : Δ[n] ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.σ j ≫ b) = X.σ j (SSet.yonedaEquiv b) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply b, stdSimplex.σ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

namespace Shape

/-- Glue a new edge `Δ[1]` to `X`, identifying its vertex `δ j` (the vertex `1` for `j = 0`, the
vertex `0` for `j = 1`) with the vertex `v` of `X`. -/
noncomputable abbrev glueEdge {X : SSet.{0}} (v : (Δ[0] : SSet.{0}) ⟶ X) (j : Fin 2) : SSet.{0} :=
  pushout v (stdSimplex.δ j : (Δ[0] : SSet.{0}) ⟶ Δ[1])

namespace glueEdge

variable {X : SSet.{0}} (v : (Δ[0] : SSet.{0}) ⟶ X) (j : Fin 2)

/-- The inclusion of the old part. -/
noncomputable abbrev old : X ⟶ glueEdge v j := pushout.inl _ _

/-- The new edge. -/
noncomputable abbrev edge : (Δ[1] : SSet.{0}) ⟶ glueEdge v j := pushout.inr _ _

lemma condition : v ≫ old v j = stdSimplex.δ j ≫ edge v j := pushout.condition

instance : Mono (old v j) :=
  Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout _ _)

lemma anodyne_old : anodyneExtensions (old v j) :=
  MorphismProperty.of_isPushout (IsPushout.of_hasPushout _ _) (anodyne_δ_zero_one j)

/-- Gluing an edge along a vertex preserves weak contractibility. -/
lemma weaklyContractible (hX : WeaklyContractible X) : WeaklyContractible (glueEdge v j) :=
  weaklyContractible_of_anodyne _ (anodyne_old v j) hX

variable {v j} {Z : SSet.{0}}

/-- A map out of `glueEdge v j`: a map `f` on the old part and an edge `e` whose vertex `δ j`
is the image of `v`. -/
noncomputable def desc (f : X ⟶ Z) (e : Z _⦋1⦌) (h : SSet.yonedaEquiv (v ≫ f) = Z.δ j e) :
    glueEdge v j ⟶ Z :=
  pushout.desc f (SSet.yonedaEquiv.symm e) (by
    apply SSet.yonedaEquiv.injective
    rw [h, yoneda_δ_comp, Equiv.apply_symm_apply])

@[reassoc (attr := simp)]
lemma old_desc (f : X ⟶ Z) (e : Z _⦋1⦌) (h : SSet.yonedaEquiv (v ≫ f) = Z.δ j e) :
    old v j ≫ desc f e h = f := pushout.inl_desc _ _ _

@[simp]
lemma edge_desc (f : X ⟶ Z) (e : Z _⦋1⦌) (h : SSet.yonedaEquiv (v ≫ f) = Z.δ j e) :
    SSet.yonedaEquiv (edge v j ≫ desc f e h) = e := by
  rw [desc, pushout.inr_desc, Equiv.apply_symm_apply]

lemma hom_ext {f g : glueEdge v j ⟶ Z} (h₁ : old v j ≫ f = old v j ≫ g)
    (h₂ : SSet.yonedaEquiv (edge v j ≫ f) = SSet.yonedaEquiv (edge v j ≫ g)) : f = g :=
  pushout.hom_ext h₁ (SSet.yonedaEquiv.injective h₂)

/-- The incidence of a map out of `glueEdge v j`. -/
lemma incidence (g : glueEdge v j ⟶ Z) :
    SSet.yonedaEquiv (v ≫ old v j ≫ g) = Z.δ j (SSet.yonedaEquiv (edge v j ≫ g)) := by
  rw [← Category.assoc, condition, Category.assoc, yoneda_δ_comp]

end glueEdge

/-! ### The pinched triangle -/

/-- **The pinched triangle**: `Δ[2]` with its face `d₀` (the edge `{1, 2}`) collapsed to a
point. A map out of it is given by a `2`-simplex whose `d₀` is degenerate (`desc`, `hom_ext`). -/
noncomputable abbrev Pinched : SSet.{0} :=
  pushout (stdSimplex.δ 0 : (Δ[1] : SSet.{0}) ⟶ Δ[2]) (toPt Δ[1])

namespace Pinched

/-- The triangle. -/
noncomputable abbrev tri : (Δ[2] : SSet.{0}) ⟶ Pinched := pushout.inl _ _

/-- The collapsed edge, i.e. the target vertex (vertices `1 = 2`). -/
noncomputable abbrev tgt : (Δ[0] : SSet.{0}) ⟶ Pinched := pushout.inr _ _

/-- The source vertex `0`. -/
noncomputable abbrev src : (Δ[0] : SSet.{0}) ⟶ Pinched :=
  stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ tri

lemma condition : stdSimplex.δ 0 ≫ tri = toPt Δ[1] ≫ tgt := pushout.condition

instance : Mono tgt :=
  Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)

lemma anodyne_tgt : anodyneExtensions tgt :=
  MorphismProperty.of_isPushout (IsPushout.of_hasPushout _ _).flip anodyne_δ_zero_two

/-- **The pinched triangle is weakly contractible.** -/
theorem weaklyContractible : WeaklyContractible Pinched :=
  weaklyContractible_of_anodyne _ anodyne_tgt (weaklyContractible_stdSimplex 0)

variable {Z : SSet.{0}}

lemma toPt_one : toPt (Δ[1] : SSet.{0}) = stdSimplex.σ 0 := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A map out of the pinched triangle: a `2`-simplex `σ` with `d₀ σ = s₀ c`. -/
noncomputable def desc (σ : Z _⦋2⦌) (c : Z _⦋0⦌) (h : Z.δ 0 σ = Z.σ 0 c) : Pinched ⟶ Z :=
  pushout.desc (SSet.yonedaEquiv.symm σ) (SSet.yonedaEquiv.symm c) (by
    rw [toPt_one, stdSimplex.σ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h])

@[simp]
lemma tri_desc (σ : Z _⦋2⦌) (c : Z _⦋0⦌) (h : Z.δ 0 σ = Z.σ 0 c) :
    SSet.yonedaEquiv (tri ≫ desc σ c h) = σ := by
  rw [desc, pushout.inl_desc, Equiv.apply_symm_apply]

@[simp]
lemma tgt_desc (σ : Z _⦋2⦌) (c : Z _⦋0⦌) (h : Z.δ 0 σ = Z.σ 0 c) :
    SSet.yonedaEquiv (tgt ≫ desc σ c h) = c := by
  rw [desc, pushout.inr_desc, Equiv.apply_symm_apply]

lemma src_comp (g : Pinched ⟶ Z) :
    SSet.yonedaEquiv (src ≫ g) = Z.δ 1 (Z.δ 2 (SSet.yonedaEquiv (tri ≫ g))) := by
  rw [Category.assoc, Category.assoc, yoneda_δ_comp, yoneda_δ_comp]

/-- The `d₀` face of the classified triangle is degenerate at the target vertex. -/
lemma incidence (g : Pinched ⟶ Z) :
    Z.δ 0 (SSet.yonedaEquiv (tri ≫ g)) = Z.σ 0 (SSet.yonedaEquiv (tgt ≫ g)) := by
  rw [← yoneda_δ_comp, ← Category.assoc, condition, toPt_one, Category.assoc, yoneda_σ_comp]

lemma hom_ext {f g : Pinched ⟶ Z}
    (h : SSet.yonedaEquiv (tri ≫ f) = SSet.yonedaEquiv (tri ≫ g)) : f = g := by
  have h' : tri ≫ f = tri ≫ g := SSet.yonedaEquiv.injective h
  refine pushout.hom_ext h' (?_ : tgt ≫ f = tgt ≫ g)
  have ht : tgt = stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ tri := by
    rw [condition, ← Category.assoc,
      show stdSimplex.δ 0 ≫ toPt Δ[1] = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp]
  simp only [ht, Category.assoc, h']

end Pinched

/-! ### The mixed shape -/

/-- The pinched triangle with a left edge glued, by its target, to the source vertex. -/
noncomputable abbrev MixedLeft : SSet.{0} := glueEdge Pinched.src 0

/-- **The mixed shape.** A left edge glued by its target to the source of a pinched triangle
(`Δ[2]` with `d₀` collapsed), and a right edge glued by its source to the target of the pinched
triangle. Maps out of it are the data `α, η, δ` of the mixed-whiskering boundary. -/
noncomputable abbrev Mixed : SSet.{0} := glueEdge (Pinched.tgt ≫ glueEdge.old Pinched.src 0) 1

namespace Mixed

/-- The left edge. -/
noncomputable abbrev left : (Δ[1] : SSet.{0}) ⟶ Mixed := glueEdge.edge _ 0 ≫ glueEdge.old _ 1

/-- The pinched triangle. -/
noncomputable abbrev tri : (Δ[2] : SSet.{0}) ⟶ Mixed :=
  Pinched.tri ≫ glueEdge.old _ 0 ≫ glueEdge.old _ 1

/-- The right edge. -/
noncomputable abbrev right : (Δ[1] : SSet.{0}) ⟶ Mixed := glueEdge.edge _ 1

/-- **The mixed shape is weakly contractible.** -/
theorem weaklyContractible : WeaklyContractible Mixed :=
  glueEdge.weaklyContractible _ _ (glueEdge.weaklyContractible _ _ Pinched.weaklyContractible)

/-- The simplices classified by a map out of the mixed shape, with their vertex incidences. -/
@[ext]
structure Simplices (Z : SSet.{0}) where
  /-- The left edge. -/
  α : Z _⦋1⦌
  /-- The triangle. -/
  σ : Z _⦋2⦌
  /-- The right edge. -/
  δ : Z _⦋1⦌
  /-- The target of the left edge is the vertex `0` of the triangle. -/
  tgt_α : Z.δ 0 α = Z.δ 1 (Z.δ 2 σ)
  /-- The face `d₀` of the triangle is degenerate at the source of the right edge. -/
  pinch : Z.δ 0 σ = Z.σ 0 (Z.δ 1 δ)

variable {Z : SSet.{0}}

/-- The map out of the mixed shape classifying the given simplices. -/
noncomputable def desc (D : Simplices Z) : Mixed ⟶ Z :=
  glueEdge.desc
    (glueEdge.desc (Pinched.desc D.σ (Z.δ 1 D.δ) D.pinch) D.α
      (by rw [Pinched.src_comp, Pinched.tri_desc, D.tgt_α]))
    D.δ (by rw [Category.assoc, glueEdge.old_desc, Pinched.tgt_desc])

@[simp]
lemma left_desc (D : Simplices Z) : SSet.yonedaEquiv (left ≫ desc D) = D.α := by
  rw [Category.assoc, desc, glueEdge.old_desc, glueEdge.edge_desc]

@[simp]
lemma tri_desc (D : Simplices Z) : SSet.yonedaEquiv (tri ≫ desc D) = D.σ := by
  rw [Category.assoc, Category.assoc, desc, glueEdge.old_desc, glueEdge.old_desc,
    Pinched.tri_desc]

@[simp]
lemma right_desc (D : Simplices Z) : SSet.yonedaEquiv (right ≫ desc D) = D.δ := by
  rw [desc, glueEdge.edge_desc]

lemma hom_ext {f g : Mixed ⟶ Z}
    (hα : SSet.yonedaEquiv (left ≫ f) = SSet.yonedaEquiv (left ≫ g))
    (hσ : SSet.yonedaEquiv (tri ≫ f) = SSet.yonedaEquiv (tri ≫ g))
    (hδ : SSet.yonedaEquiv (right ≫ f) = SSet.yonedaEquiv (right ≫ g)) : f = g := by
  refine glueEdge.hom_ext (glueEdge.hom_ext ?_ ?_) hδ
  · apply Pinched.hom_ext
    simpa only [Category.assoc] using hσ
  · simpa only [Category.assoc] using hα

/-- The simplices classified by a map out of the mixed shape. -/
noncomputable def simplices (g : Mixed ⟶ Z) : Simplices Z where
  α := SSet.yonedaEquiv (left ≫ g)
  σ := SSet.yonedaEquiv (tri ≫ g)
  δ := SSet.yonedaEquiv (right ≫ g)
  tgt_α := by
    have h := glueEdge.incidence (glueEdge.old _ 1 ≫ g)
    rw [Pinched.src_comp] at h
    simp only [Category.assoc] at h ⊢
    exact h.symm
  pinch := by
    have h₁ := Pinched.incidence (glueEdge.old _ 0 ≫ glueEdge.old _ 1 ≫ g)
    have h₂ := glueEdge.incidence g
    simp only [Category.assoc] at h₁ h₂ ⊢
    rw [h₁, h₂]

/-- **Maps out of the mixed shape classify edge / `Path2` / edge data with their incidences.** -/
noncomputable def equiv (Z : SSet.{0}) : (Mixed ⟶ Z) ≃ Simplices Z where
  toFun := simplices
  invFun := desc
  left_inv g := hom_ext (by rw [left_desc]; rfl) (by rw [tri_desc]; rfl)
    (by rw [right_desc]; rfl)
  right_inv D := by
    ext
    · exact left_desc D
    · exact tri_desc D
    · exact right_desc D

end Mixed

/-! ### The spine of `Δ[4]` -/

/-- Two composable edges. -/
noncomputable abbrev Spine2 : SSet.{0} := glueEdge (stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) 1

/-- Three composable edges. -/
noncomputable abbrev Spine3 : SSet.{0} := glueEdge (stdSimplex.δ 0 ≫ glueEdge.edge _ 1 :
  (Δ[0] : SSet.{0}) ⟶ Spine2) 1

/-- **The `4`-edge spine** (of `Δ[4]`): four edges, each glued by its source to the target of the
previous one. Maps out of it are four composable paths. -/
noncomputable abbrev Spine : SSet.{0} := glueEdge (stdSimplex.δ 0 ≫ glueEdge.edge _ 1 :
  (Δ[0] : SSet.{0}) ⟶ Spine3) 1

namespace Spine

/-- The first edge. -/
noncomputable abbrev e₀ : (Δ[1] : SSet.{0}) ⟶ Spine :=
  glueEdge.old _ 1 ≫ glueEdge.old _ 1 ≫ glueEdge.old _ 1
/-- The second edge. -/
noncomputable abbrev e₁ : (Δ[1] : SSet.{0}) ⟶ Spine :=
  glueEdge.edge _ 1 ≫ glueEdge.old _ 1 ≫ glueEdge.old _ 1
/-- The third edge. -/
noncomputable abbrev e₂ : (Δ[1] : SSet.{0}) ⟶ Spine := glueEdge.edge _ 1 ≫ glueEdge.old _ 1
/-- The fourth edge. -/
noncomputable abbrev e₃ : (Δ[1] : SSet.{0}) ⟶ Spine := glueEdge.edge _ 1

/-- **The spine is weakly contractible.** -/
theorem weaklyContractible : WeaklyContractible Spine :=
  glueEdge.weaklyContractible _ _ (glueEdge.weaklyContractible _ _
    (glueEdge.weaklyContractible _ _ (weaklyContractible_stdSimplex 1)))

/-- Four composable edges. -/
@[ext]
structure Simplices (Z : SSet.{0}) where
  /-- The first edge. -/
  p : Z _⦋1⦌
  /-- The second edge. -/
  q : Z _⦋1⦌
  /-- The third edge. -/
  r : Z _⦋1⦌
  /-- The fourth edge. -/
  s : Z _⦋1⦌
  /-- `p` and `q` are composable. -/
  pq : Z.δ 0 p = Z.δ 1 q
  /-- `q` and `r` are composable. -/
  qr : Z.δ 0 q = Z.δ 1 r
  /-- `r` and `s` are composable. -/
  rs : Z.δ 0 r = Z.δ 1 s

variable {Z : SSet.{0}}

/-- The map out of the spine classifying four composable edges. -/
noncomputable def desc (D : Simplices Z) : Spine ⟶ Z :=
  glueEdge.desc
    (glueEdge.desc
      (glueEdge.desc (SSet.yonedaEquiv.symm D.p) D.q
        (by rw [yoneda_δ_comp, Equiv.apply_symm_apply, D.pq]))
      D.r (by rw [Category.assoc, yoneda_δ_comp, glueEdge.edge_desc, D.qr]))
    D.s (by rw [Category.assoc, yoneda_δ_comp, glueEdge.edge_desc, D.rs])

@[simp] lemma e₀_desc (D : Simplices Z) : SSet.yonedaEquiv (e₀ ≫ desc D) = D.p := by
  simp [desc]
@[simp] lemma e₁_desc (D : Simplices Z) : SSet.yonedaEquiv (e₁ ≫ desc D) = D.q := by
  simp [desc]
@[simp] lemma e₂_desc (D : Simplices Z) : SSet.yonedaEquiv (e₂ ≫ desc D) = D.r := by
  simp [desc]
@[simp] lemma e₃_desc (D : Simplices Z) : SSet.yonedaEquiv (e₃ ≫ desc D) = D.s := by
  simp [desc]

lemma hom_ext {f g : Spine ⟶ Z}
    (h₀ : SSet.yonedaEquiv (e₀ ≫ f) = SSet.yonedaEquiv (e₀ ≫ g))
    (h₁ : SSet.yonedaEquiv (e₁ ≫ f) = SSet.yonedaEquiv (e₁ ≫ g))
    (h₂ : SSet.yonedaEquiv (e₂ ≫ f) = SSet.yonedaEquiv (e₂ ≫ g))
    (h₃ : SSet.yonedaEquiv (e₃ ≫ f) = SSet.yonedaEquiv (e₃ ≫ g)) : f = g := by
  refine glueEdge.hom_ext (glueEdge.hom_ext (glueEdge.hom_ext ?_ ?_) ?_) h₃
  · simpa only [Category.assoc] using SSet.yonedaEquiv.injective h₀
  · simpa only [Category.assoc] using h₁
  · simpa only [Category.assoc] using h₂

/-- The four composable edges classified by a map out of the spine. -/
noncomputable def simplices (g : Spine ⟶ Z) : Simplices Z where
  p := SSet.yonedaEquiv (e₀ ≫ g)
  q := SSet.yonedaEquiv (e₁ ≫ g)
  r := SSet.yonedaEquiv (e₂ ≫ g)
  s := SSet.yonedaEquiv (e₃ ≫ g)
  pq := by
    have h := glueEdge.incidence (glueEdge.old _ 1 ≫ glueEdge.old _ 1 ≫ g)
    simp only [Category.assoc, yoneda_δ_comp] at h ⊢
    exact h
  qr := by
    have h := glueEdge.incidence (glueEdge.old _ 1 ≫ g)
    simp only [Category.assoc, yoneda_δ_comp] at h ⊢
    exact h
  rs := by
    have h := glueEdge.incidence g
    simp only [Category.assoc, yoneda_δ_comp] at h ⊢
    exact h

/-- **Maps out of the spine classify four composable edges.** -/
noncomputable def equiv (Z : SSet.{0}) : (Spine ⟶ Z) ≃ Simplices Z where
  toFun := simplices
  invFun := desc
  left_inv g := hom_ext (by rw [e₀_desc]; rfl) (by rw [e₁_desc]; rfl) (by rw [e₂_desc]; rfl)
    (by rw [e₃_desc]; rfl)
  right_inv D := by
    ext
    · exact e₀_desc D
    · exact e₁_desc D
    · exact e₂_desc D
    · exact e₃_desc D

/-- The map from the spine to `Δ[4]` sending its edges to `{0,1}, {1,2}, {2,3}, {3,4}`. It is a
monomorphism (`Spine.toStdSimplex_mono`, in `SpineMono.lean`); its image is not compared here with
Mathlib's spine-type subcomplexes. -/
noncomputable def toStdSimplex : Spine ⟶ (Δ[4] : SSet.{0}) :=
  desc
    { p := stdSimplex.edge 4 0 1 (by decide)
      q := stdSimplex.edge 4 1 2 (by decide)
      r := stdSimplex.edge 4 2 3 (by decide)
      s := stdSimplex.edge 4 3 4 (by decide)
      pq := by decide
      qr := by decide
      rs := by decide }

end Spine

end Shape

/-! ### Gluing prescribed native triangles into a boundary `∂Δ[3] ⟶ U K` -/

open HigherLambdaModel.Lambda

namespace ChosenKan

variable (K : ChosenKan.{0})

lemma δ_yoneda_eq (i i' : Fin 3) {s s' : K.X _⦋2⦌}
    (h : K.toNKan.face 1 i s = K.toNKan.face 1 i' s') :
    stdSimplex.δ i ≫ yonedaEquiv.symm s = stdSimplex.δ i' ≫ yonedaEquiv.symm s' := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
  change K.nface 1 i s = K.nface 1 i' s' at h
  rw [K.nface_eq (by omega), K.nface_eq (by omega)] at h
  exact congrArg _ h

section TetBoundary

variable {a b c d : K.toNKan.Obj}
  {p01 : K.toNKan.PathSpace a b} {p02 : K.toNKan.PathSpace a c} {p03 : K.toNKan.PathSpace a d}
  {p12 : K.toNKan.PathSpace b c} {p13 : K.toNKan.PathSpace b d} {p23 : K.toNKan.PathSpace c d}
  (τ0 : K.toNKan.Triangle p12 p13 p23) (τ1 : K.toNKan.Triangle p02 p03 p23)
  (τ2 : K.toNKan.Triangle p01 p03 p13) (τ3 : K.toNKan.Triangle p01 p02 p12)

/-- The four prescribed triangles, as maps `Δ[2] ⟶ U K`, indexed by the face they occupy. -/
noncomputable def tetFaces : Fin 4 → ((Δ[2] : SSet.{0}) ⟶ K.X) :=
  ![yonedaEquiv.symm τ0.simplex, yonedaEquiv.symm τ1.simplex, yonedaEquiv.symm τ2.simplex,
    yonedaEquiv.symm τ3.simplex]

lemma tetFaces_isCompatible : boundary.IsCompatible (K.tetFaces τ0 τ1 τ2 τ3) := by
  rw [boundary.isCompatible_iff]
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp at hjk
  · exact K.δ_yoneda_eq 0 0 (τ0.face0.trans τ1.face0.symm)
  · exact K.δ_yoneda_eq 1 0 (τ0.face1.trans τ2.face0.symm)
  · exact K.δ_yoneda_eq 2 0 (τ0.face2.trans τ3.face0.symm)
  · exact K.δ_yoneda_eq 1 1 (τ1.face1.trans τ2.face1.symm)
  · exact K.δ_yoneda_eq 2 1 (τ1.face2.trans τ3.face1.symm)
  · exact K.δ_yoneda_eq 2 2 (τ2.face2.trans τ3.face2.symm)

/-- **The glued prescribed boundary.** The map `∂Δ[3] ⟶ U K` whose faces, in the order
`d₀, d₁, d₂, d₃`, are the prescribed triangles `τ0, τ1, τ2, τ3`. -/
noncomputable def tetBoundary : (∂Δ[3] : SSet.{0}) ⟶ K.X :=
  (K.tetFaces_isCompatible τ0 τ1 τ2 τ3).desc

@[simp]
lemma ι_tetBoundary (j : Fin 4) :
    SSet.boundary.ι j ≫ K.tetBoundary τ0 τ1 τ2 τ3 = K.tetFaces τ0 τ1 τ2 τ3 j :=
  boundary.IsCompatible.ι_desc _ j

lemma face_eq_iff_δ_comp (i : ℕ) (hi : i < 4) (s : K.X _⦋3⦌) (t : K.X _⦋2⦌) :
    K.toNKan.face 2 i s = t ↔
      stdSimplex.δ ⟨i, hi⟩ ≫ SSet.yonedaEquiv.symm s = SSet.yonedaEquiv.symm t := by
  change K.nface 2 i s = t ↔ _
  rw [K.nface_eq (by omega), stdSimplex.δ_comp_yonedaEquiv_symm]
  exact ⟨fun h => by rw [← h], fun h => yonedaEquiv.symm.injective h⟩

/-- **Prescribed faces versus the glued boundary.** A `3`-simplex has the four prescribed
triangles as its faces `d₀, d₁, d₂, d₃` iff its boundary is the glued boundary. -/
lemma boundary_eq_tetBoundary_iff (s : K.X _⦋3⦌) :
    ∂Δ[3].ι ≫ yonedaEquiv.symm s = K.tetBoundary τ0 τ1 τ2 τ3 ↔
      K.toNKan.face 2 0 s = τ0.simplex ∧ K.toNKan.face 2 1 s = τ1.simplex ∧
        K.toNKan.face 2 2 s = τ2.simplex ∧ K.toNKan.face 2 3 s = τ3.simplex := by
  rw [K.face_eq_iff_δ_comp 0 (by omega), K.face_eq_iff_δ_comp 1 (by omega),
    K.face_eq_iff_δ_comp 2 (by omega), K.face_eq_iff_δ_comp 3 (by omega)]
  constructor
  · intro h
    have h' := fun j => congrArg (fun g => SSet.boundary.ι j ≫ g) h
    simp only [SSet.boundary.ι_ι_assoc, ι_tetBoundary] at h'
    exact ⟨h' 0, h' 1, h' 2, h' 3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext j : 1
    rw [SSet.boundary.ι_ι_assoc, ι_tetBoundary]
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- A `3`-simplex whose boundary is the glued boundary is a tetrahedron with the prescribed faces. -/
def tetOfBoundary (s : K.X _⦋3⦌)
    (h : ∂Δ[3].ι ≫ yonedaEquiv.symm s = K.tetBoundary τ0 τ1 τ2 τ3) :
    K.toNKan.Tetrahedron τ0 τ1 τ2 τ3 where
  simplex := s
  face0 := ((K.boundary_eq_tetBoundary_iff τ0 τ1 τ2 τ3 s).1 h).1
  face1 := ((K.boundary_eq_tetBoundary_iff τ0 τ1 τ2 τ3 s).1 h).2.1
  face2 := ((K.boundary_eq_tetBoundary_iff τ0 τ1 τ2 τ3 s).1 h).2.2.1
  face3 := ((K.boundary_eq_tetBoundary_iff τ0 τ1 τ2 τ3 s).1 h).2.2.2

lemma tetrahedron_boundary (T : K.toNKan.Tetrahedron τ0 τ1 τ2 τ3) :
    ∂Δ[3].ι ≫ yonedaEquiv.symm T.simplex = K.tetBoundary τ0 τ1 τ2 τ3 :=
  (K.boundary_eq_tetBoundary_iff τ0 τ1 τ2 τ3 _).2 ⟨T.face0, T.face1, T.face2, T.face3⟩

/-- **A single prescribed tetrahedron exists iff the glued boundary extends to `Δ[3]`.** -/
theorem nonempty_tetrahedron_iff :
    Nonempty (K.toNKan.Tetrahedron τ0 τ1 τ2 τ3) ↔
      ∃ t : (Δ[3] : SSet.{0}) ⟶ K.X, ∂Δ[3].ι ≫ t = K.tetBoundary τ0 τ1 τ2 τ3 := by
  constructor
  · rintro ⟨T⟩
    exact ⟨_, K.tetrahedron_boundary τ0 τ1 τ2 τ3 T⟩
  · rintro ⟨t, ht⟩
    rw [← yonedaEquiv.symm_apply_apply t] at ht
    exact ⟨K.tetOfBoundary τ0 τ1 τ2 τ3 _ ht⟩

/-- Pushing a glued boundary along a strict map: if the images of the triangles are the
triangles `τ'`, the image of the glued boundary is the glued boundary of the `τ'`. -/
lemma tetBoundary_comp {L : ChosenKan.{0}} (f : K ⟶ L) {a' b' c' d' : L.toNKan.Obj}
    {p01' : L.toNKan.PathSpace a' b'} {p02' : L.toNKan.PathSpace a' c'}
    {p03' : L.toNKan.PathSpace a' d'} {p12' : L.toNKan.PathSpace b' c'}
    {p13' : L.toNKan.PathSpace b' d'} {p23' : L.toNKan.PathSpace c' d'}
    (τ0' : L.toNKan.Triangle p12' p13' p23') (τ1' : L.toNKan.Triangle p02' p03' p23')
    (τ2' : L.toNKan.Triangle p01' p03' p13') (τ3' : L.toNKan.Triangle p01' p02' p12')
    (h0 : f.hom.app _ τ0.simplex = τ0'.simplex) (h1 : f.hom.app _ τ1.simplex = τ1'.simplex)
    (h2 : f.hom.app _ τ2.simplex = τ2'.simplex) (h3 : f.hom.app _ τ3.simplex = τ3'.simplex) :
    K.tetBoundary τ0 τ1 τ2 τ3 ≫ f.hom = L.tetBoundary τ0' τ1' τ2' τ3' := by
  ext j : 1
  rw [← Category.assoc, ι_tetBoundary, ι_tetBoundary]
  fin_cases j
  · exact (yonedaEquiv_symm_comp _ _).trans (congrArg _ h0)
  · exact (yonedaEquiv_symm_comp _ _).trans (congrArg _ h1)
  · exact (yonedaEquiv_symm_comp _ _).trans (congrArg _ h2)
  · exact (yonedaEquiv_symm_comp _ _).trans (congrArg _ h3)

end TetBoundary

/-! ### Native data classified by the shapes -/

/-- Native mixed-whiskering data in `K`: a path `α`, a `2`-cell `η : β ⇒ γ` and a path `δ`. -/
structure MixedData (K : ChosenKan.{0}) where
  {a b c d : K.toNKan.Obj}
  /-- The left path. -/
  α : K.toNKan.PathSpace a b
  {β γ : K.toNKan.PathSpace b c}
  /-- The `2`-cell. -/
  η : K.toNKan.Path2 β γ
  /-- The right path. -/
  δ : K.toNKan.PathSpace c d

/-- Native pentagon data in `K`: four composable paths. The boundary built from it in
`ShapeTetrahedra` is that of the pentagon *inner-right front* `3`-cell (`frontSeedFS2_native`),
not of the full pentagon witness. -/
structure PentagonData (K : ChosenKan.{0}) where
  {a b c d e : K.toNKan.Obj}
  /-- The first path. -/
  p : K.toNKan.PathSpace a b
  /-- The second path. -/
  q : K.toNKan.PathSpace b c
  /-- The third path. -/
  r : K.toNKan.PathSpace c d
  /-- The fourth path. -/
  s : K.toNKan.PathSpace d e

variable {K}

/-- Native mixed data are determined by their three simplices. -/
lemma MixedData.ext {D D' : MixedData K} (hα : D.α.simplex = D'.α.simplex)
    (hη : D.η.simplex = D'.η.simplex) (hδ : D.δ.simplex = D'.δ.simplex) : D = D' := by
  obtain ⟨α, η, δ⟩ := D
  obtain ⟨α', η', δ'⟩ := D'
  dsimp only at hα hη hδ
  obtain rfl : _ = _ := α.source.symm.trans ((congrArg _ hα).trans α'.source)
  obtain rfl : _ = _ := α.target.symm.trans ((congrArg _ hα).trans α'.target)
  obtain rfl : _ = _ := δ.source.symm.trans ((congrArg _ hδ).trans δ'.source)
  obtain rfl : _ = _ := δ.target.symm.trans ((congrArg _ hδ).trans δ'.target)
  obtain rfl := NKan.pathSpace_ext hα
  obtain rfl := NKan.pathSpace_ext hδ
  obtain rfl := NKan.pathSpace_ext (η.face2.symm.trans ((congrArg _ hη).trans η'.face2))
  obtain rfl := NKan.pathSpace_ext (η.face1.symm.trans ((congrArg _ hη).trans η'.face1))
  obtain rfl := NKan.path2_ext hη
  rfl

/-- Native pentagon data are determined by their four edges. -/
lemma PentagonData.ext {D D' : PentagonData K} (hp : D.p.simplex = D'.p.simplex)
    (hq : D.q.simplex = D'.q.simplex) (hr : D.r.simplex = D'.r.simplex)
    (hs : D.s.simplex = D'.s.simplex) : D = D' := by
  obtain ⟨p, q, r, s⟩ := D
  obtain ⟨p', q', r', s'⟩ := D'
  dsimp only at hp hq hr hs
  obtain rfl : _ = _ := p.source.symm.trans ((congrArg _ hp).trans p'.source)
  obtain rfl : _ = _ := p.target.symm.trans ((congrArg _ hp).trans p'.target)
  obtain rfl : _ = _ := r.source.symm.trans ((congrArg _ hr).trans r'.source)
  obtain rfl : _ = _ := s.source.symm.trans ((congrArg _ hs).trans s'.source)
  obtain rfl : _ = _ := s.target.symm.trans ((congrArg _ hs).trans s'.target)
  obtain rfl := NKan.pathSpace_ext hp
  obtain rfl := NKan.pathSpace_ext hq
  obtain rfl := NKan.pathSpace_ext hr
  obtain rfl := NKan.pathSpace_ext hs
  rfl

/-- The simplices of native mixed data. -/
noncomputable def MixedData.toSimplices (D : MixedData K) : Shape.Mixed.Simplices K.X where
  α := D.α.simplex
  σ := D.η.simplex
  δ := D.δ.simplex
  tgt_α := by
    change K.toNKan.face 0 0 _ = K.toNKan.face 0 1 (K.toNKan.face 1 2 _)
    rw [D.η.face2, D.α.target, D.β.source]
  pinch := by
    change K.toNKan.face 1 0 _ = K.toNKan.degen 0 0 (K.toNKan.face 0 1 _)
    rw [D.η.face0, D.δ.source]
    rfl

/-- Native mixed data from simplices with the mixed incidences. -/
noncomputable def MixedData.ofSimplices (S : Shape.Mixed.Simplices K.X) : MixedData K where
  a := K.toNKan.face 0 1 S.α
  b := K.toNKan.face 0 0 S.α
  c := K.toNKan.face 0 1 S.δ
  d := K.toNKan.face 0 0 S.δ
  α := ⟨S.α, rfl, rfl⟩
  β := ⟨K.toNKan.face 1 2 S.σ, S.tgt_α.symm, by
    have hp : K.toNKan.face 1 0 S.σ = K.toNKan.degen 0 0 (K.toNKan.face 0 1 S.δ) := S.pinch
    rw [K.toNKan.face_face 0 S.σ (i := 0) (j := 1) (by omega) (by omega), hp]
    exact K.toNKan.face_degen0_succ _⟩
  γ := ⟨K.toNKan.face 1 1 S.σ, by
    rw [← K.toNKan.face_face 0 S.σ (i := 1) (j := 1) (by omega) (by omega)]
    exact S.tgt_α.symm, by
    have hp : K.toNKan.face 1 0 S.σ = K.toNKan.degen 0 0 (K.toNKan.face 0 1 S.δ) := S.pinch
    rw [K.toNKan.face_face 0 S.σ (i := 0) (j := 0) (by omega) (by omega), hp]
    exact K.toNKan.face_degen0_eq _⟩
  η := ⟨S.σ, S.pinch, rfl, rfl⟩
  δ := ⟨S.δ, rfl, rfl⟩

/-- Native mixed data are the simplices with the mixed incidences. -/
noncomputable def MixedData.equivSimplices : MixedData K ≃ Shape.Mixed.Simplices K.X where
  toFun := MixedData.toSimplices
  invFun := MixedData.ofSimplices
  left_inv _ := MixedData.ext rfl rfl rfl
  right_inv _ := rfl

/-- The simplices of native pentagon data. -/
noncomputable def PentagonData.toSimplices (D : PentagonData K) : Shape.Spine.Simplices K.X where
  p := D.p.simplex
  q := D.q.simplex
  r := D.r.simplex
  s := D.s.simplex
  pq := by
    change K.toNKan.face 0 0 _ = K.toNKan.face 0 1 _
    rw [D.p.target, D.q.source]
  qr := by
    change K.toNKan.face 0 0 _ = K.toNKan.face 0 1 _
    rw [D.q.target, D.r.source]
  rs := by
    change K.toNKan.face 0 0 _ = K.toNKan.face 0 1 _
    rw [D.r.target, D.s.source]

/-- Native pentagon data from four composable edges. -/
noncomputable def PentagonData.ofSimplices (S : Shape.Spine.Simplices K.X) : PentagonData K where
  a := K.toNKan.face 0 1 S.p
  b := K.toNKan.face 0 0 S.p
  c := K.toNKan.face 0 0 S.q
  d := K.toNKan.face 0 0 S.r
  e := K.toNKan.face 0 0 S.s
  p := ⟨S.p, rfl, rfl⟩
  q := ⟨S.q, S.pq.symm, rfl⟩
  r := ⟨S.r, S.qr.symm, rfl⟩
  s := ⟨S.s, S.rs.symm, rfl⟩

/-- Native pentagon data are four composable edges. -/
noncomputable def PentagonData.equivSimplices : PentagonData K ≃ Shape.Spine.Simplices K.X where
  toFun := PentagonData.toSimplices
  invFun := PentagonData.ofSimplices
  left_inv _ := PentagonData.ext rfl rfl rfl rfl
  right_inv _ := rfl

variable (K)

/-- **The mixed shape represents native mixed data**: maps `Mixed ⟶ U K` are exactly the
native triples `(α, η, δ)` of `K`. -/
noncomputable def mixedEquiv : (Shape.Mixed ⟶ K.X) ≃ MixedData K :=
  (Shape.Mixed.equiv K.X).trans MixedData.equivSimplices.symm

/-- **The spine represents native pentagon data**: maps `Spine ⟶ U K` are exactly the native
quadruples of composable paths `(p, q, r, s)` of `K`. -/
noncomputable def spineEquiv : (Shape.Spine ⟶ K.X) ≃ PentagonData K :=
  (Shape.Spine.equiv K.X).trans PentagonData.equivSimplices.symm

variable {K}

@[simp] lemma mixedEquiv_α (x : Shape.Mixed ⟶ K.X) :
    (K.mixedEquiv x).α.simplex = SSet.yonedaEquiv (Shape.Mixed.left ≫ x) := rfl
@[simp] lemma mixedEquiv_η (x : Shape.Mixed ⟶ K.X) :
    (K.mixedEquiv x).η.simplex = SSet.yonedaEquiv (Shape.Mixed.tri ≫ x) := rfl
@[simp] lemma mixedEquiv_δ (x : Shape.Mixed ⟶ K.X) :
    (K.mixedEquiv x).δ.simplex = SSet.yonedaEquiv (Shape.Mixed.right ≫ x) := rfl

@[simp] lemma spineEquiv_p (x : Shape.Spine ⟶ K.X) :
    (K.spineEquiv x).p.simplex = SSet.yonedaEquiv (Shape.Spine.e₀ ≫ x) := rfl
@[simp] lemma spineEquiv_q (x : Shape.Spine ⟶ K.X) :
    (K.spineEquiv x).q.simplex = SSet.yonedaEquiv (Shape.Spine.e₁ ≫ x) := rfl
@[simp] lemma spineEquiv_r (x : Shape.Spine ⟶ K.X) :
    (K.spineEquiv x).r.simplex = SSet.yonedaEquiv (Shape.Spine.e₂ ≫ x) := rfl
@[simp] lemma spineEquiv_s (x : Shape.Spine ⟶ K.X) :
    (K.spineEquiv x).s.simplex = SSet.yonedaEquiv (Shape.Spine.e₃ ≫ x) := rfl

end ChosenKan

end NaturalCoherence
