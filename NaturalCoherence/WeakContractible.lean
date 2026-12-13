import NaturalCoherence.NaturalFillers
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Natural fillers from weak contractibility of the input shape

* `WeaklyContractible A`: for every Kan complex `Z`, precomposition with `A ⟶ Δ[0]` is a bijection
  `π₀ Fun(Δ[0], Z) ≃ π₀ Fun(A, Z)` (Kan-complex test for `A ⟶ Δ[0]` being a weak homotopy
  equivalence; Mathlib does not yet define weak equivalences of simplicial sets).
* `isContractibleKan_free`: weak contractibility of `A` makes `U F A ⟶ *` a trivial fibration.
  Only surjectivity at the single Kan complex `U F A` is used
  (`isContractibleKan_free_of_surjective`). The proof combines Mathlib's pushout-product results
  for anodyne extensions and Kan fibrations with path lifting of components
  (`exists_lift_of_π₀_eq`) and `π₀`-injectivity of trivial fibrations (`mapπ₀_injective_of_rlp`).
* The general natural-filler theorem: `fiber_isContractibleKan` (parameterized fiber),
  `fiber_extend`, `nonempty_naturalFillers_zero` and `exists_naturalFiller_of_weaklyContractible`
  (degree zero), `exists_naturalFillers_one` (uniqueness up to natural homotopy).
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra

open modelCategoryQuillen

universe u

namespace NaturalCoherence

/-! ### Maps out of `∂Δ[1]` -/

namespace BoundaryOne

lemma bicartSq : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
    (stdSimplex.face {(1 : Fin 2)}ᶜ) (stdSimplex.face {(0 : Fin 2)}ᶜ) ∂Δ[1] where
  sup_eq := by
    rw [boundary_eq_iSup]
    apply le_antisymm
    · exact sup_le (le_iSup (fun i : Fin 2 => stdSimplex.face {i}ᶜ) 1)
        (le_iSup (fun i : Fin 2 => stdSimplex.face {i}ᶜ) 0)
    · refine iSup_le fun i => ?_
      fin_cases i
      · exact le_sup_right
      · exact le_sup_left
  inf_eq := by
    rw [stdSimplex.face_inter_face]
    have : ({(1 : Fin 2)}ᶜ ⊓ {(0 : Fin 2)}ᶜ : Finset (Fin 2)) = ∅ := by decide
    rw [this, stdSimplex.face_empty]

lemma isPushout : IsPushout
    (Subcomplex.homOfLE bicartSq.{u}.le₁₂) (Subcomplex.homOfLE bicartSq.{u}.le₁₃)
    (Subcomplex.homOfLE bicartSq.{u}.le₂₄) (Subcomplex.homOfLE bicartSq.{u}.le₃₄) :=
  bicartSq.isPushout

lemma hom_ext_bot {X : SSet.{u}} (f g : ((⊥ : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X) :
    f = g := by
  ext _ ⟨x, hx⟩
  simp at hx

variable {X : SSet.{u}} (x₀ x₁ : X _⦋0⦌)

/-- The map `∂Δ[1] ⟶ X` with vertices `x₀` (at `0`) and `x₁` (at `1`). -/
noncomputable def desc : (∂Δ[1] : SSet.{u}) ⟶ X :=
  isPushout.desc ((stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv ≫ yonedaEquiv.symm x₀)
    ((stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv ≫ yonedaEquiv.symm x₁)
    (hom_ext_bot _ _)

@[reassoc (attr := simp)]
lemma ι_one_desc : boundary.ι (1 : Fin 2) ≫ desc x₀ x₁ = yonedaEquiv.symm x₀ := by
  have h := isPushout.inl_desc ((stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv ≫
    yonedaEquiv.symm x₀) ((stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv ≫
    yonedaEquiv.symm x₁) (hom_ext_bot _ _)
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso.{u} (1 : Fin 2)).inv, ← Category.assoc,
    boundary.faceSingletonComplIso_inv_ι]
  exact h

@[reassoc (attr := simp)]
lemma ι_zero_desc : boundary.ι (0 : Fin 2) ≫ desc x₀ x₁ = yonedaEquiv.symm x₁ := by
  have h := isPushout.inr_desc ((stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv ≫
    yonedaEquiv.symm x₀) ((stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv ≫
    yonedaEquiv.symm x₁) (hom_ext_bot _ _)
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso.{u} (0 : Fin 2)).inv, ← Category.assoc,
    boundary.faceSingletonComplIso_inv_ι]
  exact h

end BoundaryOne

/-! ### Lifting edges and connected components -/

section Lifting

lemma yonedaEquiv_symm_comp {X Y : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (f : X ⟶ Y) :
    yonedaEquiv.symm x ≫ f = yonedaEquiv.symm (f.app _ x) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- A map with the right lifting property against all monomorphisms lifts edges with both
endpoints prescribed. -/
lemma nonempty_edge_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {e₀ e₁ : E _⦋0⦌} (β : B.Edge (p.app _ e₀) (p.app _ e₁)) : Nonempty (E.Edge e₀ e₁) := by
  have sq : CommSq (BoundaryOne.desc e₀ e₁) ∂Δ[1].ι p (yonedaEquiv.symm β.edge) := ⟨by
    apply boundary.hom_ext
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, BoundaryOne.ι_zero_desc_assoc, boundary.ι_ι_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq, yonedaEquiv_symm_comp]
    · simp only [Fin.mk_one, Fin.isValue, BoundaryOne.ι_one_desc_assoc, boundary.ι_ι_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq, yonedaEquiv_symm_comp]⟩
  have := hp _ (inferInstance : Mono ∂Δ[1].ι)
  refine ⟨Edge.mk (yonedaEquiv sq.lift) ?_ ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← boundary.ι_ι,
      Category.assoc, sq.fac_left, BoundaryOne.ι_one_desc]
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← boundary.ι_ι,
      Category.assoc, sq.fac_left, BoundaryOne.ι_zero_desc]

/-- A Kan fibration lifts an edge starting at the image of a vertex. -/
lemma exists_edge_lift_src [Fibration p] {e₀ : E _⦋0⦌} {b₁ : B _⦋0⦌}
    (β : B.Edge (p.app _ e₀) b₁) : ∃ e₁, p.app _ e₁ = b₁ ∧ Nonempty (E.Edge e₀ e₁) := by
  have hf : horn.IsCompatible (i := (0 : Fin 2))
      (fun (_ : Fin 2) _ => (yonedaEquiv.symm e₀ : Δ[0] ⟶ E)) := trivial
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p (yonedaEquiv.symm β.edge) (fun j hj => by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq])
  refine ⟨E.δ 0 (yonedaEquiv φ), ?_, ⟨Edge.mk (yonedaEquiv φ) ?_ rfl⟩⟩
  · apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_comp, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, Category.assoc, hφp, stdSimplex.δ_comp_yonedaEquiv_symm,
      Edge.tgt_eq]
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hφ 1 (by decide)]

/-- A Kan fibration lifts an edge ending at the image of a vertex. -/
lemma exists_edge_lift_tgt [Fibration p] {e₁ : E _⦋0⦌} {b₀ : B _⦋0⦌}
    (β : B.Edge b₀ (p.app _ e₁)) : ∃ e₀, p.app _ e₀ = b₀ ∧ Nonempty (E.Edge e₀ e₁) := by
  have hf : horn.IsCompatible (i := (1 : Fin 2))
      (fun (_ : Fin 2) _ => (yonedaEquiv.symm e₁ : Δ[0] ⟶ E)) := trivial
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p (yonedaEquiv.symm β.edge) (fun j hj => by
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq])
  refine ⟨E.δ 1 (yonedaEquiv φ), ?_, ⟨Edge.mk (yonedaEquiv φ) rfl ?_⟩⟩
  · apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_comp, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, Category.assoc, hφp, stdSimplex.δ_comp_yonedaEquiv_symm,
      Edge.src_eq]
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hφ 0 (by decide)]

/-- The connected components of `E` met by the fiber of `p` over a vertex `b`. -/
def fiberComponents (b : B _⦋0⦌) : Set (π₀ E) :=
  {c | ∃ e, p.app _ e = b ∧ π₀.mk e = c}

lemma fiberComponents_eq_of_edge [Fibration p] {b₀ b₁ : B _⦋0⦌} (β : B.Edge b₀ b₁) :
    fiberComponents p b₀ = fiberComponents p b₁ := by
  ext c
  constructor
  · rintro ⟨e, rfl, rfl⟩
    obtain ⟨e₁, h₁, ⟨γ⟩⟩ := exists_edge_lift_src p β
    exact ⟨e₁, h₁, (π₀.sound γ).symm⟩
  · rintro ⟨e, rfl, rfl⟩
    obtain ⟨e₀, h₀, ⟨γ⟩⟩ := exists_edge_lift_tgt p β
    exact ⟨e₀, h₀, π₀.sound γ⟩

/-- Over a Kan fibration, the set of components met by a fiber only depends on the
component of the base point. -/
lemma fiberComponents_eq [Fibration p] {b₀ b₁ : B _⦋0⦌} (h : π₀.mk b₀ = π₀.mk b₁) :
    fiberComponents p b₀ = fiberComponents p b₁ := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y hxy => exact fiberComponents_eq_of_edge p hxy.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Path lifting for components.** Along a Kan fibration, a vertex of the base in the same
component as `p e` lifts to a vertex in the same component as `e`. -/
lemma exists_lift_of_π₀_eq [Fibration p] (e : E _⦋0⦌) {b : B _⦋0⦌}
    (h : π₀.mk b = π₀.mk (p.app _ e)) : ∃ e', p.app _ e' = b ∧ π₀.mk e' = π₀.mk e := by
  have : π₀.mk e ∈ fiberComponents p b := by
    rw [fiberComponents_eq p h]; exact ⟨e, rfl, rfl⟩
  exact this

lemma fibration_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : Fibration p := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]
  exact MorphismProperty.antitone_rlp J_le_monomorphisms _ hp

/-- A trivial fibration is injective on connected components. -/
lemma mapπ₀_injective_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    Function.Injective (mapπ₀ p) := by
  have := fibration_of_rlp p hp
  intro c c' h
  induction c using π₀.rec with | mk e =>
  induction c' using π₀.rec with | mk e' =>
  simp only [mapπ₀_mk] at h
  obtain ⟨e'', h'', he''⟩ := exists_lift_of_π₀_eq p e h.symm
  obtain ⟨γ⟩ := nonempty_edge_of_rlp p hp (e₀ := e'') (e₁ := e')
    (Edge.ofEq (Edge.id (p.app _ e')) h''.symm rfl)
  rw [← he'', π₀.sound γ]

end Lifting

/-! ### Vertices of mapping spaces -/

section Fun

/-- The vertex of the mapping space `Fun(B, Z) = (ihom B).obj Z` given by a map `B ⟶ Z`. -/
noncomputable def vtx {B Z : SSet.{u}} (f : B ⟶ Z) : ((ihom B).obj Z) _⦋0⦌ :=
  yonedaEquiv (curry (fst B Δ[0] ≫ f))

/-- The map `B ⟶ Z` represented by a vertex of `Fun(B, Z)`. -/
noncomputable def ev {B Z : SSet.{u}} (v : ((ihom B).obj Z) _⦋0⦌) : B ⟶ Z :=
  CartesianMonoidalCategory.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ uncurry (yonedaEquiv.symm v)

lemma lift_fst {B : SSet.{u}} :
    fst B Δ[0] ≫ CartesianMonoidalCategory.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

@[simp]
lemma ev_vtx {B Z : SSet.{u}} (f : B ⟶ Z) : ev (vtx f) = f := by
  simp [ev, vtx]

@[simp]
lemma vtx_ev {B Z : SSet.{u}} (v : ((ihom B).obj Z) _⦋0⦌) : vtx (ev v) = v := by
  apply yonedaEquiv.symm.injective
  rw [vtx, Equiv.symm_apply_apply, ev, ← Category.assoc, lift_fst, Category.id_comp,
    curry_uncurry]

/-- `Fun(B, Z)` has the vertices `B ⟶ Z`. -/
noncomputable def vtxEquiv (B Z : SSet.{u}) : (B ⟶ Z) ≃ ((ihom B).obj Z) _⦋0⦌ where
  toFun := vtx
  invFun := ev
  left_inv := ev_vtx
  right_inv := vtx_ev

@[simp]
lemma pre_app_vtx {B B' Z : SSet.{u}} (g : B' ⟶ B) (f : B ⟶ Z) :
    ((MonoidalClosed.pre g).app Z).app _ (vtx f) = vtx (g ≫ f) := by
  rw [vtx, ← yonedaEquiv_comp, curry_pre_app, vtx, whiskerRight_fst_assoc]

@[simp]
lemma ihom_map_vtx {B Z Z' : SSet.{u}} (g : Z ⟶ Z') (f : B ⟶ Z) :
    ((ihom B).map g).app _ (vtx f) = vtx (f ≫ g) := by
  rw [vtx, ← yonedaEquiv_comp, ← curry_natural_right, vtx, Category.assoc]

lemma pre_app_app_comp {B₁ B₂ B₃ Z : SSet.{u}} (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃)
    (v : ((ihom B₃).obj Z) _⦋0⦌) :
    ((MonoidalClosed.pre (f ≫ g)).app Z).app _ v =
      ((MonoidalClosed.pre f).app Z).app _ (((MonoidalClosed.pre g).app Z).app _ v) := by
  rw [← vtx_ev v]
  simp only [pre_app_vtx, Category.assoc]

/-- Restriction along an anodyne monomorphism, into a Kan complex, is a trivial fibration. -/
lemma pre_app_rlp_of_anodyne {A B Z : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : anodyneExtensions i) [KanComplex Z] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Z) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i ∂Δ[m].ι
  have key := (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i (terminal.from Z)
      terminalIsTerminal)).1
  apply key
  have hZ : Fibration (terminal.from Z) := by
    change IsFibrant Z
    infer_instance
  exact anodyneExtensions_pushoutObjObjι' sq₁₂ hi _
    ((HomotopicalAlgebra.fibration_iff _).1 hZ)

lemma ev_pre_app {B B' Z : SSet.{u}} (g : B' ⟶ B) (v : ((ihom B).obj Z) _⦋0⦌) :
    ev (((MonoidalClosed.pre g).app Z).app _ v) = g ≫ ev v := by
  rw [← vtx_ev v, pre_app_vtx, ev_vtx, ev_vtx]

end Fun

/-! ### Weak contractibility -/

/-- The terminal map to `Δ[0]`. -/
noncomputable abbrev toPt (B : SSet.{u}) : B ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from B

/-- A simplicial set `A` is **weakly contractible** when `A ⟶ Δ[0]` is a weak homotopy
equivalence in the Kan-complex test sense: for every Kan complex `Z`, precomposition with
`A ⟶ Δ[0]` induces a bijection `π₀ Fun(Δ[0], Z) ≃ π₀ Fun(A, Z)` on connected components of
mapping spaces.  (Mathlib, at the pinned revision, does not yet define weak equivalences of
simplicial sets; this is the standard characterization of weak homotopy equivalences by
homotopy classes of maps into Kan complexes, stated with Mathlib's `π₀` and internal hom.)
The comparison with the homotopy-group form of weak contractibility is
`weaklyContractible_iff_isWeakEquivToPoint` in `NaturalCoherence.FixedDim`. -/
def WeaklyContractible (A : SSet.{u}) : Prop :=
  ∀ (Z : SSet.{u}) [KanComplex Z],
    Function.Bijective (mapπ₀ ((MonoidalClosed.pre (toPt A)).app Z))

variable {A : SSet.{u}}

instance kanComplex_free (A : SSet.{u}) : KanComplex (free A).X := ChosenKan.kanComplex (free A)

/-- **The bridge.** Only the surjectivity half of weak contractibility, tested against the single
Kan complex `U F A`, is needed: then `U F A ⟶ *` has the right lifting property against all
monomorphisms. -/
theorem isContractibleKan_free_of_surjective
    (h : Function.Surjective (mapπ₀ ((MonoidalClosed.pre (toPt A)).app (free A).X))) :
    IsContractibleKan (free A).X := by
  set R := (free A).X
  obtain ⟨c, hc⟩ := h (π₀.mk (vtx (unit A)))
  induction c using π₀.rec with | mk c₀ =>
  rw [mapπ₀_mk] at hc
  -- the constant endomorphism at the vertex `c₀`
  set constR := ((MonoidalClosed.pre (toPt R)).app R).app _ c₀ with hconstR
  have hρ : mapπ₀ ((MonoidalClosed.pre (unit A)).app R) (π₀.mk constR) =
      mapπ₀ ((MonoidalClosed.pre (unit A)).app R) (π₀.mk (vtx (𝟙 R))) := by
    simp only [mapπ₀_mk, pre_app_vtx, hconstR, ← pre_app_app_comp]
    rw [show unit A ≫ toPt R = toPt A from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact hc
  -- restriction along the anodyne unit is a trivial fibration, hence injective on `π₀`:
  -- the identity of `U F A` is connected to a constant map in `Fun(U F A, U F A)`.
  have hid := mapπ₀_injective_of_rlp _
    (pre_app_rlp_of_anodyne (unit A) (unit_anodyne A)) hρ
  unfold IsContractibleKan
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {b t} sq => ?_⟩
  have hb := congrArg (mapπ₀ ((MonoidalClosed.pre b).app R)) hid
  simp only [mapπ₀_mk, pre_app_vtx, Category.comp_id, hconstR, ← pre_app_app_comp] at hb
  rw [show b ≫ toPt R = ∂Δ[n].ι ≫ toPt Δ[n] from stdSimplex.isTerminalObj₀.hom_ext _ _,
    pre_app_app_comp] at hb
  -- restriction `Fun(Δ[n], R) ⟶ Fun(∂Δ[n], R)` is a Kan fibration: lift the component.
  obtain ⟨v, hv, -⟩ := exists_lift_of_π₀_eq ((MonoidalClosed.pre ∂Δ[n].ι).app R)
    (((MonoidalClosed.pre (toPt Δ[n])).app R).app _ c₀) hb.symm
  have hfac : ∂Δ[n].ι ≫ ev v = b := by
    rw [← ev_pre_app, hv, ev_vtx]
  exact ⟨⟨{ l := ev v, fac_left := hfac, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- **Weak contractibility of `A` makes `U F A` a contractible Kan complex.** -/
theorem isContractibleKan_free (hA : WeaklyContractible A) : IsContractibleKan (free A).X :=
  isContractibleKan_free_of_surjective (hA _).2

/-! ### The general natural-filler theorem -/

variable {n : ℕ}

lemma fiberHomEquiv_comp (b : UniformBoundary A n) {m m' : ℕ} (θ : Δ[m'] ⟶ Δ[m])
    (g : Δ[m] ⟶ fiber b) :
    fiberHomEquiv b m' (θ ≫ g) = (fiberHomEquiv b m g).map θ := by
  apply Subtype.ext
  change uncurry ((θ ≫ g) ≫ pullback.fst _ _) = (Δ[n] ◁ θ) ≫ uncurry (g ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]

/-- **General natural-filler theorem (parameterized fiber form).** If `A` is weakly
contractible, then for every uniform boundary `b` of every dimension `n`, the simplicial set
`fiber b` of natural fillers (whose `m`-simplices are the `m`-parameter families of strictly
natural fillers of `b`, by `fiberSimplexEquiv` and `naturalFillersEquiv`) has the right lifting
property against all monomorphisms: it is a contractible Kan complex. -/
theorem fiber_isContractibleKan (hA : WeaklyContractible A) (b : UniformBoundary A n) :
    IsContractibleKan (fiber b) :=
  fiber_contractible b (isContractibleKan_free hA)

/-- **Exact parameterized statement.** Every `∂Δ[m]`-family of natural fillers of `b` extends to a
`Δ[m]`-family, for every `m`. -/
theorem fiber_extend (hA : WeaklyContractible A) (b : UniformBoundary A n) {m : ℕ}
    (σ : (∂Δ[m] : SSet.{u}) ⟶ fiber b) : ∃ τ : Δ[m] ⟶ fiber b, ∂Δ[m].ι ≫ τ = σ := by
  have sq : CommSq σ ∂Δ[m].ι (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have := fiber_isContractibleKan hA b _ (inferInstance : Mono ∂Δ[m].ι)
  exact ⟨sq.lift, sq.fac_left⟩

/-- **Existence at degree zero.** If `A` is weakly contractible, every uniform boundary has a
natural filler, as a `0`-simplex of natural fillers. -/
theorem nonempty_naturalFillers_zero (hA : WeaklyContractible A) (b : UniformBoundary A n) :
    Nonempty (NaturalFillers b 0) := by
  obtain ⟨g⟩ := (fiber_isContractibleKan hA b).nonempty
  exact ⟨(naturalFillersEquiv b 0).symm (fiberHomEquiv b 0 g)⟩

/-- **Existence of a strictly natural filler** from weak contractibility of the input shape:
a natural operation `ω` with `∂ω(K, x) = b(K, x)` for every chosen Kan complex `K` and input
`x : A ⟶ U K`. -/
theorem exists_naturalFiller_of_weaklyContractible (hA : WeaklyContractible A)
    (b : UniformBoundary A n) :
    ∃ ω : NatOp A (Δ[n] : SSet.{u}), ∀ (K : ChosenKan.{u}) (x : A ⟶ K.X),
      ∂Δ[n].ι ≫ ω.op K x = b.eval K x :=
  exists_naturalFiller b (isContractibleKan_free hA)

/-- **Uniqueness up to natural homotopy.** If `A` is weakly contractible, any two natural fillers
of `b` are the two ends of a `1`-simplex of natural fillers. -/
theorem exists_naturalFillers_one (hA : WeaklyContractible A) (b : UniformBoundary A n)
    (F₀ F₁ : NaturalFillers b 0) :
    ∃ H : NaturalFillers b 1,
      H.map (stdSimplex.δ 1) = F₀ ∧ H.map (stdSimplex.δ 0) = F₁ := by
  set g₀ := (fiberHomEquiv b 0).symm (naturalFillersEquiv b 0 F₀)
  set g₁ := (fiberHomEquiv b 0).symm (naturalFillersEquiv b 0 F₁)
  obtain ⟨τ, hτ⟩ := fiber_extend hA b (BoundaryOne.desc (yonedaEquiv g₀) (yonedaEquiv g₁))
  refine ⟨(naturalFillersEquiv b 1).symm (fiberHomEquiv b 1 τ), ?_, ?_⟩
  · apply (naturalFillersEquiv b 0).injective
    rw [naturalFillersEquiv_map, Equiv.apply_symm_apply, ← fiberHomEquiv_comp, ← boundary.ι_ι,
      Category.assoc, hτ, BoundaryOne.ι_one_desc, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · apply (naturalFillersEquiv b 0).injective
    rw [naturalFillersEquiv_map, Equiv.apply_symm_apply, ← fiberHomEquiv_comp, ← boundary.ι_ι,
      Category.assoc, hτ, BoundaryOne.ι_zero_desc, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end NaturalCoherence
