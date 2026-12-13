import NaturalCoherence.RepresentingShapes

/-!
# The spine of `Δ[4]` embeds in `Δ[4]`

`Shape.Spine` (four composable edges, an iterated `glueEdge` pushout) maps to `Δ[4]` by
`Spine.toStdSimplex`, sending its edges to `{0,1}, {1,2}, {2,3}, {3,4}`. Here:

* `glueEdge.desc_mono`: a map out of `glueEdge v 1` is a monomorphism if its restriction `f` to
  the old part is, and there is `r : Z ⟶ Δ[1]` retracting the new edge (`e ≫ r = 𝟙`) and
  collapsing the old part to the vertex `0` (`f ≫ r` constant). The proof checks degreewise that
  the gluing square is a pullback and applies Mathlib's adhesive lemma
  `IsPushout.desc_mono_of_isPullback`.
* `Spine.retr k : Δ[4] ⟶ Δ[1]` (collapse `{0, …, k}` to `0` and the rest to `1`).
* **`Spine.toStdSimplex_mono`**: `Spine.toStdSimplex` is a monomorphism, so the shape `Spine`
  is isomorphic to its image, a subcomplex of `Δ[4]` (`Spine.isoRange`).

Not done: identifying that image with Mathlib's spine-type subcomplexes (e.g. as the union of the
four edge faces `stdSimplex.face {i, i+1}`).
-/

open CategoryTheory Limits Simplicial SSet Opposite

namespace NaturalCoherence

namespace Shape

namespace glueEdge

variable {X Z : SSet.{0}} {v : (Δ[0] : SSet.{0}) ⟶ X}

/-- **Gluing an edge preserves monomorphisms**, given a retraction onto `Δ[1]` that separates the
new edge from the old part. -/
theorem desc_mono (f : X ⟶ Z) [Mono f] (e : Z _⦋1⦌)
    (h : SSet.yonedaEquiv (v ≫ f) = Z.δ 1 e) (r : Z ⟶ Δ[1])
    (hr : SSet.yonedaEquiv.symm e ≫ r = 𝟙 _) (hf : f ≫ r = toPt X ≫ stdSimplex.δ 1) :
    Mono (desc f e h) := by
  have hpo := IsPushout.of_hasPushout v (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
  have hw : v ≫ f = stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [h, yoneda_δ_comp, Equiv.apply_symm_apply]
  have : IsSplitMono (SSet.yonedaEquiv.symm e) := IsSplitMono.mk' ⟨r, hr⟩
  have hpb : IsPullback v (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) f
      (SSet.yonedaEquiv.symm e) :=
    { w := hw
      isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun ⟨⟨n⟩⟩ ↦ by
      refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
      dsimp
      rw [Types.isPullback_iff]
      refine ⟨congr($(hw).app _), fun x₁ y₁ ⟨_, h₂⟩ ↦
        injective_of_mono ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app _) h₂,
        fun x₂ x₃ hx ↦ ?_⟩
      let z := (toPt X).app (op ⦋n⦌) x₂
      have hx₃ : x₃ = (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app _ z := by
        have e₁ := congr($(hr).app (op ⦋n⦌) x₃)
        have e₂ := congr($(hf).app (op ⦋n⦌) x₂)
        simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
          ConcreteCategory.id_apply] at e₁ e₂
        rw [← e₁, ← hx, e₂]
      refine ⟨z, injective_of_mono (f.app (op ⦋n⦌)) ?_, hx₃.symm⟩
      have e₃ := congr($(hw).app (op ⦋n⦌) z)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e₃
      rw [e₃, ← hx₃, hx])⟩ }
  have : desc f e h = hpo.desc f (SSet.yonedaEquiv.symm e) hw := by
    apply hpo.hom_ext
    · rw [hpo.inl_desc]; exact pushout.inl_desc _ _ _
    · rw [hpo.inr_desc]; exact pushout.inr_desc _ _ _
  rw [this]
  exact hpo.desc_mono_of_isPullback hpb

/-- The collapsing condition passes to a glued edge. -/
lemma desc_comp_eq (f : X ⟶ Z) (e : Z _⦋1⦌) (h : SSet.yonedaEquiv (v ≫ f) = Z.δ 1 e)
    (r : Z ⟶ Δ[1]) (hf : f ≫ r = toPt X ≫ stdSimplex.δ 1)
    (he : r.app _ e = SSet.yonedaEquiv (toPt Δ[1] ≫ stdSimplex.δ 1)) :
    desc f e h ≫ r = toPt _ ≫ stdSimplex.δ 1 := by
  apply hom_ext
  · rw [old_desc_assoc, hf, ← Category.assoc]
    congr 1
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, edge_desc, he, ← Category.assoc]
    congr 2

end glueEdge

namespace Spine

/-- The retraction `Δ[4] ⟶ Δ[1]` collapsing `{0, …, k}` to `0` and the other vertices to `1`. -/
noncomputable def retr (k : ℕ) : (Δ[4] : SSet.{0}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.mkHom ⟨fun i => if i.val ≤ k then 0 else 1, by
    intro a b hab
    dsimp only
    have : a.val ≤ b.val := hab
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact le_rfl⟩)

lemma edge_retr₀ :
    SSet.yonedaEquiv.symm (stdSimplex.edge 4 0 1 (by decide)) ≫ retr 0 = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; decide

lemma edge_retr₁ :
    SSet.yonedaEquiv.symm (stdSimplex.edge 4 1 2 (by decide)) ≫ retr 1 = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; decide

lemma edge_retr₂ :
    SSet.yonedaEquiv.symm (stdSimplex.edge 4 2 3 (by decide)) ≫ retr 2 = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; decide

lemma edge_retr₃ :
    SSet.yonedaEquiv.symm (stdSimplex.edge 4 3 4 (by decide)) ≫ retr 3 = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; decide

/-- **The spine embeds in `Δ[4]`.** -/
theorem toStdSimplex_mono : Mono toStdSimplex := by
  unfold toStdSimplex desc
  dsimp only
  refine @glueEdge.desc_mono _ _ _ _ ?_ _ _ (retr 3) edge_retr₃ ?_
  · refine @glueEdge.desc_mono _ _ _ _ ?_ _ _ (retr 2) edge_retr₂ ?_
    · refine @glueEdge.desc_mono _ _ _ _ ?_ _ _ (retr 1) edge_retr₁ ?_
      · have : IsSplitMono (SSet.yonedaEquiv.symm (stdSimplex.edge 4 0 1 (by decide))) :=
          IsSplitMono.mk' ⟨retr 0, edge_retr₀⟩
        infer_instance
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        decide
    · refine glueEdge.desc_comp_eq _ _ _ _ ?_ (by decide)
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      decide
  · refine glueEdge.desc_comp_eq _ _ _ _ ?_ (by decide)
    refine glueEdge.desc_comp_eq _ _ _ _ ?_ (by decide)
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    decide

instance : Mono toStdSimplex := toStdSimplex_mono

/-- The spine is isomorphic to its image in `Δ[4]`. -/
noncomputable def isoRange : Spine ≅ (Subcomplex.range toStdSimplex : SSet.{0}) :=
  asIso (Subcomplex.toRange toStdSimplex)

lemma isoRange_hom_ι : isoRange.hom ≫ (Subcomplex.range toStdSimplex).ι = toStdSimplex :=
  Subcomplex.toRange_ι _

end Spine

end Shape

end NaturalCoherence
