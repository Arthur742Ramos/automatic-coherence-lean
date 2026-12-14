import NaturalCoherence.AnodyneHomology
import NaturalCoherence.SphereModelDegree
import Solution

/-!
# The sphere model after fibrant replacement, and the remaining `S³` hypothesis

Consequences of `AnodyneHomology.lean` (anodyne extensions induce isomorphisms on simplicial
homology) for the sphere model `Δ[n+2]/∂Δ[n+2]` and for the `S³` tetrahedra of section 43.
-/

open CategoryTheory Limits Simplicial HomologicalComplex HomotopicalAlgebra

universe u

namespace NaturalCoherence.SphereModel

open SSet AnodyneHomology modelCategoryQuillen

/-- Integer coefficients: anodyne extensions of simplicial sets induce isomorphisms on
`H_d(-; ℤ)`. -/
theorem isIso_homologyMap_Zc {X Y : SSet.{0}} (f : X ⟶ Y) (hf : anodyneExtensions f) (d : ℕ) :
    IsIso (SSet.homologyMap f Zc d) :=
  isIso_homologyMap_of_anodyne Zc f hf d

/-! ## Fibrant replacement of the sphere model -/

section Replacement

variable (m : ℕ)

/-- A fibrant replacement of `Δ[m]/∂Δ[m]`, from the small object argument for horn inclusions. -/
noncomputable abbrev replData :=
  MorphismProperty.factorizationData (J.{0}.rlp.llp) (J.{0}.rlp)
    (terminal.from (sphereModel.{0} m))

/-- The fibrant replacement `R(Δ[m]/∂Δ[m])`. -/
noncomputable abbrev repl : SSet.{0} := (replData m).Z

/-- The anodyne extension `Δ[m]/∂Δ[m] ⟶ R(Δ[m]/∂Δ[m])`. -/
noncomputable abbrev replι : sphereModel.{0} m ⟶ repl m := (replData m).i

lemma anodyneExtensions_replι : anodyneExtensions (replι m) := (replData m).hi

instance kanComplex_repl : KanComplex (repl m) := by
  rw [KanComplex, isFibrant_iff, fibration_iff]
  have h := (replData m).hp
  rwa [Subsingleton.elim (replData m).p (terminal.from _)] at h

variable {C : Type u} [Category.{0} C] [Abelian C] [HasCoproducts.{0} C] [AB4OfSize.{0} C]
  [HasFilteredColimitsOfSize.{0, 0} C] [AB5OfSize.{0, 0} C] (R : C) (n : ℕ)

instance isIso_homologyMap_replι : IsIso (SSet.homologyMap (replι (n + 2)) R (n + 2)) :=
  isIso_homologyMap_of_anodyne R _ (anodyneExtensions_replι _) _

/-- **`H_{n+2}(R(Δ[n+2]/∂Δ[n+2]); R) ≅ R`** for the Kan fibrant replacement. -/
noncomputable def replHomologyIso : (repl (n + 2)).homology R (n + 2) ≅ R :=
  (asIso (SSet.homologyMap (replι (n + 2)) R (n + 2))).symm ≪≫ homologyIso R n

/-- The generator of `H_{n+2}` of the fibrant replacement is the image of the quotient class. -/
theorem hurewicz_taut_replHomologyIso :
    hurewicz R (taut.{0} (n + 2)) ≫ SSet.homologyMap (replι (n + 2)) R (n + 2) ≫
      (replHomologyIso R n).hom = 𝟙 R := by
  simp [replHomologyIso, hurewicz_taut_homologyIso]

/-- For a Kan complex `X`, the realization unit `X ⟶ Sing |X|` induces isomorphisms on simplicial
homology with any coefficients (from `realizationUnit_isHomotopyEquivalence`, `Solution.lean`, and
homotopy invariance of simplicial homology). -/
theorem isIso_homologyMap_realizationUnit {D : Type*} [Category D] [Preadditive D]
    [HasCoproducts.{0} D] [CategoryWithHomology D] (X : SSet.{0}) [KanComplex X] (R' : D)
    (d : ℕ) : IsIso (SSet.homologyMap (sSetTopAdj.unit.app X) R' d) := by
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := AutomaticCoherence.realizationUnit_isHomotopyEquivalence X
  exact ⟨⟨SSet.homologyMap g R' d, by
    rw [← SSet.homologyMap_comp, h₁.congr_homologyMap]; exact SSet.homologyMap_id .., by
    rw [← SSet.homologyMap_comp, h₂.congr_homologyMap]; exact SSet.homologyMap_id ..⟩⟩

/-- The map `Δ[m]/∂Δ[m] ⟶ R(Δ[m]/∂Δ[m]) ⟶ Sing |R(Δ[m]/∂Δ[m])|`. -/
noncomputable abbrev replSing : sphereModel.{0} m ⟶ TopCat.toSSet.obj (SSet.toTop.obj (repl m)) :=
  replι m ≫ sSetTopAdj.unit.app (repl m)

instance isIso_homologyMap_replSing : IsIso (SSet.homologyMap (replSing (n + 2)) R (n + 2)) := by
  have := isIso_homologyMap_realizationUnit (repl (n + 2)) R (n + 2)
  rw [SSet.homologyMap_comp]
  infer_instance

/-- **`H_{n+2}(Sing |R(Δ[n+2]/∂Δ[n+2])|; R) ≅ R`**: singular homology of the realization of the
Kan fibrant replacement of the sphere model. -/
noncomputable def replSingHomologyIso :
    (TopCat.toSSet.obj (SSet.toTop.obj (repl (n + 2)))).homology R (n + 2) ≅ R :=
  (asIso (SSet.homologyMap (replSing (n + 2)) R (n + 2))).symm ≪≫ homologyIso R n

/-- The generator of `H_{n+2}(Sing |R(Δ[n+2]/∂Δ[n+2])|; R)` is the image of the quotient class. -/
theorem hurewicz_taut_replSingHomologyIso :
    hurewicz R (taut.{0} (n + 2)) ≫ SSet.homologyMap (replSing (n + 2)) R (n + 2) ≫
      (replSingHomologyIso R n).hom = 𝟙 R := by
  simp [replSingHomologyIso, hurewicz_taut_homologyIso]

end Replacement

/-! ## The `S³` hypothesis through an anodyne extension -/

section S3

open BasedSphereExamples ActualSpheres Based Geometric

variable {F : SSet.{0}} (j : sphereModel.{0} 3 ⟶ F) (hj : anodyneExtensions j)

include hj in
/-- Since `K(S³)` is a Kan complex, the classifying map `q̂ : Δ[3]/∂Δ[3] ⟶ K(S³)` of the quotient
tetrahedron extends along every anodyne extension. -/
theorem exists_extension : ∃ φ : F ⟶ KS3, j ≫ φ = classify tetQ := by
  have hfib : fibrations SSet.{0} (terminal.from KS3) := by
    have : IsFibrant KS3 := (inferInstance : KanComplex KS3)
    rw [isFibrant_iff] at this
    exact mem_fibrations _
  have := hj _ hfib
  have sq : CommSq (classify tetQ) j (terminal.from KS3) (terminal.from F) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

include hj in
/-- **Reduction.** For any extension `φ : F ⟶ K(S³)` of `q̂` along an anodyne extension `j`,
`H₃(q̂; ℤ)` is an isomorphism if and only if `H₃(φ; ℤ)` is. -/
theorem isIso_q_iff (φ : F ⟶ KS3) (hφ : j ≫ φ = classify tetQ) :
    IsIso (SSet.homologyMap (classify tetQ) Zc 3) ↔ IsIso (SSet.homologyMap φ Zc 3) := by
  have := isIso_homologyMap_Zc j hj 3
  rw [← hφ, SSet.homologyMap_comp]
  exact ⟨fun _ => IsIso.of_isIso_comp_left (SSet.homologyMap j Zc 3) _, fun _ => inferInstance⟩

include hj in
/-- **Degree from a homotopy equivalence.** If some extension `φ : F ⟶ K(S³)` of `q̂` along an
anodyne extension is a simplicial homotopy equivalence, then `H₃(q̂; ℤ)` is an isomorphism, so the
numerical degree of `degree_of_isIso` exists (`deg [tetQ] = 1`, `deg [tetC] = 0`, with the formula
given there). -/
theorem degree_of_homotopyEquiv (φ : F ⟶ KS3) (hφ : j ≫ φ = classify tetQ) (ψ : KS3 ⟶ F)
    (h₁ : SSet.Homotopy (φ ≫ ψ) (𝟙 F)) (h₂ : SSet.Homotopy (ψ ≫ φ) (𝟙 KS3)) :
    IsIso (SSet.homologyMap (classify tetQ) Zc 3) ∧
      ∃ deg : HomotopyClasses KS3 3 aK3 → ℤ,
        deg (HomotopyClasses.mk tetQ) = 1 ∧ deg (HomotopyClasses.mk tetC) = 0 := by
  have hiso : IsIso (SSet.homologyMap φ Zc 3) :=
    ⟨⟨SSet.homologyMap ψ Zc 3, by
      rw [← SSet.homologyMap_comp, h₁.congr_homologyMap, SSet.homologyMap_id], by
      rw [← SSet.homologyMap_comp, h₂.congr_homologyMap, SSet.homologyMap_id]⟩⟩
  have := (isIso_q_iff j hj φ hφ).2 hiso
  obtain ⟨deg, -, h1, h0⟩ := degree_of_isIso
  exact ⟨this, deg, h1, h0⟩

end S3

end NaturalCoherence.SphereModel
