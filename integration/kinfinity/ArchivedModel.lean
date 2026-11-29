module
public import ArchivedSpan
public import KInfinityBridge
@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan.ArchivedSpan
open UpstreamKInfinity.KInfinity
open KInfinityBridge (model)

/-- The paper source and target are not merely abstract isomorphic syntax:
translation back to its original de Bruijn language recovers the exact terms. -/
theorem source_term_exact : KInfinityBridge.sourceTerm PaperWitness.betaEtaPaperSource = betaEtaPaperSource := rfl
theorem target_term_exact : KInfinityBridge.sourceTerm PaperWitness.betaEtaPaperTarget = betaEtaPaperTarget := rfl

abbrev Env := Valuation model.toReflexiveKanComplex
noncomputable abbrev src (ρ : Env) := interpret model.toReflexiveKanComplex ρ PaperWitness.betaEtaPaperSource
noncomputable abbrev tgt (ρ : Env) := interpret model.toReflexiveKanComplex ρ PaperWitness.betaEtaPaperTarget

/-- Honest projection: the βη rule is sound, and the corresponding native path here
is obtained from that equality. No distinguishing loop is manufactured. -/
noncomputable def projection (t : Raw) (ρ : Env) : model.toKanComplex.PathSpace (src ρ) (tgt ρ) :=
  betaEtaStep_in_Theory1 model _ _ (asTagged t).forget ρ

theorem parallel_native {a b : model.Obj} (p q : model.toKanComplex.PathSpace a b) : p=q := by
  cases p with
  | mk s hs ht =>
    cases q with
    | mk u hu hv =>
      change s = a at hs
      change u = a at hu
      have h : s = u := hs.trans hu.symm
      cases h
      rfl

/-- Preserve both different mathematical types in the original account:
the actual edge and the actual upstream representative (a K∞ vertex). -/
noncomputable def decorated (t : Raw) (ρ : Env) :
    model.toKanComplex.PathSpace (src ρ) (tgt ρ) × model.Obj :=
  (projection t ρ, (paperTag (PaperWitness.tagOf (asTagged t))).point)

theorem decorated_point_exact (t : Raw) (ρ : Env) :
    (decorated t ρ).2 = example42NTerm1Witness_point t := recover_point t

theorem native_projection_equal (t u : Raw) (ρ : Env) :
    (decorated t ρ).1 = (decorated u ρ).1 := parallel_native _ _

theorem decorated_eq_iff (t u : Raw) (ρ : Env) :
    decorated t ρ = decorated u ρ ↔ example42NTerm1WitnessTag t = example42NTerm1WitnessTag u := by
  constructor
  · intro h
    apply (point_eq_iff t u).1
    exact (decorated_point_exact t ρ).symm.trans
      ((congrArg Prod.snd h).trans (decorated_point_exact u ρ))
  · intro h
    apply Prod.ext (native_projection_equal t u ρ)
    exact (decorated_point_exact t ρ).trans
      (((point_eq_iff t u).2 h).trans (decorated_point_exact u ρ).symm)

theorem beta_eta_decorated (ρ : Env) :
    decorated betaEtaPaper_beta1Witness ρ ≠ decorated betaEtaPaper_eta1Witness ρ ∧
    (decorated betaEtaPaper_beta1Witness ρ).1 = (decorated betaEtaPaper_eta1Witness ρ).1 := by
  refine ⟨?_, native_projection_equal _ _ _⟩
  intro h
  have hn := (decorated_eq_iff _ _ ρ).1 h
  rw [example42NTerm1WitnessTag_beta,example42NTerm1WitnessTag_eta] at hn
  cases hn

/-- The forward and inverse edge parts are exactly the honest equality-path interpretations. -/
noncomputable def actualRealization : TaggedEdgeRealization model where
  forward := fun {M N} s => betaEtaStep_in_Theory1 model M N s.forget
  backward := fun {M N} s => betaEtaStepInv_in_Theory1 model N M s.forget

/-- Four composable legs traced on the actual separated span: forward, backward,
forward, backward. The geometric pentagon sees these *edge* projections, not the tag-vertices. -/
theorem native_span_pentagon (t₁ t₂ t₃ t₄ : Raw) :
    let p := canonical t₁
    let q : TaggedReductionSeq PaperWitness.betaEtaPaperTarget PaperWitness.betaEtaPaperSource :=
      .stepInv (asTagged t₂) (.refl _)
    let r := canonical t₃
    let s : TaggedReductionSeq PaperWitness.betaEtaPaperTarget PaperWitness.betaEtaPaperSource :=
      .stepInv (asTagged t₄) (.refl _)
    Nonempty (∀ ρ : Env, FixedRecipe.PentagonWitness model.toKanComplex
      (actualRealization.sequence p ρ) (actualRealization.sequence q ρ)
      (actualRealization.sequence r ρ) (actualRealization.sequence s ρ)) :=
  actualRealization.pentagon _ _ _ _

/-- No decoder on parallel simplices of the model, at any endpoints, can preserve the
archived representative map on all original witnesses. -/
theorem no_model_edge_decoder (a b : model.Obj) :
    ¬ ∃ (edge : Raw → model.toKanComplex.PathSpace a b)
         (read : model.toKanComplex.PathSpace a b → model.Obj),
      ∀ t, read (edge t) = example42NTerm1Witness_point t := by
  rintro ⟨edge,read,h⟩
  have hh := (h betaEtaPaper_beta1Witness).symm.trans
    ((congrArg read (parallel_native _ _)).trans (h betaEtaPaper_eta1Witness))
  apply example_4_2
  simpa [example42NTerm1Witness_point] using hh

#print axioms decorated_eq_iff
#print axioms beta_eta_decorated
#print axioms native_span_pentagon
#print axioms no_model_edge_decoder

end HigherLambdaModel.Lambda.ExtensionalKan.ArchivedSpan

