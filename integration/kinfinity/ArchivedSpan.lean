module
public import PaperWitness
public import UpstreamKInfinity.KInfinity.Examples
@[expose] public section

/-! Exact bridge to the archived §8 package (Examples.lean at 415ef023cfb40bceec920ede661e5f2fc68ae583).
The archived namespace alone was renamed to UpstreamKInfinity to prevent collisions.
No classifications, stage representatives or inequalities are assumed in this file. -/
namespace HigherLambdaModel.Lambda.ExtensionalKan.ArchivedSpan

open UpstreamKInfinity.KInfinity

abbrev Raw := UpstreamKInfinity.Lambda.NTerms.NTerm1Witness betaEtaPaperSource betaEtaPaperTarget
def nativeTag : Example42DirectWitness → PaperWitness.Example42DirectWitness
  | .beta => .beta
  | .eta => .eta
def paperTag : PaperWitness.Example42DirectWitness → Example42DirectWitness
  | .beta => .beta
  | .eta => .eta
theorem tag_inverse (w : Example42DirectWitness) : paperTag (nativeTag w) = w := by cases w <;> rfl

/-- Normalize an archived forward witness on this span to its revised Type-valued
rule class, using the ARCHIVED total classifier on the original full witness tree. -/
noncomputable def asTagged (t : Raw) :
    TaggedStep PaperWitness.betaEtaPaperSource PaperWitness.betaEtaPaperTarget :=
  PaperWitness.direct (nativeTag (example42NTerm1WitnessTag t))

theorem recover_classifier (t : Raw) :
    paperTag (PaperWitness.tagOf (asTagged t)) = example42NTerm1WitnessTag t := by
  rw [asTagged,PaperWitness.direct_recover,tag_inverse]

noncomputable def canonical (t : Raw) : TaggedReductionSeq
    PaperWitness.betaEtaPaperSource PaperWitness.betaEtaPaperTarget :=
  .step (asTagged t) (.refl _)

/-- The actual upstream K∞ representative, recovered from the revised rule. -/
theorem recover_point (t : Raw) :
    (paperTag (PaperWitness.tagOf (asTagged t))).point = example42NTerm1Witness_point t := by
  rw [recover_classifier]
  rfl

/-- The two direct tags are genuinely preserved by the native adapter. -/
theorem direct_distinct : asTagged betaEtaPaper_beta1Witness ≠ asTagged betaEtaPaper_eta1Witness := by
  intro h
  have he := congrArg (fun s => paperTag (PaperWitness.tagOf s)) h
  dsimp only at he
  rw [recover_classifier,recover_classifier,example42NTerm1WitnessTag_beta,example42NTerm1WitnessTag_eta] at he
  cases he

/-- On the paper's originally chosen points equality means exactly equality of classified
rules, including for arbitrary reflexive padding, not literally identical witness trees. -/
theorem point_eq_iff (t u : Raw) :
    example42NTerm1Witness_point t = example42NTerm1Witness_point u ↔
      example42NTerm1WitnessTag t = example42NTerm1WitnessTag u :=
  ⟨fun h => Example42DirectWitness.point_injective (a₁ := example42NTerm1WitnessTag t) (a₂ := example42NTerm1WitnessTag u) h, fun h => congrArg Example42DirectWitness.point h⟩

/-- Specializing the no-go result to the actual archived K∞ points. Even an arbitrary
postprocessing operation on parallel edges of its constant carrier cannot recover them. -/
theorem no_archived_point_decoder (a b : KInfinityCHPO.Obj) :
    ¬ ∃ (e : Raw → (PaperWitness.constantKan KInfinityCHPO.Obj).PathSpace a b)
        (r : (PaperWitness.constantKan KInfinityCHPO.Obj).PathSpace a b → KInfinityCHPO.Obj),
      ∀ t, r (e t) = example42NTerm1Witness_point t := by
  rintro ⟨e,r,h⟩
  apply example_4_2
  have hh := (h betaEtaPaper_beta1Witness).symm.trans
    ((congrArg r (PaperWitness.parallelEq _ _)).trans (h betaEtaPaper_eta1Witness))
  simpa [example42NTerm1Witness_point] using hh

/-- The same conclusion inside the ARCHIVED equality omega-groupoid, not merely our
native constant presentation of the carrier. -/
theorem no_archived_hom_decoder (a b : KInfinityCHPO.Obj) :
    ¬ ∃ (e : Raw → KInfinityPath a b) (read : KInfinityPath a b → KInfinityCHPO.Obj),
      ∀ t, read (e t) = example42NTerm1Witness_point t := by
  rintro ⟨e,read,h⟩
  have peq : e betaEtaPaper_beta1Witness = e betaEtaPaper_eta1Witness := by
    change (_ : PLift (a=b)) = _
    exact Subsingleton.elim _ _
  apply example_4_2
  have hh := (h betaEtaPaper_beta1Witness).symm.trans
    ((congrArg read peq).trans (h betaEtaPaper_eta1Witness))
  simpa [example42NTerm1Witness_point] using hh

#print axioms recover_point
#print axioms no_archived_hom_decoder
end HigherLambdaModel.Lambda.ExtensionalKan.ArchivedSpan

