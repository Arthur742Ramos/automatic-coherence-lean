module
public import UpstreamKInfinity.KInfinity.ContinuousSemantics
public import JointAdmissibility
@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan.KInfinityBridge

open UpstreamKInfinity.Domain
open UpstreamKInfinity.Lambda.HomotopyOrder

abbrev CHPO := CompleteHomotopyPartialOrder.{0,0}
abbrev RModel (K : CHPO) := UpstreamKInfinity.KInfinity.TwoSidedReflexiveCHPO K

/-- The constant simplicial carrier used in the pinned §8 source:
all simplicial degrees are the original object type, all operators identities. -/
def constantS (A : Type) : SimplicialSet where
  Simplex := fun _ => A
  face := fun _ _ => id
  degen := fun _ _ => id
  face_degen0_eq _ := rfl
  face_degen0_succ _ := rfl
  face_face := by intros; rfl
  face_degen_lt := by intros; rfl
  face_degen_eq := by intros; rfl
  face_degen_succ := by intros; rfl
  face_degen_gt := by intros; rfl
  degen_degen := by intros; rfl

def pivot (j : Nat) := if j=0 then 1 else 0
theorem pivot_ne (j : Nat) : pivot j ≠ j := by unfold pivot; split <;> omega
theorem pivot_le (n j : Nat) : pivot j ≤ n+1 := by unfold pivot; split <;> omega

theorem constant_facet_eq {A : Type} {n j} (L : Horn (constantS A) n j)
    {i k} (hi : i ≤ n+1) (hk : k ≤ n+1) (hij : i≠j) (hkj : k≠j) :
    L.facet i hij = L.facet k hkj := by
  cases n with
  | zero =>
    have := L.missing_le; have h : i=k := by omega
    subst k; rfl
  | succ m =>
    by_cases h : i=k
    · subst k; rfl
    · by_cases lt : i<k
      · exact (L.compatibility hi hk hij hkj lt).symm
      · exact L.compatibility hk hi hkj hij (by omega)

def constantKan (A : Type) : KanComplex where
  toSimplicialSet := constantS A
  fill := fun {n j} L => L.facet (pivot j) (pivot_ne j)
  fill_spec := fun {n j} L {i} hi hn => constant_facet_eq L (pivot_le n j) hi (pivot_ne j) hn

/-- The admissible object maps are exactly the underlying continuous maps.
Subtypes here do not erase any data: continuous-map extensionality makes
the code unique. -/
def continuousAdmissible (K : CHPO) (f : K.Obj → K.Obj) : Prop :=
  ∃ c : ContinuousMap K K, c.toFun = f

noncomputable def codeOf (K : CHPO)
    (f : FunctorSpace (constantKan K.Obj) (continuousAdmissible K)) :
    ContinuousMap K K :=
  Classical.choose f.property

theorem codeOf_apply (K : CHPO)
    (f : FunctorSpace (constantKan K.Obj) (continuousAdmissible K)) (x : K.Obj) :
    (codeOf K f).toFun x = f.val x :=
  congrFun (Classical.choose_spec f.property) x

theorem codeOf_exact (K : CHPO)
    (f : FunctorSpace (constantKan K.Obj) (continuousAdmissible K))
    (c : ContinuousMap K K) (h : ∀ x, f.val x = c.toFun x) :
    codeOf K f = c :=
  ContinuousMap.ext (fun x => (codeOf_apply K f x).trans (h x))

/-- Joint admission is tested against continuous parameter families; it
does not assume or construct a countable product of CHPOs. -/
def jointlyContinuous (K : CHPO) (f : (Nat → K.Obj) → K.Obj) : Prop :=
  ∀ (A : CompleteHomotopyPartialOrder.{0,1}) (ρ : Nat → ContinuousMap A K),
    ∃ g : ContinuousMap A K, ∀ a, g.toFun a = f (fun n => (ρ n).toFun a)

noncomputable def continuousJointModel {K : CHPO} (R : RModel K) :
    JointAdmissibleData (constantKan K.Obj) where
  unary := continuousAdmissible K
  joint := jointlyContinuous K
  F x := ⟨(R.toReflexiveCHPO.reflect.toFun x).toFun, ⟨_, rfl⟩⟩
  G f := R.toReflexiveCHPO.reify.toFun (codeOf K f)
  eta f x :=
    (UpstreamKInfinity.KInfinity.TwoSidedReflexiveCHPO.section_apply_eval R (codeOf K f) x).trans
      (codeOf_apply K f x)
  epsilon x := by
    change x = R.toReflexiveCHPO.reify.toFun
      (codeOf K ⟨(R.toReflexiveCHPO.reflect.toFun x).toFun, ⟨_, rfl⟩⟩)
    rw [codeOf_exact K _ (R.toReflexiveCHPO.reflect.toFun x) (fun _ => rfl)]
    exact (UpstreamKInfinity.KInfinity.ReflexiveCHPO.retract_apply R.toReflexiveCHPO x).symm
  proj n A ρ := ⟨ρ n, fun _ => rfl⟩
  app := by
    intro f g hf hg A ρ
    obtain ⟨u,hu⟩ := hf A ρ
    obtain ⟨v,hv⟩ := hg A ρ
    refine ⟨ContinuousMap.comp (UpstreamKInfinity.Domain.applicationContinuous K K)
      (ContinuousMap.pair (ContinuousMap.comp R.toReflexiveCHPO.reflect u) v), ?_⟩
    intro a
    change (R.toReflexiveCHPO.reflect.toFun (u.toFun a)).toFun (v.toFun a) = _
    rw [hu, hv]
  fiber := by
    intro f hf ρ
    let P := Product.chpo K K
    let family : Nat → ContinuousMap P K := fun n =>
      if n = 0 then sndContinuous K K else ContinuousMap.const P K (ρ (n - 1))
    obtain ⟨g,hg⟩ := hf P family
    refine ⟨ContinuousMap.comp g (ContinuousMap.pair (ContinuousMap.id K) (ContinuousMap.id K)),
      funext fun x => (hg (x,x)).trans ?_⟩
    congr 1
    funext n
    by_cases h : n = 0 <;> simp [family, h, sndContinuous, ContinuousMap.const]
  lam := by
    intro f hf A ρ
    let family : Nat → ContinuousMap (Product.chpo A K) K := fun n =>
      if n = 0 then sndContinuous A K else
        ContinuousMap.comp (ρ (n - 1)) (fstContinuous A K)
    obtain ⟨g,hg⟩ := hf (Product.chpo A K) family
    refine ⟨ContinuousMap.comp R.toReflexiveCHPO.reify (UpstreamKInfinity.Domain.curry g), ?_⟩
    intro a
    change R.toReflexiveCHPO.reify.toFun ((UpstreamKInfinity.Domain.curry g).toFun a) =
      R.toReflexiveCHPO.reify.toFun (codeOf K _)
    congr 1
    symm
    apply codeOf_exact
    intro x
    change f (fun n => if n = 0 then x else (ρ (n - 1)).toFun a) = g.toFun (a,x)
    rw [hg]
    congr 1
    funext n
    by_cases h : n = 0 <;> simp [family, h, sndContinuous, fstContinuous, ContinuousMap.comp]

def sourceTerm : Term → UpstreamKInfinity.Lambda.Term
  | .var n => .var n
  | .app M N => .app (sourceTerm M) (sourceTerm N)
  | .lam M => .lam (sourceTerm M)

def valuationPrefix (K : CHPO) : (n : Nat) → (Nat → K.Obj) → (UpstreamKInfinity.KInfinity.SemanticContext.{0,0,0,0} K n).Obj
  | 0, _ => UpstreamKInfinity.KInfinity.SemanticContext.empty.{0,0,0,0} K
  | n+1, ρ => (valuationPrefix K n (fun i => ρ (i+1)), ρ 0)

theorem prefix_update (K : CHPO) (n : Nat) (ρ : Nat → K.Obj) (x : K.Obj) :
    valuationPrefix K (n+1) (fun i => if i = 0 then x else ρ (i-1)) = (valuationPrefix K n ρ, x) := rfl

theorem prefix_lookup (K : CHPO) :
    ∀ {n : Nat} (i : Fin n) (ρ : Nat → K.Obj),
      (UpstreamKInfinity.KInfinity.lookupContinuous.{0,0,0,0} K i).toFun (valuationPrefix K n ρ) = ρ i.val
  | 0, i, _ => Fin.elim0 i
  | n+1, ⟨0, _⟩, _ => rfl
  | n+1, ⟨i+1, hi⟩, ρ =>
    prefix_lookup K ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (fun j => ρ (j+1))

/-- The bridge agrees with the upstream finite-context evaluator on every
term open in that context, not just the top-level application operation. -/
theorem interpret_agrees {K : CHPO} (R : RModel K) (M : Term) :
    ∀ (n : Nat) (h : UpstreamKInfinity.Lambda.Term.closedAtDepth n (sourceTerm M) = true)
      (ρ : Nat → K.Obj),
      interpret (continuousJointModel R).toExtensionalKanComplex.toReflexiveKanComplex ρ M =
        (UpstreamKInfinity.KInfinity.interpretContinuous.{0,0,0,0} R.toReflexiveCHPO n (sourceTerm M) h).toFun (valuationPrefix K n ρ) := by
  let D := (continuousJointModel R).toExtensionalKanComplex.toReflexiveKanComplex
  induction M with
  | var i =>
    intro n h ρ
    change D.eval ρ (.var i) = _
    rw [D.eval_var]
    have hi : i < n := by simpa [sourceTerm, UpstreamKInfinity.Lambda.Term.closedAtDepth] using h
    simpa only [sourceTerm, UpstreamKInfinity.KInfinity.interpretContinuous] using
      (prefix_lookup K ⟨i, hi⟩ ρ).symm
  | app M N ihM ihN =>
    intro n h ρ
    have hc : UpstreamKInfinity.Lambda.Term.closedAtDepth n (sourceTerm M) = true ∧
        UpstreamKInfinity.Lambda.Term.closedAtDepth n (sourceTerm N) = true := by
      simpa [sourceTerm, UpstreamKInfinity.Lambda.Term.closedAtDepth] using h
    change D.eval ρ (.app M N) = _
    rw [D.eval_app]
    change (R.toReflexiveCHPO.reflect.toFun (D.eval ρ M)).toFun (D.eval ρ N) = _
    rw [show D.eval ρ M = _ from ihM n hc.1 ρ, show D.eval ρ N = _ from ihN n hc.2 ρ]
    simp only [sourceTerm, UpstreamKInfinity.KInfinity.interpretContinuous]
    rfl
  | lam M ih =>
    intro n h ρ
    have hc : UpstreamKInfinity.Lambda.Term.closedAtDepth (n+1) (sourceTerm M) = true := by
      simpa [sourceTerm, UpstreamKInfinity.Lambda.Term.closedAtDepth] using h
    change D.eval ρ (.lam M) = _
    rw [D.eval_lam]
    simp only [sourceTerm, UpstreamKInfinity.KInfinity.interpretContinuous]
    let c := UpstreamKInfinity.KInfinity.interpretContinuous.{0,0,0,0} R.toReflexiveCHPO (n+1) (sourceTerm M) hc
    change R.toReflexiveCHPO.reify.toFun (codeOf K _) =
      R.toReflexiveCHPO.reify.toFun ((UpstreamKInfinity.Domain.curry c).toFun (valuationPrefix K n ρ))
    congr 1
    apply codeOf_exact
    intro x
    change D.eval (fun i => if i = 0 then x else ρ (i-1)) M =
      c.toFun (valuationPrefix K n ρ,x)
    simpa only [prefix_update] using ih (n+1) hc (fun i => if i = 0 then x else ρ (i-1))

noncomputable def model : ExtensionalKanComplex :=
  (continuousJointModel UpstreamKInfinity.KInfinity.kInfinityTwoSidedReflexiveCHPO).toExtensionalKanComplex

theorem application_agrees (a b : UpstreamKInfinity.KInfinity.KInfinityCHPO.Obj) :
    model.toReflexiveKanComplex.app a b = UpstreamKInfinity.KInfinity.application a b := rfl

theorem different_objects :
    ∃ a b : model.Obj, a ≠ b :=
  ⟨UpstreamKInfinity.KInfinity.interp1Beta, UpstreamKInfinity.KInfinity.interp1Eta,
    UpstreamKInfinity.KInfinity.example_4_2⟩

theorem repaired_front_seed_completion :
    ∃ L : FrontSeedCoherentExtensionalKanComplex, L.toExtensionalKanComplex = model :=
  frontSeedCompletion_exists model

/-- The concrete instance does not identify the two standard closed projections. -/
theorem kInfinity_closed_projections_separate (ρ : Valuation model.toReflexiveKanComplex) :
    interpret model.toReflexiveKanComplex ρ (.lam (.lam (.var 1))) ≠
      interpret model.toReflexiveKanComplex ρ (.lam (.lam (.var 0))) := by
  obtain ⟨a, b, h⟩ := different_objects
  exact closed_projections_separate model.toReflexiveKanComplex ρ h

theorem kInfinity_interpret_matches_paper (M : Term) (n : Nat)
    (h : UpstreamKInfinity.Lambda.Term.closedAtDepth n (sourceTerm M) = true)
    (ρ : Valuation model.toReflexiveKanComplex) :
    interpret model.toReflexiveKanComplex ρ M =
      (UpstreamKInfinity.KInfinity.interpretContinuous
        UpstreamKInfinity.KInfinity.kInfinityReflexiveCHPO n (sourceTerm M) h).toFun
        (valuationPrefix UpstreamKInfinity.KInfinity.KInfinityCHPO n ρ) :=
  interpret_agrees UpstreamKInfinity.KInfinity.kInfinityTwoSidedReflexiveCHPO M n h ρ

#print axioms kInfinity_closed_projections_separate
#print axioms kInfinity_interpret_matches_paper

#print axioms interpret_agrees
#print axioms application_agrees
#print axioms different_objects
#print axioms repaired_front_seed_completion

end HigherLambdaModel.Lambda.ExtensionalKan.KInfinityBridge
