module

public import AutomaticCoherence.UniformNativeCancellationPairs
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.Uniform
universe u
variable {n : Nat}
noncomputable local instance instUniformNativeCancellationPriorityDecEqV : DecidableEq (V n) := Classical.decEq _

/-- An actual valid unmarked support, with the canonical pivot absent.
The upper partner below is a genuine coface with exactly one extra vertex. -/
structure Lower (n : Nat) where
  val : Finset (V n)
  chain : Chain val
  new : ¬Old val
  missing : pivot val new∉val

@[ext] theorem Lower.ext {A B : Lower n} (h : A.val=B.val) : A=B := by
  cases A; cases B; cases h; rfl

noncomputable def Lower.upper (A : Lower n) : Finset (V n) := insert (pivot A.val A.new) A.val

theorem Lower.upper_chain (A : Lower n) : Chain A.upper := insert_pivot_chain A.chain A.new

theorem Lower.upper_new (A : Lower n) : ¬Old A.upper := insert_pivot_not_old A.new

theorem Lower.upper_subset (A : Lower n) : A.val⊆A.upper := Finset.subset_insert _ _

theorem Lower.pivot_upper (A : Lower n) : pivot A.upper A.upper_new∈A.upper := by
  rw [show pivot A.upper A.upper_new=pivot A.val A.new from pivot_insert A.new]
  exact Finset.mem_insert_self _ _

/-- Total mate selector; toggling the bottom pivot does not affect its
profile and both sides are genuine non-old chains. -/
noncomputable def owner (T : Finset (V n)) (c : Chain T) (h : ¬Old T) : Lower n where
  val := T.erase (pivot T h)
  chain := erase_pivot_chain c h
  new := erase_pivot_not_old h
  missing := by
    rw [pivot_erase h]
    exact Finset.notMem_erase _ _

theorem owner_lower (A : Lower n) : owner A.val A.chain A.new=A := by
  apply Lower.ext
  exact Finset.erase_eq_of_notMem A.missing

theorem owner_upper (A : Lower n) : owner A.upper A.upper_chain A.upper_new=A := by
  apply Lower.ext
  change A.upper.erase (pivot A.upper A.upper_new)=A.val
  rw [show pivot A.upper A.upper_new=pivot A.val A.new from pivot_insert A.new]
  exact Finset.erase_insert A.missing

theorem owner_covers {S : Finset (V n)} (c : Chain S) (h : ¬Old S) :
    S=(owner S c h).val ∨ S=(owner S c h).upper := by
  by_cases mp : pivot S h∈S
  · right
    change S=insert (pivot _ (erase_pivot_not_old h)) (S.erase (pivot S h))
    rw [pivot_erase h,Finset.insert_erase mp]
  · left
    exact (Finset.erase_eq_of_notMem mp).symm

theorem owner_t {S : Finset (V n)} (c : Chain S) (h : ¬Old S) :
    firstTop (owner S c h).val (owner S c h).new=firstTop S h := erase_pivot_firstTop h

theorem owner_B {S : Finset (V n)} (c : Chain S) (h : ¬Old S) :
    badBase (owner S c h).val (firstTop (owner S c h).val (owner S c h).new)=
      badBase S (firstTop S h) := by
  change badBase (S.erase (pivot S h))
    (firstTop (S.erase (pivot S h)) (erase_pivot_not_old h))=_
  rw [erase_pivot_firstTop h,erase_pivot_badBase h]

abbrev Priority := Lex (Nat × Lex (OrderDual Nat × OrderDual Nat))

noncomputable def Lower.rank (A : Lower n) : Priority :=
  toLex ((firstTop A.val A.new).val,toLex
    (OrderDual.toDual (badBase A.val (firstTop A.val A.new)).card,OrderDual.toDual A.val.card))

/-- Every strict competing coface belongs to a strictly EARLIER pair
in the collapse order. No bounded search, saturation, or dimension cap. -/
theorem strict_competing_coface_precedes (A : Lower n) {T : Finset (V n)}
    (c : Chain T) (h : ¬Old T) (sub : A.val⊆T) (different : owner T c h≠A) :
    (owner T c h).rank < A.rank := by
  let B := owner T c h
  have tle : firstTop T h ≤ firstTop A.val A.new := firstTop_antitone A.new h sub
  rcases lt_or_eq_of_le tle with lt|eq
  · change Prod.Lex (·<·) (·<·) _ _
    apply Prod.Lex.left
    rw [show firstTop B.val B.new=firstTop T h from owner_t c h]
    exact lt
  have bb : badBase B.val (firstTop A.val A.new)=badBase T (firstTop T h) :=
    (congrArg (badBase B.val) (eq.symm.trans (owner_t c h).symm)).trans (owner_B c h)
  have bsub : badBase A.val (firstTop T h)⊆badBase T (firstTop T h) := badBase_mono sub _
  by_cases bc : badBase A.val (firstTop T h)=badBase T (firstTop T h)
  · have piv : pivot A.val A.new=pivot T h :=
      pivot_eq_of_profile _ _ eq.symm (by rw [←eq]; exact bc)
    have sm : A.val⊆B.val := by
      intro v hv
      change v∈T.erase (pivot T h)
      exact Finset.mem_erase.mpr ⟨fun e => A.missing (e.trans piv.symm ▸ hv),sub hv⟩
    have ss : A.val⊂B.val := Finset.ssubset_iff_subset_ne.mpr ⟨sm,fun e => different (Lower.ext e.symm)⟩
    have card : A.val.card < B.val.card := Finset.card_lt_card ss
    change Prod.Lex (·<·) (·<·)
      ((firstTop B.val B.new).val,_)
      ((firstTop A.val A.new).val,_)
    rw [show firstTop B.val B.new=firstTop T h from owner_t c h,eq]
    apply Prod.Lex.right
    change Prod.Lex (·<·) (·<·)
      (OrderDual.toDual (badBase B.val (firstTop A.val A.new)).card,OrderDual.toDual B.val.card)
      (OrderDual.toDual (badBase A.val (firstTop A.val A.new)).card,OrderDual.toDual A.val.card)
    rw [bb,←eq,bc]
    exact Prod.Lex.right _ card
  · have big : (badBase A.val (firstTop T h)).card<(badBase T (firstTop T h)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨bsub,bc⟩)
    change Prod.Lex (·<·) (·<·)
      ((firstTop B.val B.new).val,_)
      ((firstTop A.val A.new).val,_)
    rw [show firstTop B.val B.new=firstTop T h from owner_t c h,eq]
    apply Prod.Lex.right
    change Prod.Lex (·<·) (·<·)
      (OrderDual.toDual (badBase B.val (firstTop A.val A.new)).card,OrderDual.toDual B.val.card)
      (OrderDual.toDual (badBase A.val (firstTop A.val A.new)).card,OrderDual.toDual A.val.card)
    rw [bb,←eq]
    exact Prod.Lex.left _ _ big

end SSet.NativeSubdivisionCylinder.Uniform
