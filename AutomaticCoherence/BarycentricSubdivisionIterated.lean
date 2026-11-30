module

public import Mathlib
public import AutomaticCoherence.BarycentricSubdivisionCover

@[expose] public section

open scoped BigOperators
namespace HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

universe u
variable {ι : Type u} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Parent labels remain visible after each subdivision: a new label
contains the literal face of the parent that it averages. -/
def Label (ι : Type u) : ℕ → Type u
  | 0 => ι
  | k+1 => Finset (Label ι k)

noncomputable def point (P : ι → V) : (k : ℕ) → Label ι k → V
  | 0, i => P i
  | k+1, i => center (point P k) i

/-- A selected descendant retains its literal finite chain of parents,
all the way back to the original indexed simplex. -/
def Descendant (s : Finset ι) : (k : ℕ) → Finset (Label ι k) → Prop
  | 0, t => t=s
  | k+1, t => ∃ p : Finset (Label ι k), Descendant s k p ∧ FaceChain p t

private theorem chain_card {α : Type*} {s : Finset α} {C : Finset (Finset α)}
    (hC : FaceChain s C) : C.card ≤ s.card := by
  classical
  rw [←Finset.card_range s.card]
  apply Finset.card_le_card_of_injOn (fun f : Finset α => f.card-1)
  · intro f hf
    exact Finset.mem_range.mpr (by
      change f.card-1 < s.card
      have hl := (hC.2.1 f hf).1.card_pos
      have hu := Finset.card_le_card (hC.2.1 f hf).2
      omega)
  · intro f hf g hg e
    change f.card-1=g.card-1 at e
    have fl := (hC.2.1 f hf).1.card_pos
    have gl := (hC.2.1 g hg).1.card_pos
    have e' : f.card=g.card := by omega
    rcases hC.2.2 f hf g hg with l|r
    · exact Finset.eq_of_subset_of_card_le l e'.ge
    · exact (Finset.eq_of_subset_of_card_le r e'.le).symm

private theorem gauge_neg (N : Gauge V) (x : V) : N.val (-x) = N.val x := by
  rw [←neg_one_smul ℝ x,N.scale]
  simp

/-- Subdivision respects the literal inclusion of the original face. After
at least one subdivision, restricted cells are literally cells of the
ambient subdivision rather than re-indexed copies. -/
theorem Descendant.mono {s s' : Finset ι} (h : s ⊆ s') {k : ℕ}
    {t : Finset (Label ι (k+1))} (D : Descendant s (k+1) t) :
    Descendant s' (k+1) t := by
  induction k with
  | zero =>
    obtain ⟨p,e,C⟩ := D
    change p=s at e
    subst p
    exact ⟨s',rfl,C.1,
      fun f hf => ⟨(C.2.1 f hf).1,(C.2.1 f hf).2.trans h⟩,C.2.2⟩
  | succ k ih =>
    obtain ⟨p,dp,C⟩ := D
    exact ⟨p,ih dp,C⟩

theorem Descendant.nonempty {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    {t : Finset (Label ι k)} (D : Descendant s k t) : t.Nonempty := by
  cases k with
  | zero =>
    change t=s at D
    subst t
    exact hs
  | succ k =>
    obtain ⟨_,_,C⟩ := D
    exact C.1

/-- Every cell, not merely one selected by point coverage, obeys the
same fixed-depth diameter estimate. -/
theorem Descendant.mesh (N : Gauge V) (P : ι → V) {s : Finset ι}
    {d : ℕ} (vertices : s.card ≤ d+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ s, ∀ j ∈ s, N.val (P i-P j) ≤ D)
    {k : ℕ} {t : Finset (Label ι k)} (dt : Descendant s k t) :
    t.card ≤ d+1 ∧ ∀ i ∈ t, ∀ j ∈ t,
      N.val (point P k i-point P k j) ≤ ((d : ℝ)/(d+1))^k*D := by
  classical
  induction k with
  | zero =>
    change t=s at dt
    subst t
    exact ⟨vertices,by simp only [point, pow_zero, one_mul]; exact diam⟩
  | succ k ih =>
    obtain ⟨p,prev,hC⟩ := dt
    obtain ⟨hpc,diamP⟩ := ih prev
    have width : 0≤ ((d : ℝ)/(d+1))^k*D := by positivity
    refine ⟨(chain_card hC).trans hpc,?_⟩
    intro i hi j hj
    change N.val (center (point P k) i-center (point P k) j) ≤ _
    rw [pow_succ',mul_assoc]
    rcases hC.2.2 _ hi _ hj with h|h
    · rw [←neg_sub,gauge_neg]
      exact chain_mesh N (point P k) (hC.2.1 i hi).1 h (hC.2.1 j hj).2 hpc width diamP
    · exact chain_mesh N (point P k) (hC.2.1 j hj).1 h (hC.2.1 i hi).2 hpc width diamP

/-- Any point of the parent is in a literal (k)-fold barycentric
descendant, with the expected mesh bound. The initial finite carrier
can be any chosen face of the ambient simplex, so the construction
does not move points out of the initial face. -/
theorem exists_descendant_cover_mesh (N : Gauge V) (P : ι → V)
    (s : Finset ι) (w : ι → ℝ) (hw : Weights s w) {d : ℕ}
    (vertices : s.card ≤ d+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ s, ∀ j ∈ s, N.val (P i-P j) ≤ D) (k : ℕ) :
    ∃ (t : Finset (Label ι k)) (l : Label ι k → ℝ),
      Descendant s k t ∧ Weights t l ∧
      (∑ i ∈ s, w i • P i) = (∑ i ∈ t, l i • point P k i) ∧
      t.card ≤ d+1 ∧ ∀ i ∈ t, ∀ j ∈ t,
        N.val (point P k i-point P k j) ≤ ((d : ℝ)/(d+1))^k*D := by
  classical
  induction k with
  | zero =>
    refine ⟨s,w,rfl,hw,rfl,vertices,?_⟩
    simp only [point, pow_zero, one_mul]; exact diam
  | succ k ih =>
    obtain ⟨p,l,prev,hp,e,hpc,diamP⟩ := ih
    obtain ⟨C,l',hC,lw,ec⟩ := cover_by_face_chain (point P k) p l hp
    have width : 0≤ ((d : ℝ)/(d+1))^k*D := by positivity
    refine ⟨C,l',⟨p,prev,hC⟩,lw,e.trans ec,(chain_card hC).trans hpc,?_⟩
    intro i hi j hj
    change N.val (center (point P k) i-center (point P k) j) ≤ _
    rw [pow_succ',mul_assoc]
    rcases hC.2.2 _ hi _ hj with h|h
    · rw [←neg_sub,gauge_neg]
      exact chain_mesh N (point P k) (hC.2.1 i hi).1 h (hC.2.1 j hj).2 hpc width diamP
    · exact chain_mesh N (point P k) (hC.2.1 j hj).1 h (hC.2.1 i hi).2 hpc width diamP

end HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
