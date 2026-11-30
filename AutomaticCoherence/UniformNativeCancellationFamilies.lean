module

public import Mathlib
public import AutomaticCoherence.UniformNativeCancellationPriority
public import AutomaticCoherence.UniformNativeCancellationCharts

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.Uniform
universe u
variable {n : Nat}
noncomputable local instance instUniformNativeCancellationFamiliesLocal1 : DecidableEq (V n) := Classical.decEq _
noncomputable local instance instUniformNativeCancellationFamiliesLocal2 : DecidableEq (Lower n) := Classical.decEq _

/-- Live simplices after the reverse collapse phase. The entire original
old subcomplex is present independently of the finite unmarked family. -/
def Good (R : Finset (Lower n)) (S : Finset (V n)) : Prop :=
  Old S ∨ ∃ A∈R, S=A.val ∨ S=A.upper

def Closed (R : Finset (Lower n)) : Prop :=
  ∀ ⦃S T⦄, S⊆T → Good R T → Good R S

def Minimal (R : Finset (Lower n)) (A : Lower n) : Prop :=
  ∀ B∈R, A.rank ≤ B.rank

theorem good_mono {R T : Finset (Lower n)} (h : R⊆T) {S : Finset (V n)} :
    Good R S → Good T S := by
  rintro (h' | ⟨A,hA,e⟩)
  · exact Or.inl h'
  · exact Or.inr ⟨A,h hA,e⟩

theorem good_owner {R : Finset (Lower n)} {S : Finset (V n)}
    (c : Chain S) (h : ¬Old S) : Good R S ↔ owner S c h∈R := by
  constructor
  · rintro (old|⟨A,m,sa|sa⟩)
    · exact False.elim (h old)
    · subst S
      simpa only [owner_lower] using m
    · subst S
      simpa only [owner_upper] using m
  · exact fun m => Or.inr ⟨_,m,owner_covers c h⟩

theorem good_lower {R : Finset (Lower n)} (A : Lower n) : Good R A.val ↔ A∈R := by
  rw [good_owner A.chain A.new,owner_lower]

theorem good_upper {R : Finset (Lower n)} (A : Lower n) : Good R A.upper ↔ A∈R := by
  rw [good_owner A.upper_chain A.upper_new,owner_upper]

theorem good_chain_new {R : Finset (Lower n)} {S : Finset (V n)}
    (g : Good R S) (h : ¬Old S) : Chain S := by
  rcases g with old|⟨A,_,e|e⟩
  · exact False.elim (h old)
  · exact e.symm ▸ A.chain
  · exact e.symm ▸ A.upper_chain

theorem unique_live_cofaces {R : Finset (Lower n)} (A : Lower n)
    (best : Minimal R A) {S : Finset (V n)} (g : Good R S) (sub : A.val⊆S) :
    S=A.val ∨ S=A.upper := by
  have ns : ¬Old S := fun o => A.new (old_down sub o)
  have chain := good_chain_new g ns
  have owns : owner S chain ns=A := by
    by_contra ne
    exact (not_lt_of_ge (best _ ((good_owner chain ns).mp g)))
      (strict_competing_coface_precedes A chain ns sub ne)
  simpa only [owns] using (owner_covers chain ns)

theorem one_step_differences {R : Finset (Lower n)} {A : Lower n} {S : Finset (V n)}
    (h : Good R S) (r : ¬ Good (R.erase A) S) : S=A.val ∨ S=A.upper := by
  rcases h with old|⟨B,hm,hB⟩
  · exact False.elim (r (Or.inl old))
  · by_cases e : B=A
    · exact e ▸ hB
    · exact False.elim (r (Or.inr ⟨B,Finset.mem_erase.mpr ⟨e,hm⟩,hB⟩))

theorem closed_erase {R : Finset (Lower n)} {A : Lower n}
    (c : Closed R) (m : Minimal R A) : Closed (R.erase A) := by
  intro S T st ht
  have ht' : Good R T := good_mono (Finset.erase_subset _ _) ht
  have hs := c st ht'
  by_contra absent
  have l : A.val⊆S := (one_step_differences hs absent).elim (fun e => e.symm ▸ Finset.Subset.rfl)
    (fun e => e.symm ▸ A.upper_subset)
  rcases unique_live_cofaces A m ht' (l.trans st) with ea|eb
  · have no : A∈R.erase A := (good_lower A).mp (ea ▸ ht)
    exact Finset.notMem_erase _ _ no
  · have no : A∈R.erase A := (good_upper A).mp (eb ▸ ht)
    exact Finset.notMem_erase _ _ no

theorem good_overlap_step {R : Finset (Lower n)} {A : Lower n} (ca : Closed R) (ma : A∈R)
    (S : Finset (V n)) : Good R S ↔ Good (R.erase A) S ∨ S⊆A.upper := by
  constructor
  · intro g
    by_cases alive : Good (R.erase A) S
    · exact Or.inl alive
    · rcases one_step_differences g alive with e|e
      · exact Or.inr (e.symm ▸ A.upper_subset)
      · exact Or.inr (e.symm ▸ Finset.Subset.rfl)
  · rintro (g|sub)
    · exact good_mono (Finset.erase_subset _ _) g
    · exact ca sub ((good_upper A).mpr ma)

def livingComplex (R : Finset (Lower n)) (c : Closed R) : (orderedNerve.{u} (V n)).Subcomplex where
  obj _ := {p | Good R (vertices p)}
  map f p h := c (vertices_map f p) h

theorem old_iff_native {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (V n)).obj a) :
    Old (vertices p) ↔ p∈(nativeOld n).obj a := by
  change ((∀ v∈vertices p, IsBottom v) ∨ ∃ i, i∉foot (vertices p)) ↔
    (∀ k, IsBottom (p.down k)) ∨ ∃ i, i∉support p
  have e : foot (vertices p)=support p := by
    ext i
    rw [mem_foot,mem_support]
    constructor
    · rintro ⟨v,hv,hi⟩
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨k,hi⟩
    · rintro ⟨k,hi⟩
      exact ⟨_,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,hi⟩
  rw [e]
  apply or_congr_left
  refine ⟨fun h k => h _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩),?_⟩
  intro h v hv
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
  exact h k

theorem empty_closed : Closed (∅ : Finset (Lower n)) := by
  intro S T st h
  rcases h with old|⟨A,hm,_⟩
  · exact Or.inl (old_down st old)
  · exact False.elim ((Finset.notMem_empty A) hm)

theorem living_empty :
    livingComplex.{u} (∅ : Finset (Lower n)) empty_closed = nativeOld n := by
  ext a p
  change Good (∅ : Finset (Lower n)) (vertices p) ↔ p∈(nativeOld n).obj a
  exact ⟨fun h => (old_iff_native p).mp (h.resolve_right (by simp)),fun h => Or.inl ((old_iff_native p).mpr h)⟩

end SSet.NativeSubdivisionCylinder.Uniform
