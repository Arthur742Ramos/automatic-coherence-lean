module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.RealizationSubcomplexEmbedding
public import AutomaticCoherence.FatStandardBlockNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- The dimensional skeleton as an actual simplicial subcomplex: all
simplices obtained via any operator from one of dimension at most n. -/
def nativeSkeleton (X : SSet.{u}) (n : Nat) : X.Subcomplex where
  obj a := {x | ∃ (k : Nat), k≤n ∧ ∃ (f : a.unop ⟶ mk k) (y : X.obj (op (mk k))),
    X.map f.op y=x}
  map {a b} g := by
    rintro x ⟨k,hk,f,y,rfl⟩
    refine ⟨k,hk,g.unop≫f,y,?_⟩
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

theorem nativeSkeleton_contains_nonDegenerate_iff (X : SSet.{u}) (n : Nat) {d : Nat}
    (x : X.nonDegenerate d) : x.val ∈ (X.nativeSkeleton n).obj (op (mk d)) ↔ d≤n := by
  constructor
  · rintro ⟨k,hk,f,y,e⟩
    letI : Mono f := X.mono_of_nonDegenerate x f y e
    exact (len_le_of_mono f).trans hk
  · intro h
    exact ⟨d,h,𝟙 _,x.val,by simp⟩

theorem nativeSkeleton_mem_of_epi_core (X : SSet.{u}) {n d k : Nat}
    (f : mk d ⟶ mk k) [Epi f] (y : X.nonDegenerate k) :
    X.map f.op y.val ∈ (X.nativeSkeleton n).obj (op (mk d)) ↔ k≤n := by
  constructor
  · intro h
    obtain ⟨⟨g,e⟩⟩ := isSplitEpi_of_epi f
    have p := (X.nativeSkeleton n).map g.op h
    change X.map g.op (X.map f.op y.val) ∈ (X.nativeSkeleton n).obj (op (mk k)) at p
    rw [←FunctorToTypes.map_comp_apply,←op_comp,e,op_id,FunctorToTypes.map_id_apply] at p
    exact (X.nativeSkeleton_contains_nonDegenerate_iff _ _).mp p
  · intro h
    exact ⟨k,h,f,y.val,rfl⟩

/-- A simplex at the next skeleton layer really has a unique
top-dimensional nondegenerate core and a unique degeneracy map.
There is no use of a monic appending inverse for the degenerate label. -/
theorem nextNativeSkeleton_core (X : SSet.{u}) {n d : Nat}
    (x : X.obj (op (mk d)))
    (hi : x ∈ (X.nativeSkeleton (n+1)).obj (op (mk d)))
    (lo : x ∉ (X.nativeSkeleton n).obj (op (mk d))) :
    ∃ (y : X.nonDegenerate (n+1)) (f : mk d ⟶ mk (n+1)),
      Epi f ∧ x=X.map f.op y.val ∧
      ∀ (z : X.nonDegenerate (n+1)) (g : mk d ⟶ mk (n+1)) [Epi g],
      x=X.map g.op z.val → y=z ∧ f=g := by
  obtain ⟨k,f,epi,y,e⟩ := X.exists_nonDegenerate x
  letI : Epi f := epi
  have H : k≤n+1 := (X.nativeSkeleton_mem_of_epi_core f y).mp (e ▸ hi)
  have L : ¬ k≤n := fun h => lo (e.symm ▸ (X.nativeSkeleton_mem_of_epi_core f y).mpr h)
  have E : k=n+1 := by omega
  subst k
  refine ⟨y,f,epi,e,?_⟩
  intro z g ig hu
  exact ⟨X.unique_nonDegenerate_simplex x f y e g z hu,X.unique_nonDegenerate_map x f y e g z hu⟩

def geometricNativeSkeleton (X : SSet.{u}) (n : Nat) : Set (SSet.nnToTop.obj X) :=
  Set.range (SSet.nnToTop.map (X.nativeSkeleton n).ι)

theorem geometricNativeSkeleton_closed (X : SSet.{u}) (n : Nat) :
    IsClosed (X.geometricNativeSkeleton n) :=
  ((X.nativeSkeleton n).realization_closedEmbedding).isClosed_range

theorem geometricNativeSkeleton_positive (X : SSet.{u}) {n d : Nat}
    (x : X.nonDegenerate d) (p : (mk d).toTopObj) (pos : ∀ j, 0<p.val j) :
    X.characteristicMapAt (mk d) x.val p ∈ X.geometricNativeSkeleton n ↔ d≤n := by
  constructor
  · intro h
    exact (X.nativeSkeleton_contains_nonDegenerate_iff n x).mp
      ((X.nativeSkeleton n).mem_of_characteristic_positive_in_range _ x.val p pos h)
  · intro bound
    have h := (X.nativeSkeleton_contains_nonDegenerate_iff n x).mpr bound
    refine ⟨(X.nativeSkeleton n).toSSet.characteristicMapAt (mk d) ⟨x.val,h⟩ p,?_⟩
    exact characteristicMapAt_map (X.nativeSkeleton n).ι (mk d) ⟨x.val,h⟩ p

end SSet
