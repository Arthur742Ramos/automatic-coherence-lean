module

public import Mathlib
public import AutomaticCoherence.EndpointConeGeometry

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Topology
open scoped unitInterval
namespace SSet.EndpointCone
open SimplexCategory unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- A literal singular (n+1)-simplex with initial vertex a and
constant entire opposite face b, at arbitrary points a,b. -/
def PinnedSimplex (n : ℕ) (a b : X) :=
  {F : C((mk (n+1)).toTopObj,X) //
    F (geometricVertex (mk (n+1)) 0)=a ∧
    ∀ z : (mk n).toTopObj, F (toTopMap (δ (0 : Fin (n+2))) z)=b}

noncomputable def toFamily {n : ℕ} {a b : X} (F : PinnedSimplex n a b) :
    C((mk n).toTopObj,_root_.Path a b) := by
  let K (z : (mk n).toTopObj) : _root_.Path a b :=
    ⟨F.val.comp ((cone n).comp ⟨fun t => (z,t),continuous_const.prodMk continuous_id⟩),
      by change F.val (cone n (z,0))=a; rw [cone_zero]; exact F.property.1,
      by change F.val (cone n (z,1))=b; rw [cone_one]; exact F.property.2 z⟩
  refine ⟨K,Path.continuous_uncurry_iff.mp ?_⟩
  exact F.val.continuous.comp (cone n).continuous

@[simp] theorem toFamily_eval {n : ℕ} {a b : X} (F : PinnedSimplex n a b)
    (z : (mk n).toTopObj) (t : I) : toFamily F z t=F.val (cone n (z,t)) := rfl

noncomputable def fromFamilyExact {n : ℕ} {a b : X} (G : C((mk n).toTopObj,_root_.Path a b)) :
    {F : PinnedSimplex n a b // ∀ z : (mk n).toTopObj × I, F.val (cone n z)=G z.1 z.2} := by
  let dec (x : (mk (n+1)).toTopObj) := (cone_surjective n x).choose
  have right (x : (mk (n+1)).toTopObj) : cone n (dec x)=x := (cone_surjective n x).choose_spec
  let out (x : (mk (n+1)).toTopObj) := G (dec x).1 (dec x).2
  have eval (p : (mk n).toTopObj × I) : out (cone n p)=G p.1 p.2 := by
    rcases cone_fibres n _ _ (right (cone n p)) with h|⟨h₁,h₂⟩
    · unfold out; rw [h]
    · unfold out; rw [h₁,h₂,(G _).source,(G _).source]
  have co : Continuous out := (cone_quotient n).continuous_iff.mpr <| by
    have e : out ∘ cone n=fun p => G p.1 p.2 := funext eval
    rw [e]
    exact Path.continuous_uncurry_iff.mpr G.continuous
  refine ⟨⟨⟨out,co⟩,?_,?_⟩,eval⟩
  · let q := geometricVertex (mk n) 0
    change out (geometricVertex (mk (n+1)) 0)=a
    rw [←cone_zero n q, eval]
    exact (G q).source
  · intro q
    change out (toTopMap (δ (0 : Fin (n+2))) q)=b
    rw [←cone_one n q,eval]
    exact (G q).target

noncomputable def fromFamily {n : ℕ} {a b : X} (G : C((mk n).toTopObj,_root_.Path a b)) :
    PinnedSimplex n a b := (fromFamilyExact G).val

@[simp] theorem fromFamily_eval {n : ℕ} {a b : X} (G : C((mk n).toTopObj,_root_.Path a b))
    (p : (mk n).toTopObj × I) : (fromFamily G).val (cone n p)=G p.1 p.2 :=
  (fromFamilyExact G).property p

/-- The all-degree exponential-law/quotient cone correspondence,
with the genuine compact-open topology on paths and arbitrary fixed
geometric endpoints. -/
noncomputable def familyEquiv (n : ℕ) (a b : X) :
    PinnedSimplex n a b ≃ C((mk n).toTopObj,_root_.Path a b) where
  toFun := toFamily
  invFun := fromFamily
  left_inv F := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    obtain ⟨w,rfl⟩ := cone_surjective n x
    rw [fromFamily_eval]
    rfl
  right_inv G := by
    apply ContinuousMap.ext
    intro x
    apply _root_.Path.ext
    funext t
    exact fromFamily_eval G (x,t)

end SSet.EndpointCone
