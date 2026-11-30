module

public import Mathlib
public import AutomaticCoherence.SimplexFacetLoopStrictification

@[expose] public section

open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval FacetLoopStrictification
universe u
namespace FacetTracked

variable {n : Nat} {Y : Type u} [TopologicalSpace Y]

structure Map (shell : C(A n,Y)) where
  whole : C(P n,Y)
  boundary : C(A n,A n)
  marked : ∀ x : A n, whole x.val=shell (boundary x)
  facetwise : ∀ (x : A n) i, x.val.val i=0 → (boundary x).val.val i=0

variable {shell : C(A n,Y)}

structure Track (a b : Map shell) where
  whole : a.whole.Homotopy b.whole
  boundary : a.boundary.Homotopy b.boundary
  marked : ∀ t (x : A n), whole (t,x.val)=shell (boundary (t,x))
  facetwise : ∀ t (x : A n) i, x.val.val i=0 → (boundary (t,x)).val.val i=0

namespace Track
variable {a b c : Map shell}

noncomputable def refl (a : Map shell) : Track a a where
  whole := ContinuousMap.Homotopy.refl _
  boundary := ContinuousMap.Homotopy.refl _
  marked := fun _ x => a.marked x
  facetwise := fun _ x i h => a.facetwise x i h

noncomputable def trans (H : Track a b) (K : Track b c) : Track a c where
  whole := H.whole.trans K.whole
  boundary := H.boundary.trans K.boundary
  marked := by
    intro t x
    simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact H.marked _ x
    · exact K.marked _ x
  facetwise := by
    intro t x i h
    simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact H.facetwise _ x i h
    · exact K.facetwise _ x i h

/-- This is a strict relative comparison once both side coordinates
are literal identities. No boundary reparametrization remains. -/
theorem relative (H : Track a b) (ha : ∀ x : A n, a.boundary x=x)
    (hb : ∀ x : A n, b.boundary x=x) :
    Nonempty (a.whole.HomotopyRel b.whole (A n)) := by
  let L : C(I × A n,P n) := ⟨fun z => (H.boundary z).val,
    continuous_subtype_val.comp H.boundary.continuous⟩
  exact FacetLoopStrictification.strictify L H.facetwise H.whole shell
    (fun x => by change (H.boundary (0,x)).val=x.val; rw [H.boundary.apply_zero,ha])
    (fun x => by change (H.boundary (1,x)).val=x.val; rw [H.boundary.apply_one,hb])
    (fun t x => H.marked t x)

end Track

/-- A geometric reparametrization preserves each original face,
not just their union. -/
structure Reparam (n : Nat) where
  whole : C(P n,P n)
  facetwise : ∀ x : P n, ∀ i, x.val i=0 → (whole x).val i=0

namespace Reparam

def identity (n : Nat) : Reparam n :=
  ⟨ContinuousMap.id _,fun _ _ h => h⟩

noncomputable def boundary (r : Reparam n) : C(A n,A n) := by
  have h (x : A n) : r.whole x.val∈A n := by
    obtain ⟨i,hi⟩ := x.property
    exact ⟨i,r.facetwise x.val i hi⟩
  exact ⟨fun x => ⟨r.whole x.val,h x⟩,
    (r.whole.continuous.comp continuous_subtype_val).subtype_mk h⟩

noncomputable def reparametrize (a : Map shell) (r : Reparam n) : Map shell where
  whole := a.whole.comp r.whole
  boundary := a.boundary.comp r.boundary
  marked x := a.marked (r.boundary x)
  facetwise x i hx := a.facetwise (r.boundary x) i (r.facetwise _ _ hx)

private theorem blend_facetwise (a b : Reparam n) (t : I) (x : P n)
    (i : Fin (n+1)) (hx : x.val i=0) :
    (mix (SimplexCategory.mk n) t (a.whole x) (b.whole x)).val i=0 := by
  change toNNReal (symm t)*(a.whole x).val i+toNNReal t*(b.whole x).val i=0
  rw [a.facetwise _ _ hx,b.facetwise _ _ hx]
  simp

/-- Linear change of geometric parameter remains a true track in all
marked facets, even at an intersection of several distinct faces. -/
noncomputable def interpolate (a : Map shell) (r s : Reparam n) :
    Track (reparametrize a r) (reparametrize a s) := by
  let C : C(I × P n,P n) :=
    ⟨fun z => mix (SimplexCategory.mk n) z.1 (r.whole z.2) (s.whole z.2),
    (continuous_mix _).comp (continuous_fst.prodMk
      ((r.whole.continuous.comp continuous_snd).prodMk (s.whole.continuous.comp continuous_snd)))⟩
  have bm (z : I × A n) : C (z.1,z.2.val)∈A n := by
    obtain ⟨i,hi⟩ := z.2.property
    exact ⟨i,blend_facetwise r s z.1 z.2.val i hi⟩
  let B : C(I × A n,A n) :=
    ⟨fun z => ⟨C (z.1,z.2.val),bm z⟩,
      (C.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk bm⟩
  have C0 (x : P n) : C (0,x)=r.whole x := mix_zero _ _ _
  have C1 (x : P n) : C (1,x)=s.whole x := mix_one _ _ _
  have B0 (x : A n) : B (0,x)=r.boundary x := Subtype.ext (C0 x.val)
  have B1 (x : A n) : B (1,x)=s.boundary x := Subtype.ext (C1 x.val)
  refine ⟨⟨a.whole.comp C,fun x => congrArg a.whole (C0 x),fun x => congrArg a.whole (C1 x)⟩,
    ⟨a.boundary.comp B,fun x => congrArg a.boundary (B0 x),fun x => congrArg a.boundary (B1 x)⟩,
    ?_,?_⟩
  · intro t x
    exact a.marked (B (t,x))
  · intro t x i h
    exact a.facetwise (B (t,x)) i (blend_facetwise r s t x.val i h)

/-- Pull a tracked homotopy back along any map that preserves all
the named original facets, without losing the lifted path on the side. -/
noncomputable def pullTrack {a b : Map shell} (H : Track a b) (r : Reparam n) :
    Track (reparametrize a r) (reparametrize b r) where
  whole := H.whole.compContinuousMap r.whole
  boundary := H.boundary.compContinuousMap r.boundary
  marked t x := H.marked t (r.boundary x)
  facetwise t x i h := H.facetwise t (r.boundary x) i (r.facetwise _ _ h)

theorem reparametrize_identity (a : Map shell) :
    reparametrize a (identity n)=a := by
  cases a with
  | mk whole side mark facet =>
    congr 1

end Reparam
end FacetTracked
end SSet
