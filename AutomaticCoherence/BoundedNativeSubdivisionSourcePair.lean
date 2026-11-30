module

public import Mathlib
public import AutomaticCoherence.NativeSubdivisionCylinderPullback
public import AutomaticCoherence.SimplicialFiniteSupportGluing

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder
universe u
variable {P : Type} [LinearOrder P]

/-- An actual finite-dimensional ordered abstract simplicial pair.
Both conditions are on literal vertex sets, not on abstract cell tags. -/
structure BoundedSourcePair (P : Type) where
  allowed : Finset P → Prop
  marked : Finset P → Prop
  allowed_down : ∀ {A B}, allowed B → A⊆B → allowed A
  marked_down : ∀ {A B}, marked B → A⊆B → marked A
  bound : Nat
  dimension : ∀ A, allowed A → A.card ≤ bound

namespace BoundedSourcePair
variable (C : BoundedSourcePair P)

def cylinder : (orderedNerve.{u} (Vertex P)).Subcomplex where
  obj _ := {p | C.allowed (support p)}
  map e p h := C.allowed_down h (support_precompose e p)

noncomputable def datum : SimplicialFiniteSupportGluing.Datum P C.cylinder.toSSet :=
  ⟨fun _ p => support p.val,fun e p => support_precompose e p.val⟩

def old : C.cylinder.toSSet.Subcomplex where
  obj _ := {p | (∀ i, IsBottom (p.val.down i)) ∨ C.marked (support p.val)}
  map e p h := by
    rcases h with bottom | marked
    · exact Or.inl (fun i => bottom (e.unop.toOrderHom i))
    · exact Or.inr (C.marked_down marked (support_precompose e p.val))

theorem layer_bound : C.datum.layer C.old C.bound=⊤ := by
  ext a p
  change (_ ∨ (support p.val).card ≤ C.bound) ↔ True
  exact ⟨fun _ => trivial,fun _ => Or.inr (C.dimension _ p.property)⟩

theorem layer0 : C.datum.layer C.old 0=C.old :=
  C.datum.layer_zero C.old (fun _ p => support_nonempty p.val)

theorem new_support {n : Nat} {T : Finset P} (new : C.datum.NewCell C.old n T) :
    T.card=n+1 ∧ C.allowed T ∧ ¬C.marked T := by
  obtain ⟨card,a,p,e,hold⟩ := SimplicialFiniteSupportGluing.Datum.new_not_old new
  change support p.val=T at e
  exact ⟨card,e ▸ p.property,fun hm => hold (Or.inr (e.symm ▸ hm))⟩

def indexedFace {n : Nat} (T : Finset P) (h : T.card=n+1) : Fin (n+1) ↪o P where
  toFun i := (T.orderIsoOfFin h i).val
  inj' := fun _ _ e => (T.orderIsoOfFin h).injective (Subtype.ext e)
  map_rel_iff' := by
    intro a b
    change T.orderIsoOfFin h a ≤ T.orderIsoOfFin h b ↔ a ≤ b
    exact (T.orderIsoOfFin h).le_iff_le

theorem indexedFace_range {n : Nat} (T : Finset P) (h : T.card=n+1) (x : P) :
    x∈Set.range (indexedFace T h) ↔ x∈T := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (T.orderIsoOfFin h i).property
  · intro hx
    exact ⟨(T.orderIsoOfFin h).symm ⟨x,hx⟩,
      congrArg Subtype.val ((T.orderIsoOfFin h).apply_symm_apply _)⟩

theorem relabelWithin {n : Nat} (T : Finset P) (h : T.card=n+1)
    {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (Vertex (Fin (n+1)))).obj a) :
    support ((orderedNerveMap (relabelVertex (indexedFace T h))).app a p)⊆T := by
  rw [relabel_support]
  intro x hz
  obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hz
  exact (indexedFace_range T h x).mp ⟨i,eq⟩

def chart {n : Nat} {T : Finset P} (h : T.card=n+1) (valid : C.allowed T) :
    orderedNerve.{u} (Vertex (Fin (n+1))) ⟶ (C.datum.cell T).toSSet where
  app a := ↾fun p => ⟨⟨(orderedNerveMap (relabelVertex (indexedFace T h))).app a p,
    C.allowed_down valid (relabelWithin T h p)⟩,relabelWithin T h p⟩
  naturality _ _ _ := rfl

noncomputable def chartInverse {n : Nat} {T : Finset P} (h : T.card=n+1) :
    (C.datum.cell T).toSSet ⟶ orderedNerve.{u} (Vertex (Fin (n+1))) where
  app a := ↾fun p => literalPullback (indexedFace T h) p.val.val
    (fun x hx => (indexedFace_range T h x).mpr (p.property hx))
  naturality := by
    intro a b e
    ext p : 3
    exact (literalPullback_natural (indexedFace T h) e p.val.val
      (fun x hx => (indexedFace_range T h x).mpr (p.property hx))).symm

theorem chart_inverse {n : Nat} {T : Finset P} (h : T.card=n+1) (valid : C.allowed T)
    {a : SimplexCategoryᵒᵖ} (p : (C.datum.cell T).toSSet.obj a) :
    (C.chart h valid).app a ((C.chartInverse h).app a p)=p := by
  apply Subtype.ext
  apply Subtype.ext
  exact literalPullback_right (indexedFace T h) p.val.val
    (fun x hx => (indexedFace_range T h x).mpr (p.property hx))

end BoundedSourcePair
end SSet.NativeSubdivisionCylinder
