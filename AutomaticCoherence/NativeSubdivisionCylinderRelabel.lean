module

public import Mathlib
public import AutomaticCoherence.NativeSubdivisionCylinderLocal

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder
universe u
variable {P Q : Type} [LinearOrder P] [LinearOrder Q]

def relabelVertex (f : P ↪o Q) : Vertex P →o Vertex Q where
  toFun
    | .bottom F => .bottom ⟨F.val.map f.toEmbedding,F.property.map⟩
    | .top i => .top (f i)
  monotone' := by
    intro a b ab
    cases a <;> cases b
    · exact Finset.map_subset_map.mpr ab
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact f.monotone (ab i hi)
    · exact False.elim ab
    · exact f.monotone ab

theorem relabel_order_iff (f : P ↪o Q) {a b : Vertex P} :
    relabelVertex f a ≤ relabelVertex f b ↔ a ≤ b := by
  cases a <;> cases b
  · exact Finset.map_subset_map
  · constructor
    · intro h i hi
      exact f.le_iff_le.mp (h (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
    · intro h; exact (relabelVertex f).monotone h
  · rfl
  · exact f.le_iff_le

theorem relabel_inj (f : P ↪o Q) : Function.Injective (relabelVertex f) := by
  intro a b h
  exact le_antisymm ((relabel_order_iff f).mp h.le)
    ((relabel_order_iff f).mp h.ge)

theorem relabel_footprint (f : P ↪o Q) (v : Vertex P) :
    footprint (relabelVertex f v)=(footprint v).map f.toEmbedding := by
  cases v
  · rfl
  · simp [footprint,relabelVertex]

theorem relabel_bottom (f : P ↪o Q) (v : Vertex P) :
    IsBottom (relabelVertex f v) ↔ IsBottom v := by
  cases v <;> rfl

theorem relabel_support (f : P ↪o Q) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex P)).obj a) :
    support ((orderedNerveMap (relabelVertex f)).app a p)=
      (support p).map f.toEmbedding := by
  classical
  ext j
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (mem_support _ _).mp h
    change j∈footprint (relabelVertex f (p.down k)) at hk
    rw [relabel_footprint] at hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_map.mpr ⟨x,(mem_support _ _).mpr ⟨k,hx⟩,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨k,hk⟩ := (mem_support _ _).mp hx
    apply (mem_support _ _).mpr
    refine ⟨k,?_⟩
    change f x∈footprint (relabelVertex f (p.down k))
    rw [relabel_footprint]
    exact Finset.mem_map.mpr ⟨x,hk,rfl⟩

theorem relabelVert_exists (f : P ↪o Q) (q : Vertex Q)
    (h : ∀ x∈footprint q, x∈Set.range f) :
    ∃ p, relabelVertex f p=q := by
  cases q with
  | top j =>
    obtain ⟨i,hi⟩ := h j (Finset.mem_singleton_self _)
    exact ⟨.top i,congrArg Vertex.top hi⟩
  | bottom F =>
    classical
    have pre (x : ↥F.val) : ∃ a : P, f a=x.val := h x.val x.property
    let E : ↥F.val ↪ P :=
      ⟨fun x => (pre x).choose,fun a b e =>
        Subtype.ext ((pre a).choose_spec.symm.trans
          ((congrArg f e).trans (pre b).choose_spec))⟩
    let T := (Finset.univ : Finset ↥F.val).map E
    have nonempty : T.Nonempty := by
      obtain ⟨x,hx⟩ := F.property
      exact ⟨E ⟨x,hx⟩,Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩⟩
    refine ⟨.bottom ⟨T,nonempty⟩,congrArg Vertex.bottom (Subtype.ext ?_)⟩
    change T.map f.toEmbedding=F.val
    ext x
    simp only [T,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      have eq : f (E z)=z.val := (pre z).choose_spec
      change f (E z)∈F.val
      rw [eq]; exact z.property
    · intro hx
      exact ⟨E ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,(pre ⟨x,hx⟩).choose_spec⟩

end SSet.NativeSubdivisionCylinder
