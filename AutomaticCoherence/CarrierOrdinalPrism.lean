module

public import Mathlib
public import AutomaticCoherence.ExactShellVertexSupport

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

/-- The nerve of an ordered source after universe lifting the literal
monotone ordinal lists. This concrete form makes carrier and boundary
equations explicit. -/
def orderedNerve (P : Type) [PartialOrder P] : SSet.{u} where
  obj a := ULift.{u} (Fin (a.unop.len+1) →o P)
  map f := ↾fun x => ULift.up (x.down.comp f.unop.toOrderHom)
  map_id _ := by ext p; rfl
  map_comp _ _ := by ext p; rfl

def orderedNerveMap {P Q : Type} [PartialOrder P] [PartialOrder Q] (f : P→o Q) :
    orderedNerve.{u} P ⟶ orderedNerve.{u} Q where
  app _ := ↾fun p => ULift.up (f.comp p.down)
  naturality _ _ _ := rfl

/-- Every image-value of this prism lies in the actual original
carrier. No common grid order between the two labelings is required. -/
structure OrdinalCarrierData (P : Type) [PartialOrder P] (m : Nat) where
  carrier : P → Finset (Fin (m+2))
  nonempty : ∀ p, (carrier p).Nonempty
  mono : Monotone carrier
  proper : ∀ p, ∃ j, j∉carrier p
  initialLabel : P →o Fin (m+2)
  initial_mem : ∀ p, initialLabel p∈carrier p

namespace OrdinalCarrierData
variable {P : Type} [PartialOrder P] {m : Nat} (D : OrdinalCarrierData P m)

noncomputable def canonicalLabel : P →o Fin (m+2) where
  toFun p := (D.carrier p).max' (D.nonempty p)
  monotone' := fun _ _ h => Finset.max'_le _ _ _ (fun _ hx =>
    Finset.le_max' _ _ (D.mono h hx))

theorem initial_le_canonical (a : P) : D.initialLabel a ≤ D.canonicalLabel a :=
  Finset.le_max' _ _ (D.initial_mem a)

private noncomputable def prismValue (p : P × Fin 2) : Fin (m+2) :=
  if p.2=0 then D.initialLabel p.1 else D.canonicalLabel p.1

private theorem prismValue_mem (p : P × Fin 2) : D.prismValue p ∈ D.carrier p.1 := by
  unfold prismValue
  split
  · exact D.initial_mem _
  · exact Finset.max'_mem (D.carrier p.1) (D.nonempty p.1)

private theorem prismValue_mono : Monotone D.prismValue := by
  intro a b le
  unfold prismValue
  by_cases ah : a.2=0 <;> by_cases bh : b.2=0
  · rw [if_pos ah,if_pos bh]
    exact D.initialLabel.monotone le.1
  · rw [if_pos ah,if_neg bh]
    exact (D.initial_le_canonical a.1).trans (D.canonicalLabel.monotone le.1)
  · have z : a.2=0 := le_antisymm (bh ▸ le.2) (Fin.zero_le _)
    exact False.elim (ah z)
  · rw [if_neg ah,if_neg bh]
    exact D.canonicalLabel.monotone le.1

/-- Actual natural simplicial map on the carrier prism, landing in the
literal standard boundary because the entire original maximal carrier
for each input flag omits a real original vertex. -/
noncomputable def standardBoundaryPrism :
    orderedNerve.{u} (P × Fin 2) ⟶ (SSet.boundary.{u} (m+1)).toSSet where
  app a := ↾fun p => ⟨stdSimplex.objMk ⟨D.prismValue ∘ p.down,D.prismValue_mono.comp p.down.monotone⟩,by
    obtain ⟨j,hj⟩ := D.proper (p.down (Fin.last a.unop.len)).1
    intro surj
    obtain ⟨i,hi⟩ := surj j
    change D.prismValue (p.down i)=j at hi
    exact hj (hi ▸ D.mono (p.down.monotone (Fin.le_last i)).1 (D.prismValue_mem _))⟩
  naturality _ _ _ := rfl

def endpoint (t : Fin 2) : orderedNerve.{u} P ⟶ orderedNerve.{u} (P × Fin 2) :=
  orderedNerveMap ⟨fun p => (p,t),fun _ _ h => ⟨h,le_rfl⟩⟩

theorem standardBoundaryPrism_app_initial {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} P).obj a) (j : Fin (a.unop.len+1)) :
    (stdSimplex.objEquiv ((D.standardBoundaryPrism.app a
        ((endpoint (P := P) 0).app a p)).val)).toOrderHom j = D.initialLabel (p.down j) := by
  change D.prismValue (p.down j,0)=_
  simp [prismValue]

theorem standardBoundaryPrism_app_canonical {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} P).obj a) (j : Fin (a.unop.len+1)) :
    (stdSimplex.objEquiv ((D.standardBoundaryPrism.app a
        ((endpoint (P := P) 1).app a p)).val)).toOrderHom j = D.canonicalLabel (p.down j) := by
  change D.prismValue (p.down j,1)=_
  simp [prismValue]

/-- Every prism vertex lies in the exact carrier of its own source
face, not merely in some containing original facet. -/
theorem standardBoundaryPrism_app_mem {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P × Fin 2)).obj a) (j : Fin (a.unop.len+1)) :
    (stdSimplex.objEquiv ((D.standardBoundaryPrism.app a p).val)).toOrderHom j ∈
      D.carrier (p.down j).1 :=
  D.prismValue_mem _

end OrdinalCarrierData
end SSet
