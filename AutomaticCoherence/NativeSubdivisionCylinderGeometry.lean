module

public import Mathlib
public import AutomaticCoherence.NativeExactGridPrismExtension

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder
universe u
variable {P : Type} [LinearOrder P]

abbrev FaceVertex (P : Type) := {T : Finset P // T.Nonempty}

inductive Vertex (P : Type) where
| bottom : FaceVertex P → Vertex P
| top : P → Vertex P

def below : Vertex P → Vertex P → Prop
| .bottom a,.bottom b => a.val⊆b.val
| .bottom a,.top b => ∀ i∈a.val, i ≤ b
| .top _,.bottom _ => False
| .top a,.top b => a ≤ b

instance : PartialOrder (Vertex P) where
  le := below
  le_refl a := by cases a <;> first | (exact le_rfl) | (exact Finset.Subset.rfl)
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> first
      | (exact False.elim hab)
      | (exact False.elim hbc)
      | (exact hab.trans hbc)
      | (exact fun i hi => hbc i (hab hi))
      | (exact fun i hi => (hab i hi).trans hbc)
  le_antisymm a b hab hba := by
    cases a <;> cases b
    · exact congrArg Vertex.bottom (Subtype.ext (Finset.Subset.antisymm hab hba))
    · exact False.elim hba
    · exact False.elim hab
    · exact congrArg Vertex.top (le_antisymm hab hba)

def footprint : Vertex P → Finset P
| .bottom a => a.val
| .top a => {a}

omit [LinearOrder P] in
theorem footprint_nonempty (p : Vertex P) : (footprint p).Nonempty := by
  cases p
  · exact Subtype.property _
  · exact Finset.singleton_nonempty _

def lastVertex : Vertex P →o P where
  toFun p := (footprint p).max' (footprint_nonempty p)
  monotone' := by
    intro a b h
    cases a <;> cases b
    · exact Finset.le_max' _ _ (h (Finset.max'_mem _ _))
    · rename_i F b
      change F.val.max' F.property ≤ ({b} : Finset P).max' _
      rw [Finset.max'_singleton]
      exact h _ (Finset.max'_mem _ _)
    · exact False.elim h
    · simp only [footprint, Finset.max'_singleton]; exact h

def bottomEmbedding : FaceVertex P →o Vertex P :=
  ⟨Vertex.bottom,fun _ _ h => h⟩

def topEmbedding : P →o Vertex P :=
  ⟨Vertex.top,fun _ _ h => h⟩

/-- Entire literal old source support contributed by all lower and upper
slots. Lower slots retain every vertex of their source face. -/
noncomputable def support {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex P)).obj a) : Finset P := by
  classical
  exact Finset.univ.biUnion (fun i => footprint (p.down i))

theorem mem_support {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex P)).obj a) (x : P) :
    x∈support p ↔ ∃ i, x∈footprint (p.down i) := by
  classical
  simp [support]

theorem support_precompose {a b : SimplexCategoryᵒᵖ} (f : a⟶b)
    (p : (orderedNerve.{u} (Vertex P)).obj a) :
    support ((orderedNerve (Vertex P)).map f p)⊆support p := by
  intro x h
  obtain ⟨i,hi⟩ := (mem_support _ _).mp h
  exact (mem_support _ _).mpr ⟨f.unop.toOrderHom i,hi⟩

theorem support_nonempty {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex P)).obj a) : (support p).Nonempty := by
  obtain ⟨x,hx⟩ := footprint_nonempty (p.down 0)
  exact ⟨x,(mem_support p x).mpr ⟨0,hx⟩⟩

end SSet.NativeSubdivisionCylinder
