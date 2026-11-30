module

public import AutomaticCoherence.NativeOrdinaryPrismHorn
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeOrdinaryPrism
universe u
variable {P : Type} [PartialOrder P]

/-- Literal support of a projected simplex. Multiplicity and time tags
do not affect the attaching source face. -/
noncomputable def sourceSupport {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) : Finset P := by
  classical
  exact Finset.univ.image (fun i => (p.down i).1)

theorem sourceSupport_mem {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) (x : P) :
    x ∈ sourceSupport p ↔ ∃ i, (p.down i).1=x := by
  classical
  simp [sourceSupport]

theorem sourceSupport_nonempty {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) : (sourceSupport p).Nonempty :=
  ⟨(p.down 0).1,(sourceSupport_mem p _).mpr ⟨0,rfl⟩⟩

theorem sourceSupport_comp {a b : SimplexCategoryᵒᵖ} (f : a⟶b)
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) :
    sourceSupport ((orderedNerve (P×Fin 2)).map f p) ⊆ sourceSupport p := by
  intro x h
  obtain ⟨j,hj⟩ := (sourceSupport_mem _ _).mp h
  exact (sourceSupport_mem _ _).mpr ⟨f.unop.toOrderHom j,hj⟩

def IsChain (T : Finset P) : Prop :=
  ∀ x∈T, ∀ y∈T, x ≤ y ∨ y ≤ x

theorem sourceSupport_chain {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) : IsChain (sourceSupport p) := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := (sourceSupport_mem p x).mp hx
  obtain ⟨j,hj⟩ := (sourceSupport_mem p y).mp hy
  rw [←hi,←hj]
  exact (le_total i j).imp (fun h => (p.down.monotone h).1) (fun h => (p.down.monotone h).1)

/-- A partial order in which any two elements are comparable, as a linear order with the
same order relation (compatibility replacement for the removed Mathlib `linearOrderOfComprel`). -/
noncomputable abbrev linearOrderOfComprel {α : Type*} [inst : PartialOrder α]
    (h : ∀ a b : α, a ≤ b ∨ b ≤ a) : LinearOrder α :=
  { inst with le_total := h, toDecidableLE := Classical.decRel _ }

noncomputable def chainIso (T : Finset P) (h : IsChain T) :
    Fin T.card ≃o ↥T := by
  classical
  letI : LinearOrder ↥T := linearOrderOfComprel (fun a b => h a.val a.property b.val b.property)
  exact ((Finset.univ : Finset ↥T).orderIsoOfFin (by simp)).trans
    { toFun := Subtype.val
      invFun := fun a => ⟨a,Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

def includeChain (T : Finset P) : orderedNerve.{u} (↥T×Fin 2) ⟶ orderedNerve.{u} (P×Fin 2) :=
  orderedNerveMap ⟨fun p => (p.1.val,p.2),fun _ _ h => ⟨h.1,h.2⟩⟩

theorem includeChain_support (T : Finset P) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (↥T×Fin 2)).obj a) :
    sourceSupport ((includeChain T).app a p) ⊆ T := by
  intro x hx
  obtain ⟨j,hj⟩ := (sourceSupport_mem _ _).mp hx
  exact hj ▸ (p.down j).1.property

def restrictChain {T : Finset P} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) (h : sourceSupport p⊆T) :
    (orderedNerve.{u} (↥T×Fin 2)).obj a :=
  ULift.up ⟨fun j => (⟨(p.down j).1,h ((sourceSupport_mem p _).mpr ⟨j,rfl⟩)⟩,(p.down j).2),
    fun _ _ e => ⟨(p.down.monotone e).1,(p.down.monotone e).2⟩⟩

theorem include_restrictChain {T : Finset P} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) (h : sourceSupport p⊆T) :
    (includeChain T).app a (restrictChain p h)=p := rfl

theorem restrictChain_natural {T : Finset P} {a b : SimplexCategoryᵒᵖ} (f : a⟶b)
    (p : (orderedNerve.{u} (P×Fin 2)).obj a) (h : sourceSupport p⊆T) :
    (orderedNerve (↥T×Fin 2)).map f (restrictChain p h) =
      restrictChain ((orderedNerve (P×Fin 2)).map f p) ((sourceSupport_comp f p).trans h) := rfl

end SSet.NativeOrdinaryPrism
