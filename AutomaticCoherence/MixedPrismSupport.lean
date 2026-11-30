module

public import Mathlib
public import AutomaticCoherence.NativeOrdinaryPrismHorn

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.MixedPrism
open NativeOrdinaryPrism
universe u

def vertices {n : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (P n)).obj a) : Finset (P n) :=
  Finset.univ.image p.down

theorem vertices_map {n : Nat} {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (p : (orderedNerve.{u} (P n)).obj a) :
    vertices ((orderedNerve.{u} (P n)).map f p) ⊆ vertices p := by
  intro x hx
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨f.unop.toOrderHom i,Finset.mem_univ _,e⟩

def supportComplex {n : Nat} (good : Finset (P n) → Prop)
    (mono : ∀ ⦃s t⦄, s ⊆ t → good t → good s) :
    (orderedNerve.{u} (P n)).Subcomplex where
  obj _ := {p | good (vertices p)}
  map f p h := mono (vertices_map f p) h

def ordinalChart {n d : Nat} (labels : Fin (d+1) → P n) (mon : Monotone labels) :
    Δ[d] ⟶ orderedNerve.{u} (P n) where
  app _ := ↾fun q => ULift.up ((⟨labels,mon⟩ : Fin (d+1) →o P n).comp
    (stdSimplex.objEquiv q).toOrderHom)
  naturality _ _ _ := rfl

theorem ordinalChart_inj {n d : Nat} {labels : Fin (d+1) → P n} {mon : Monotone labels}
    (inj : Function.Injective labels) :
    ∀ a, Function.Injective ((ordinalChart.{u} labels mon).app a) := by
  intro a p q e
  apply stdSimplex.objEquiv.injective
  ext i
  apply congrArg (fun z : Fin (d+1) => z.val)
  apply inj
  exact congrFun (congrArg (fun (x : (orderedNerve.{u} (P n)).obj a) =>
    (x.down : Fin (a.unop.len+1) → P n)) e) i

theorem ordinalChart_vertices {n d : Nat} (labels : Fin (d+1) → P n) (mon : Monotone labels)
    {a : SimplexCategoryᵒᵖ} (q : (Δ[d] : SSet.{u}).obj a) :
    vertices ((ordinalChart labels mon).app a q) =
      (Finset.univ.image (stdSimplex.objEquiv q).toOrderHom).image labels := by
  rw [Finset.image_image]
  rfl

theorem support_horn {n d : Nat} {labels : Fin (d+2) → P n} {mon : Monotone labels}
    {missing : Fin (d+2)}
    {good : Finset (P n) → Prop} (down : ∀ ⦃s t⦄, s ⊆ t → good t → good s)
    (inOld : ∀ i, i ≠ missing → good ((Finset.univ.erase i).image labels))
    (notOld : ¬good ((Finset.univ.erase missing).image labels))
    (a : SimplexCategoryᵒᵖ) (q : (Δ[d+1] : SSet.{u}).obj a) :
    (ordinalChart labels mon).app a q ∈ (supportComplex good down).obj a ↔
      q ∈ (SSet.horn (d+1) missing).obj a := by
  change good (vertices ((ordinalChart labels mon).app a q)) ↔ _
  rw [ordinalChart_vertices,OrderedCylinderCertificate.hornSlots]
  let f := (stdSimplex.objEquiv q).toOrderHom
  change good ((Finset.univ.image f).image labels) ↔ ∃ j, j ≠ missing ∧ ∀ i, f i ≠ j
  constructor
  · intro h
    by_contra bad
    push_neg at bad
    apply notOld
    apply down _ h
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have jne := (Finset.mem_erase.mp hj).1
    obtain ⟨i,hi⟩ := bad j jne
    exact Finset.mem_image.mpr ⟨j,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩,rfl⟩
  · rintro ⟨j,jne,miss⟩
    apply down _ (inOld j jne)
    apply Finset.image_subset_image
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨miss i,Finset.mem_univ _⟩

end SSet.MixedPrism
