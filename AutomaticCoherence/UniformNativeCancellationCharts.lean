module

public import AutomaticCoherence.UniformNativeCancellationPairs
public import Mathlib

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder.Uniform
open SimplexCategory
universe u
variable {n : Nat}
noncomputable local instance instUniformNativeCancellationChartsDecEqV : DecidableEq (V n) := Classical.decEq _

noncomputable def vertices {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (V n)).obj a) : Finset (V n) := Finset.univ.image p.down

theorem vertices_map {a b : SimplexCategoryᵒᵖ} (f : a⟶b)
    (p : (orderedNerve.{u} (V n)).obj a) :
    vertices ((orderedNerve.{u} (V n)).map f p)⊆vertices p := by
  intro x hx
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨f.unop.toOrderHom i,Finset.mem_univ _,e⟩

theorem vertices_chain {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (V n)).obj a) : Chain (vertices p) := by
  intro x y hx hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact (le_total i j).imp (fun h => p.down.monotone h) (fun h => p.down.monotone h)

noncomputable def chainOrder (S : Finset (V n)) (c : Chain S) : LinearOrder ↥S where
  __ := (inferInstance : PartialOrder ↥S)
  le_total a b := c a.property b.property
  toDecidableLE _ _ := Classical.propDecidable _

noncomputable def chainEnumerate (S : Finset (V n)) (c : Chain S) {d : Nat}
    (e : S.card=d+1) :
    letI := chainOrder S c
    Fin (d+1) ≃o ↥S :=
  letI := chainOrder S c
  Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe S ▸ e)

noncomputable def chainLabel (S : Finset (V n)) (c : Chain S) {d : Nat}
    (e : S.card=d+1) : Fin (d+1) →o V n where
  toFun i := (chainEnumerate S c e i).val
  monotone' _ _ h := (chainEnumerate S c e).monotone h

theorem chainLabel_inj (S : Finset (V n)) (c : Chain S) {d : Nat}
    (e : S.card=d+1) : Function.Injective (chainLabel S c e) := by
  intro a b h
  exact (chainEnumerate S c e).injective (Subtype.ext h)

theorem chainLabel_range (S : Finset (V n)) (c : Chain S) {d : Nat}
    (e : S.card=d+1) (v : V n) : v∈S ↔ ∃ i, chainLabel S c e i=v := by
  refine ⟨fun h => ?_,?_⟩
  · exact ⟨(chainEnumerate S c e).symm ⟨v,h⟩,
      congrArg Subtype.val ((chainEnumerate S c e).apply_symm_apply ⟨v,h⟩)⟩
  · rintro ⟨i,rfl⟩
    exact (chainEnumerate S c e i).property

noncomputable def ordinalChart {d : Nat} (f : Fin (d+1) →o V n) :
    Δ[d]⟶orderedNerve.{u} (V n) where
  app _ := ↾fun p => ULift.up (f.comp (stdSimplex.objEquiv p).toOrderHom)
  naturality _ _ _ := rfl

theorem ordinalChart_inj {d : Nat} (f : Fin (d+1) →o V n) (inj : Function.Injective f) :
    ∀ a, Function.Injective ((ordinalChart.{u} f).app a) := by
  intro a p q e
  apply stdSimplex.objEquiv.injective
  apply Hom.ext; apply OrderHom.ext; funext j
  exact inj (congrFun (congrArg (fun (x : (orderedNerve.{u} (V n)).obj a) =>
    (x.down : Fin (a.unop.len+1)→V n)) e) j)

theorem ordinalChart_support {d : Nat} (f : Fin (d+1) →o V n)
    {a : SimplexCategoryᵒᵖ} (p : (Δ[d] : SSet.{u}).obj a) :
    vertices ((ordinalChart f).app a p) =
      (Finset.univ.image (stdSimplex.objEquiv p).toOrderHom).image f := by
  rw [Finset.image_image]; rfl

theorem ordinalChart_range {d : Nat} (f : Fin (d+1) →o V n) (inj : Function.Injective f)
    {a : SimplexCategoryᵒᵖ} (p : (orderedNerve.{u} (V n)).obj a) :
    p∈(SSet.Subcomplex.range (ordinalChart f)).obj a ↔
      ∀ y∈vertices p, ∃ i, f i=y := by
  change p∈Set.range ((ordinalChart f).app a) ↔ _
  constructor
  · rintro ⟨q,rfl⟩ y hy
    rw [ordinalChart_support] at hy
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hy
    exact ⟨i,eq⟩
  · intro F
    have data (i : Fin (a.unop.len+1)) : ∃ j, f j=p.down i :=
      F _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    let g := fun i => (data i).choose
    have ge i : f (g i)=p.down i := (data i).choose_spec
    have mono : Monotone g := by
      intro i j ij
      apply le_of_not_gt
      intro ji
      have t := f.monotone ji.le
      have e := le_antisymm t (by rw [ge,ge]; exact p.down.monotone ij)
      exact (ne_of_lt ji) (inj e)
    let h : a.unop⟶mk d := Hom.mk ⟨g,mono⟩
    refine ⟨stdSimplex.objEquiv.symm h,?_⟩
    change ULift.up (f.comp (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm h)).toOrderHom)=p
    rw [Equiv.apply_symm_apply]
    apply ULift.ext; apply OrderHom.ext; funext i
    exact ge i

theorem relative_facet_exact {d : Nat} (f : Fin (d+2) →o V n)
    (G : Finset (V n)→Prop) (down : ∀ ⦃S T⦄, S⊆T → G T → G S)
    {i : Fin (d+2)}
    (yes : ∀ j, j≠i → G ((Finset.univ.erase j).image f))
    (no : ¬G ((Finset.univ.erase i).image f))
    (a : SimplexCategoryᵒᵖ) (q : (Δ[d+1] : SSet.{u}).obj a) :
    G (vertices ((ordinalChart f).app a q)) ↔ q∈(SSet.horn (d+1) i).obj a := by
  rw [ordinalChart_support,OrderedCylinderCertificate.hornSlots]
  let g := (stdSimplex.objEquiv q).toOrderHom
  change G ((Finset.univ.image g).image f) ↔ ∃ j,j≠i ∧ ∀ k,g k≠j
  constructor
  · intro h
    by_contra bad
    push_neg at bad
    apply no
    apply down _ h
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,hk⟩ := bad j (Finset.mem_erase.mp hj).1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩,rfl⟩
  · rintro ⟨j,ji,miss⟩
    apply down _ (yes j ji)
    apply Finset.image_subset_image
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨miss k,Finset.mem_univ _⟩

end SSet.NativeSubdivisionCylinder.Uniform
