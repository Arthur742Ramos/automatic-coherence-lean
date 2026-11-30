module

public import Mathlib
public import AutomaticCoherence.OrdinaryPathHomotopies

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
open scoped SSet.modelCategoryQuillen
universe u

def fromEmpty {X Y : SSet.{u}} : (⊥ : X.Subcomplex).toSSet⟶Y where
  app _ := ↾fun x => False.elim x.property
  naturality _ _ _ := by ext x; exact False.elim x.property

theorem fromEmpty_unique {X Y : SSet.{u}} (a b : (⊥:X.Subcomplex).toSSet⟶Y) : a=b := by
  apply NatTrans.ext; funext _; ext x; exact False.elim x.property

theorem lift_path_from_start {X K L : SSet.{u}} (p : K⟶L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (V : X⟶K) (W : X⟶pathObject L) (compat : V≫p=W≫eval L 0) :
    ∃ F : X⟶pathObject K, F≫eval K 0=V ∧ F≫pathObjectMap p=W := by
  obtain ⟨F,_,start,hover⟩ := extend_path_on_subcomplex_over (⊥ : X.Subcomplex) p horns
    fromEmpty V W (fromEmpty_unique _ _) (fromEmpty_unique _ _) compat
  exact ⟨F,start,hover⟩

/-- Model-free trivial fibration criterion. From the actual ordinary
simplicial homotopy inverse data, correct the inverse to a section,
then normalize its homotopy over the base; all standard boundaries lift. -/
theorem boundaries_of_homotopy_equivalence {K L : SSet.{u}} [SSet.KanComplex K] (p : K⟶L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (he : ordinaryHomotopyEquivalence p) (n : Nat) :
    HasLiftingProperty (SSet.boundary.{u} n).ι p := by
  obtain ⟨g,gp,⟨H,h0,h1⟩⟩ := he
  obtain ⟨F,f0,hover⟩ := lift_path_from_start p horns g H h0.symm
  let s := F≫eval K 1
  have strict : s≫p=𝟙 _ := by
    dsimp [s]
    rw [Category.assoc,←eval_post,←Category.assoc,hover,h1]
  have gs : OrdinaryHomotopic g s := ⟨F,f0,rfl⟩
  obtain ⟨G,left,right⟩ := (gs.symm.pre p).trans gp
  exact boundary_lifts_of_section_homotopy p horns s strict G left right n

theorem section_of_boundary_rlp {K L : SSet.{u}} (p : K⟶L)
    (bd : ∀ n, HasLiftingProperty (SSet.boundary.{u} n).ι p) :
    ∃ s : L⟶K, s≫p=𝟙 L := by
  let A : L.Subcomplex := ⊥
  letI := subcomplex_rlp_of_boundaries p bd A
  have square : CommSq (@fromEmpty L K) A.ι p (𝟙 L) := ⟨fromEmpty_unique _ _⟩
  exact ⟨square.lift,square.fac_right⟩

theorem section_homotopy_of_boundary_rlp {K L : SSet.{u}} (p : K⟶L)
    (bd : ∀ n, HasLiftingProperty (SSet.boundary.{u} n).ι p) (s : L⟶K) (hs : s≫p=𝟙 L) :
    OrdinaryHomotopic (p≫s) (𝟙 K) := by
  let A := cylinderEnds K
  let V : cylinder K⟶L := cylinderProj K≫p
  let ends : Fin 2 → (K⟶K) := fun t => if t=0 then p≫s else 𝟙 K
  let U := glueSides ends
  have square : CommSq U A.ι p V := ⟨by
    apply end_maps_ext
    intro t
    have e : endInCylinder K t≫A.ι≫V=p := by
      change atTime K t≫cylinderProj K≫p=p
      rw [← Category.assoc]
      change (𝟙 K)≫p=p
      exact Category.id_comp p
    rw [← Category.assoc,glueSides_face,e]
    fin_cases t <;> simp [ends,hs]⟩
  letI := subcomplex_rlp_of_boundaries p bd A
  refine ⟨pathCurry square.lift,?_,?_⟩
  · rw [curry_eval]
    change (endInCylinder K 0≫A.ι)≫square.lift=p≫s
    rw [Category.assoc,square.fac_left,glueSides_face]
    simp [ends]
  · rw [curry_eval]
    change (endInCylinder K 1≫A.ι)≫square.lift=𝟙 K
    rw [Category.assoc,square.fac_left,glueSides_face]
    simp [ends]

theorem homotopy_equivalence_of_boundaries {K L : SSet.{u}} (p : K⟶L)
    (bd : ∀ n, HasLiftingProperty (SSet.boundary.{u} n).ι p) :
    ordinaryHomotopyEquivalence p := by
  obtain ⟨s,hs⟩ := section_of_boundary_rlp p bd
  refine ⟨s,section_homotopy_of_boundary_rlp p bd s hs,?_⟩
  rw [hs]
  exact OrdinaryHomotopic.refl _

theorem kan_of_horn_lifts {K L : SSet.{u}} (p : K⟶L) [SSet.KanComplex L]
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p) :
    SSet.KanComplex K := by
  change HomotopicalAlgebra.IsFibrant K
  rw [HomotopicalAlgebra.isFibrant_iff K,modelCategoryQuillen.fibration_iff]
  intro A B i J
  simp only [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at J
  obtain ⟨d,⟨j⟩⟩ := J
  constructor
  intro U V _
  obtain ⟨v,e⟩ := SSet.KanComplex.hornFilling (U≫p)
  let sq : CommSq U (SSet.horn.{u} (d+1) j).ι p v := ⟨e⟩
  letI := horns d j
  exact ⟨⟨sq.lift,sq.fac_left,terminal.hom_ext _ _⟩⟩

end SSet.OrdinaryKanMappingPath
