module

public import Mathlib
public import AutomaticCoherence.OrdinaryModelFreeTrivial

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

/-- The second ordinary mapping projection inherits the actual
homotopy inverse supplied for f. The homotopies used have all been
constructed natively from the ordinary prism. -/
theorem q₁_homotopy_equivalence {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X⟶Y) (hf : ordinaryHomotopyEquivalence f) : ordinaryHomotopyEquivalence (q₁ f) := by
  obtain ⟨g,hX,hY⟩ := hf
  letI : SSet.KanComplex (mappingPath f) := kan_of_horn_lifts (q₁ f) (q₁_horn_lifts f)
  let s := constantSection f
  let j := g≫s
  have first : OrdinaryHomotopic (q₀ f≫f) (q₁ f) :=
    ⟨pullback.snd f (eval Y 0),pullback.condition.symm,rfl⟩
  have second : OrdinaryHomotopic ((q₀ f≫f)≫j) (q₀ f≫s) := by
    have h := (hX.post s).pre (q₀ f)
    simpa only [Category.assoc,Category.id_comp,j] using h
  have third : OrdinaryHomotopic (q₀ f≫s) (𝟙 (mappingPath f)) :=
    section_homotopy_of_boundary_rlp (q₀ f) (q₀_boundary_lifts f) s (constantSection_q₀ f)
  refine ⟨j,((first.symm.post j).trans second).trans third,?_⟩
  have e : j≫q₁ f=g≫f := by dsimp [j,s]; rw [Category.assoc,constantSection_q₁]
  rwa [e]

/-- Both ordinary mapping projections really have all ordinary
boundary lifts. No simplicial model category or abstract weak
equivalence class is assumed. -/
theorem q₁_boundary_lifts {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X⟶Y) (hf : ordinaryHomotopyEquivalence f) (n : Nat) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (q₁ f) := by
  letI : SSet.KanComplex (mappingPath f) := kan_of_horn_lifts (q₁ f) (q₁_horn_lifts f)
  exact boundaries_of_homotopy_equivalence (q₁ f) (q₁_horn_lifts f) (q₁_homotopy_equivalence f hf) n

end SSet.OrdinaryKanMappingPath
