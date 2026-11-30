module

public import Mathlib
public import AutomaticCoherence.OrdinaryMappingProjectionsBoundary

@[expose] public section

open CategoryTheory Limits
namespace SSet.OrdinaryKanMappingPath
universe u

/-- For an ordinary map between Kan complexes, the second mapping-path
projection's literal standard boundary lifts imply an actual ordinary
simplicial homotopy inverse for the original map. -/
theorem ordinaryHomotopyEquivalence_of_q₁_boundary_lifts
    {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (bd : ∀ n, HasLiftingProperty (SSet.boundary.{u} n).ι (q₁ f)) :
    ordinaryHomotopyEquivalence f := by
  obtain ⟨s,hs⟩ := section_of_boundary_rlp (q₁ f) bd
  let c := constantSection f
  let g := s ≫ q₀ f
  letI : SSet.KanComplex (mappingPath f) :=
    kan_of_horn_lifts (q₁ f) (q₁_horn_lifts f)
  have B := section_homotopy_of_boundary_rlp (q₁ f) bd s hs
  have A := section_homotopy_of_boundary_rlp (q₀ f) (q₀_boundary_lifts f) c (constantSection_q₀ f)
  refine ⟨g, ?_, ?_⟩
  · have h := (B.pre c).post (q₀ f)
    simpa only [Category.assoc,Category.id_comp, ← Category.assoc c (q₁ f),
      constantSection_q₁,constantSection_q₀,g,c] using h
  · have h := (A.pre s).post (q₁ f)
    simpa only [Category.assoc,Category.id_comp, ← Category.assoc (q₀ f) c,
      constantSection_q₁,hs,g,c] using h

end SSet.OrdinaryKanMappingPath
