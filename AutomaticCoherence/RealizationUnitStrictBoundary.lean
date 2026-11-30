module

public import Mathlib
public import AutomaticCoherence.RealizationUnitBoundaryCriterion

@[expose] public section

open CategoryTheory Limits Simplicial
namespace SSet.OrdinaryKanMappingPath
universe u

/-- Exact side-relative extension data expressed on the original ordinary
path object, including zero-dimensional (empty boundary) squares. -/
def HasStrictSideExtensionAt {X Y : SSet.{u}} (f : X ⟶ Y) (n : Nat) : Prop :=
  ∀ (b : (SSet.boundary.{u} n).toSSet ⟶ X)
    (H : (SSet.boundary.{u} n).toSSet ⟶ pathObject Y)
    (σ : Δ[n] ⟶ Y),
    H ≫ eval Y 0 = b ≫ f →
    H ≫ eval Y 1 = (SSet.boundary.{u} n).ι ≫ σ →
    ∃ a : Δ[n] ⟶ X, ∃ W : Δ[n] ⟶ pathObject Y,
      (SSet.boundary.{u} n).ι ≫ a = b ∧
      (SSet.boundary.{u} n).ι ≫ W = H ∧
      W ≫ eval Y 0 = a ≫ f ∧ W ≫ eval Y 1 = σ

theorem q₁_boundary_lift_of_strict_side_extension {X Y : SSet.{u}} (f : X ⟶ Y)
    (n : Nat) (h : HasStrictSideExtensionAt f n) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (q₁ f) := by
  constructor
  intro u σ sq
  let b := u ≫ q₀ f
  let H := u ≫ pullback.snd f (eval Y 0)
  have t₀ : H ≫ eval Y 0 = b ≫ f := by
    simp only [H,b,q₀,Category.assoc,pullback.condition]
  have t₁ : H ≫ eval Y 1 = (SSet.boundary.{u} n).ι ≫ σ := by
    change (u ≫ pullback.snd f (eval Y 0)) ≫ eval Y 1 = _
    rw [Category.assoc]
    exact sq.w
  obtain ⟨a,W,ha,hW,e₀,e₁⟩ := h b H σ t₀ t₁
  let θ := pullback.lift a W e₀.symm
  refine ⟨⟨θ, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · simpa only [θ,b,q₀,Category.assoc,pullback.lift_fst] using ha
    · simpa only [θ,H,Category.assoc,pullback.lift_snd] using hW
  · simp only [θ,q₁,←Category.assoc,pullback.lift_snd,e₁]

end SSet.OrdinaryKanMappingPath
