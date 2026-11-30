module

public import Mathlib
public import AutomaticCoherence.NativeSkeletalBoundaryRLP
public import AutomaticCoherence.OrdinaryOneSidedRelative

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

/-- Comparison assigning a path its start together with its projected path. -/
noncomputable def pathBundle {K L : SSet.{u}} (p : K ⟶ L) : pathObject K ⟶ mappingPath p :=
  pullback.lift (eval K 0) (pathObjectMap p) rfl

theorem pathBundle_start {K L : SSet.{u}} (p : K ⟶ L) :
    pathBundle p≫q₀ p=eval K 0 := pullback.lift_fst _ _ _

theorem pathBundle_over {K L : SSet.{u}} (p : K ⟶ L) :
    pathBundle p≫pullback.snd p (eval L 0)=pathObjectMap p := pullback.lift_snd _ _ _

theorem pathBundle_boundary_rlp {K L : SSet.{u}} (p : K ⟶ L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (n : Nat) : HasLiftingProperty (SSet.boundary.{u} n).ι (pathBundle p) := by
  constructor
  intro U H sq
  let V := H≫q₀ p
  let W := H≫pullback.snd p (eval L 0)
  have c : U≫eval K 0=(SSet.boundary.{u} n).ι≫V := by
    dsimp [V]; rw [←pathBundle_start p,←Category.assoc,sq.w,Category.assoc]
  have c' : U≫pathObjectMap p=(SSet.boundary.{u} n).ι≫W := by
    dsimp [W]; rw [←pathBundle_over p,←Category.assoc,sq.w,Category.assoc]
  have c'' : V≫p=W≫eval L 0 := by
    dsimp [V,W,q₀]; rw [Category.assoc,Category.assoc,pullback.condition]
  obtain ⟨F,old,zero,hover⟩ := extend_path_on_boundary_over p horns n U V W c c' c''
  refine ⟨⟨F,old,?_⟩⟩
  apply pullback.hom_ext
  · change (F≫pathBundle p)≫q₀ p=V
    rw [Category.assoc,pathBundle_start,zero]
  · rw [Category.assoc,pathBundle_over,hover]

/-- Exact one-sided homotopy lifting for an arbitrary native subcomplex.
A prescribed base homotopy, start lift, and old subcomplex homotopy extend
coherently even in unbounded simplicial dimension. -/
theorem extend_path_on_subcomplex_over {X K L : SSet.{u}} (A : X.Subcomplex)
    (p : K ⟶ L) (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (U : A.toSSet⟶pathObject K) (V : X⟶K) (W : X⟶pathObject L)
    (compat : U≫eval K 0=A.ι≫V)
    (old_over : U≫pathObjectMap p=A.ι≫W)
    (start_over : V≫p=W≫eval L 0) :
    ∃ F : X⟶pathObject K, A.ι≫F=U ∧ F≫eval K 0=V ∧ F≫pathObjectMap p=W := by
  let V' := pullback.lift V W start_over
  have sq : CommSq U A.ι (pathBundle p) V' := ⟨by
    apply pullback.hom_ext
    · change (U≫pathBundle p)≫q₀ p=(A.ι≫V')≫q₀ p
      rw [Category.assoc,pathBundle_start,compat,Category.assoc]
      unfold V' q₀; rw [pullback.lift_fst]
    · rw [Category.assoc,Category.assoc,pathBundle_over,old_over]
      unfold V'; rw [pullback.lift_snd]⟩
  letI := subcomplex_rlp_of_boundaries (pathBundle p) (pathBundle_boundary_rlp p horns) A
  refine ⟨sq.lift,sq.fac_left,?_,?_⟩
  · rw [←pathBundle_start p,←Category.assoc,sq.fac_right]
    exact pullback.lift_fst _ _ _
  · rw [←pathBundle_over p,←Category.assoc,sq.fac_right]
    exact pullback.lift_snd _ _ _

end SSet.OrdinaryKanMappingPath
