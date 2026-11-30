module

public import Mathlib
public import AutomaticCoherence.OrdinaryPathSquare

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

theorem pathObjectMap_comp {X Y Z : SSet.{u}} (f : X⟶Y) (g : Y⟶Z) :
    pathObjectMap f≫pathObjectMap g=pathObjectMap (f≫g) := by
  apply NatTrans.ext; funext a; ext h
  change (h≫f)≫g=h≫f≫g
  exact Category.assoc _ _ _

theorem pathObjectMap_id (X : SSet.{u}) : pathObjectMap (𝟙 X)=𝟙 _ := by
  apply NatTrans.ext; funext a; ext h
  exact Category.comp_id h

theorem eval_post {K L : SSet.{u}} (p : K⟶L) (t : Fin 2) :
    pathObjectMap p≫eval L t=eval K t≫p := rfl

theorem constantPath_post {K L : SSet.{u}} (p : K⟶L) :
    constantPath K≫pathObjectMap p=p≫constantPath L := by
  have h : pathCurry (cylinderProj K) = constantPath K := by
    simpa only [Category.comp_id,Category.id_comp] using (curry_const (𝟙 K))
  rw [←h,←curry_post,curry_const]

/-- A homotopy to a strict section of a horn-lifting map can be made literally
vertical. The square is prescribed on three real faces and projected to the
pointwise ordinal maximum reparameterization of the starting homotopy. -/
theorem normalize_to_vertical {K L : SSet.{u}} (p : K⟶L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (s : L⟶K) (hs : s≫p=𝟙 L) (H : K⟶pathObject K)
    (h₀ : H≫eval K 0=p≫s) (h₁ : H≫eval K 1=𝟙 K) :
    ∃ H' : K⟶pathObject K, H'≫eval K 0=p≫s ∧ H'≫eval K 1=𝟙 K ∧
      H'≫pathObjectMap p=p≫constantPath L := by
  let B := pathUncurry H
  let S : Fin 2 → (K⟶pathObject K) := fun t =>
    if t=0 then H≫pathObjectMap p≫pathObjectMap s else constantPath K
  let W := pathCurry (cylinderMax K≫B≫p)
  have path_eval (t : Fin 2) : (H≫pathObjectMap p≫pathObjectMap s)≫eval K t=(H≫eval K t)≫p≫s := by
    simp only [Category.assoc,eval_post]
    rw [←Category.assoc (pathObjectMap p),eval_post,Category.assoc]
  have corners (t : Fin 2) : S t≫eval K 0=atTime K t≫B := by
    fin_cases t
    · change S 0≫eval K 0=atTime K 0≫B
      rw [atTime_uncurry,h₀]
      simp only [S,ite_true]
      rw [path_eval,h₀,Category.assoc,←Category.assoc s,hs,Category.id_comp]
    · change S 1≫eval K 0=atTime K 1≫B
      rw [atTime_uncurry,h₁]
      simp [S,constantPath_eval]
  have sides (t : Fin 2) : S t≫pathObjectMap p=atTime K t≫W := by
    dsimp [W]
    rw [←curry_pre,←Category.assoc]
    fin_cases t
    · change S 0≫pathObjectMap p=pathCurry ((cylinderMap (atTime K 0)≫cylinderMax K)≫B≫p)
      rw [max_side_zero,Category.id_comp,curry_post,curry_uncurry]
      simp only [S,ite_true,Category.assoc]
      rw [pathObjectMap_comp s p,hs,pathObjectMap_id,Category.comp_id]
    · change S 1≫pathObjectMap p=pathCurry ((cylinderMap (atTime K 1)≫cylinderMax K)≫B≫p)
      rw [max_side_one,Category.assoc,←Category.assoc (atTime K 1),atTime_uncurry,h₁,
        Category.id_comp,curry_const]
      simp [S,constantPath_post]
  have bottom : B≫p=W≫eval L 0 := by
    rw [curry_eval,←Category.assoc,max_bottom,Category.id_comp]
  obtain ⟨F,_bottom,hover,side⟩ := pathSquare_fill_over p horns B S W corners sides bottom
  let H' := pathCurry (F≫eval K 1)
  refine ⟨H',?_,?_,?_⟩
  · rw [square_top_endpoint side]
    simp only [S,ite_true]
    rw [path_eval,h₁,Category.id_comp]
  · rw [square_top_endpoint side]
    simp [S,constantPath_eval]
  · unfold H'
    rw [←curry_post,Category.assoc,←eval_post,←Category.assoc,hover]
    dsimp [W]
    rw [curry_eval,←Category.assoc,max_top,Category.assoc,←Category.assoc (atTime K 1),
      atTime_uncurry,h₁,Category.id_comp,curry_const]

theorem boundary_lifts_of_section_homotopy {K L : SSet.{u}} (p : K⟶L)
    (horns : ∀ (d : Nat) (i : Fin (d+2)), HasLiftingProperty (SSet.horn.{u} (d+1) i).ι p)
    (s : L⟶K) (hs : s≫p=𝟙 L) (H : K⟶pathObject K)
    (h₀ : H≫eval K 0=p≫s) (h₁ : H≫eval K 1=𝟙 K) (n : Nat) :
    HasLiftingProperty (SSet.boundary.{u} n).ι p := by
  obtain ⟨H',l,r,o⟩ := normalize_to_vertical p horns s hs H h₀ h₁
  exact boundary_lifts_of_vertical_deformation p horns s hs H' l r o n

end SSet.OrdinaryKanMappingPath
