module

public import AutomaticCoherence.OrdinaryKanPathEvalLift
public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

def constantCell (Y : SSet.{u}) (a : SimplexCategory) (y : Y.obj (op a)) :
    Prism.{u} a ⟶ Y where
  app b := ↾fun p => Y.map (projection (a:=b.unop) (b:=a) p).op y
  naturality b c f := by
    ext p
    change Y.map (projection (a:=c.unop) (b:=a) ((Prism.{u} a).map f p)).op y =
      Y.map f (Y.map (projection (a:=b.unop) (b:=a) p).op y)
    have e : (projection (a:=c.unop) (b:=a) ((Prism.{u} a).map f p)).op =
        (projection (a:=b.unop) (b:=a) p).op ≫ f := rfl
    rw [e,FunctorToTypes.map_comp_apply]

def constantPath (Y : SSet.{u}) : Y ⟶ pathObject Y where
  app a := ↾fun y => constantCell Y a.unop y
  naturality a b f := by
    ext y
    apply NatTrans.ext
    funext c
    ext p
    change Y.map (projection (a:=c.unop) (b:=b.unop) p).op (Y.map f y) =
      Y.map (projection (a:=c.unop) (b:=a.unop) ((prismMap f.unop).app c p)).op y
    have e : (projection (a:=c.unop) (b:=a.unop) ((prismMap f.unop).app c p)).op =
        f ≫ (projection (a:=c.unop) (b:=b.unop) p).op := rfl
    rw [e,FunctorToTypes.map_comp_apply]

theorem constantPath_eval (Y : SSet.{u}) (i : Fin 2) : constantPath Y ≫ eval Y i = 𝟙 Y := by
  apply NatTrans.ext
  funext a
  ext y
  change Y.map (projection (a:=a.unop) (b:=a.unop) (prismPoint a.unop (timeConstant a.unop i))).op y=y
  have e : projection (a:=a.unop) (b:=a.unop)
      (prismPoint a.unop (timeConstant a.unop i)) = 𝟙 _ := by
    apply Hom.ext
    apply OrderHom.ext
    funext j
    rfl
  rw [e]
  change Y.map (𝟙 a) y=y
  simp

/-- Actual ordinary simplicial mapping-path factor. -/
noncomputable abbrev mappingPath {X Y : SSet.{u}} (f : X ⟶ Y) : SSet.{u} := pullback f (eval Y 0)

noncomputable def q₀ {X Y : SSet.{u}} (f : X ⟶ Y) : mappingPath f ⟶ X := pullback.fst f (eval Y 0)

noncomputable def q₁ {X Y : SSet.{u}} (f : X ⟶ Y) : mappingPath f ⟶ Y :=
  pullback.snd f (eval Y 0) ≫ eval Y 1

noncomputable def constantSection {X Y : SSet.{u}} (f : X ⟶ Y) : X ⟶ mappingPath f :=
  pullback.lift (𝟙 X) (f≫constantPath Y) (by rw [Category.assoc,constantPath_eval,Category.comp_id,Category.id_comp])

theorem constantSection_q₀ {X Y : SSet.{u}} (f : X ⟶ Y) :
    constantSection f ≫ q₀ f=𝟙 X := pullback.lift_fst _ _ _

theorem constantSection_q₁ {X Y : SSet.{u}} (f : X ⟶ Y) :
    constantSection f ≫ q₁ f=f := by
  unfold q₁ constantSection
  erw [← Category.assoc,pullback.lift_snd,Category.assoc,constantPath_eval,Category.comp_id]

/-- The genuine pullback leg q₀ has the ordinary boundary lifting
property. No weak-equivalence class is used or supplied. -/
theorem q₀_boundary_lifts {X Y : SSet.{u}} [SSet.KanComplex Y]
    (f : X ⟶ Y) (n : Nat) : HasLiftingProperty (SSet.boundary.{u} n).ι (q₀ f) := by
  letI := eval_zero_boundary_lifts Y n
  unfold q₀
  exact (IsPullback.of_hasPullback f (eval Y 0)).flip.hasLiftingProperty _

end SSet.OrdinaryKanMappingPath
