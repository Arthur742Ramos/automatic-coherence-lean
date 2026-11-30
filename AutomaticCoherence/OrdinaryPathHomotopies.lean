module

public import Mathlib
public import AutomaticCoherence.OrdinaryVerticalNormalization

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism
universe u

def point : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u+1}

def toPoint (K : SSet.{u}) : K⟶point.{u} where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

theorem intoPoint_unique {X : SSet.{u}} (f g : X⟶point.{u}) : f=g := by
  apply NatTrans.ext; funext a; ext x
  change (f.app a x : PUnit.{u+1})=(g.app a x : PUnit.{u+1})
  exact @Subsingleton.elim PUnit.{u+1} inferInstance _ _

theorem intoPointPath_unique {X : SSet.{u}} (f g : X⟶pathObject point.{u}) : f=g := by
  apply NatTrans.ext; funext a; ext x
  exact intoPoint_unique _ _

theorem point_horns (K : SSet.{u}) [SSet.KanComplex K] (d : Nat) (i : Fin (d+2)) :
    HasLiftingProperty (SSet.horn.{u} (d+1) i).ι (toPoint K) := by
  constructor
  intro u v _
  obtain ⟨l,e⟩ := SSet.KanComplex.hornFilling u
  exact ⟨⟨l,e.symm,intoPoint_unique _ _⟩⟩

/-- Homotopy through the actual ordinary simplicial interval,
represented by the verified path-object currying. -/
def OrdinaryHomotopic {X Y : SSet.{u}} (f g : X⟶Y) : Prop :=
  ∃ H : X⟶pathObject Y, H≫eval Y 0=f ∧ H≫eval Y 1=g

namespace OrdinaryHomotopic
variable {X Y W Z : SSet.{u}} {a b c : X⟶Y}

theorem refl (a : X⟶Y) : OrdinaryHomotopic a a := by
  refine ⟨a≫constantPath Y,?_,?_⟩ <;> rw [Category.assoc,constantPath_eval,Category.comp_id]

theorem pre (h : OrdinaryHomotopic a b) (f : W⟶X) : OrdinaryHomotopic (f≫a) (f≫b) := by
  obtain ⟨H,r,s⟩ := h
  exact ⟨f≫H,by rw [Category.assoc,r],by rw [Category.assoc,s]⟩

theorem post (h : OrdinaryHomotopic a b) (f : Y⟶Z) : OrdinaryHomotopic (a≫f) (b≫f) := by
  obtain ⟨H,r,s⟩ := h
  exact ⟨H≫pathObjectMap f,by rw [Category.assoc,eval_post,←Category.assoc,r],
    by rw [Category.assoc,eval_post,←Category.assoc,s]⟩

theorem absoluteSquare [SSet.KanComplex Y] (B : cylinder X⟶Y) (S : Fin 2 → (X⟶pathObject Y))
    (corner : ∀ t, S t≫eval Y 0=atTime X t≫B) :
    ∃ F : cylinder X⟶pathObject Y, F≫eval Y 0=B ∧ ∀ t, atTime X t≫F=S t := by
  let W := toPoint (cylinder X)≫constantPath point.{u}
  obtain ⟨F,bot,_,sides⟩ := pathSquare_fill_over (toPoint Y) (point_horns Y) B S W corner
    (fun _ => intoPointPath_unique _ _) (intoPoint_unique _ _)
  exact ⟨F,bot,sides⟩

theorem symm [SSet.KanComplex Y] (h : OrdinaryHomotopic a b) : OrdinaryHomotopic b a := by
  obtain ⟨H,ha,hb⟩ := h
  let B := cylinderProj X≫a
  let S : Fin 2 → (X⟶pathObject Y) := fun t => if t=0 then H else a≫constantPath Y
  have corner (t : Fin 2) : S t≫eval Y 0=atTime X t≫B := by
    have e : atTime X t≫B=a := by
      have fac : atTime X t≫cylinderProj X=𝟙 _ := rfl
      simp only [B,←Category.assoc,fac,Category.id_comp]
    rw [e]
    fin_cases t
    · simpa only [S,ite_true] using ha
    · simp [S,constantPath_eval]
  obtain ⟨F,_,s⟩ := absoluteSquare B S corner
  refine ⟨pathCurry (F≫eval Y 1),?_,?_⟩ <;> rw [square_top_endpoint s]
  · simpa only [S,ite_true] using hb
  · simp [S,constantPath_eval]

theorem trans [SSet.KanComplex Y] (h : OrdinaryHomotopic a b) (g : OrdinaryHomotopic b c) :
    OrdinaryHomotopic a c := by
  obtain ⟨H,ha,hb⟩ := h
  obtain ⟨G,gb,gc⟩ := g
  let B := pathUncurry H
  let S : Fin 2 → (X⟶pathObject Y) := fun t => if t=0 then a≫constantPath Y else G
  have corner (t : Fin 2) : S t≫eval Y 0=atTime X t≫B := by
    fin_cases t
    · change S 0≫eval Y 0=atTime X 0≫B
      rw [atTime_uncurry,ha]
      simp [S,constantPath_eval]
    · change S 1≫eval Y 0=atTime X 1≫B
      rw [atTime_uncurry,hb]
      simpa [S] using gb
  obtain ⟨F,_,s⟩ := absoluteSquare B S corner
  refine ⟨pathCurry (F≫eval Y 1),?_,?_⟩ <;> rw [square_top_endpoint s]
  · simp [S,constantPath_eval]
  · simpa [S] using gc

end OrdinaryHomotopic

def ordinaryHomotopyEquivalence {K L : SSet.{u}} (p : K⟶L) : Prop :=
  ∃ g : L⟶K, OrdinaryHomotopic (p≫g) (𝟙 K) ∧ OrdinaryHomotopic (g≫p) (𝟙 L)

end SSet.OrdinaryKanMappingPath
