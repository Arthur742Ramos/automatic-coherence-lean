module

public import Mathlib
public import AutomaticCoherence.MixedPrismMap

@[expose] public section

open CategoryTheory Opposite Simplicial Limits
namespace SSet.OrdinaryKanMappingPath
open SimplexCategory NativeOrdinaryPrism MixedPrism
universe u

variable {Y : SSet.{u}} {d : Nat} {i : Fin (d+2)}

def endPrism (d : Nat) (t : Fin 2) : Δ[d+1] ⟶ Prism.{u} (mk (d+1)) where
  app a := ↾fun x => (prismMap (stdSimplex.objEquiv x)).app a (prismPoint a.unop (timeConstant a.unop t))
  naturality _ _ _ := rfl

def endIntoStart (i : Fin (d+2)) (t : Fin 2) : Δ[d+1] ⟶ (start.{u} i).toSSet where
  app a := ↾fun x => ⟨(endPrism d t).app a x,start_time (fun _ => rfl)⟩
  naturality _ _ _ := rfl

theorem endIntoStart_map (U : (SSet.horn.{u} (d+1) i).toSSet ⟶ pathObject Y)
    (V : Fin 2 → (Δ[d+1] ⟶ Y))
    (overlap : ∀ t, U ≫ eval Y t = (SSet.horn.{u} (d+1) i).ι ≫ V t) (t : Fin 2) :
    endIntoStart i t ≫ mixedOldMap U V overlap=V t := by
  apply NatTrans.ext
  funext a
  ext x
  change mixedSlot U V a ((endIntoStart i t).app a x)=(V t).app a x
  rw [mixedSlot_time U V overlap _ _ t (fun _ => rfl)]
  apply congrArg ((V t).app a)
  apply stdSimplex.objEquiv.injective
  unfold projectedLabel
  rw [Equiv.apply_symm_apply]
  apply Hom.ext
  apply OrderHom.ext
  funext k
  rfl

def hornIntoStart {a : SimplexCategoryᵒᵖ} (x : (SSet.horn.{u} (d+1) i).toSSet.obj a) :
    Prism.{u} a.unop ⟶ (start.{u} i).toSSet where
  app b := ↾fun p => ⟨(prismMap (stdSimplex.objEquiv x.val)).app b p,start_horn (by
    have h := x.property
    rw [OrderedCylinderCertificate.hornSlots] at h
    obtain ⟨j,ne,omits⟩ := h
    exact ⟨j,ne,fun k => omits (p.down k).1⟩)⟩
  naturality _ _ _ := rfl

theorem hornIntoStart_map (U : (SSet.horn.{u} (d+1) i).toSSet ⟶ pathObject Y)
    (V : Fin 2 → (Δ[d+1] ⟶ Y))
    (overlap : ∀ t, U ≫ eval Y t = (SSet.horn.{u} (d+1) i).ι ≫ V t)
    (a : SimplexCategoryᵒᵖ) (x : (SSet.horn.{u} (d+1) i).toSSet.obj a) :
    hornIntoStart x ≫ mixedOldMap U V overlap=U.app a x := by
  apply NatTrans.ext
  funext b
  ext p
  let q := (hornIntoStart x).app b p
  let f := projection (a:=b.unop) (b:=a.unop) p
  have hp : inSpatialHorn (i:=i) q.val := by
    have h := x.property
    rw [OrderedCylinderCertificate.hornSlots] at h
    obtain ⟨j,ne,omits⟩ := h
    exact ⟨j,ne,fun k => omits (p.down k).1⟩
  have pred : (SSet.horn.{u} (d+1) i).toSSet.map f.op x=hornLabel q.val hp := by
    apply Subtype.ext
    rfl
  have eq := ConcreteCategory.congr_hom (U.naturality f.op) x
  change U.app b ((SSet.horn.{u} (d+1) i).toSSet.map f.op x)=prismMap f ≫ U.app a x at eq
  change mixedSlot U V b q=(U.app a x).app b p
  rw [mixedSlot_horn U V b q hp,←pred,eq]
  rfl

/-- The actual ordinary path object admits a horn filler keeping *both*
given endpoint simplices, with the entire supplied spatial horn unchanged. -/
theorem both_eval_horn_fill [SSet.KanComplex Y]
    (U : (SSet.horn.{u} (d+1) i).toSSet ⟶ pathObject Y)
    (V : Fin 2 → (Δ[d+1] ⟶ Y))
    (overlap : ∀ t, U ≫ eval Y t = (SSet.horn.{u} (d+1) i).ι ≫ V t) :
    ∃ F : Δ[d+1] ⟶ pathObject Y, (SSet.horn.{u} (d+1) i).ι ≫ F=U ∧
      ∀ t, F ≫ eval Y t=V t := by
  obtain ⟨G,g⟩ := (mixedPrism_filtration.{u} d i).extend_map (mixedOldMap U V overlap)
  let incl : Prism.{u} (mk (d+1)) ⟶ (⊤ : (Prism.{u} (mk (d+1))).Subcomplex).toSSet :=
    { app := fun _ => ↾fun p => ⟨p,trivial⟩, naturality := fun _ _ _ => rfl }
  let full := incl ≫ G
  refine ⟨mapOfCell Y (d+1) full,?_,fun t => ?_⟩
  · apply NatTrans.ext
    funext a
    ext x
    change prismMap (stdSimplex.objEquiv x.val) ≫ full = U.app a x
    have fact : prismMap (stdSimplex.objEquiv x.val) ≫ incl =
        hornIntoStart x ≫ inclusionOfLE (mixedPrism_filtration.{u} d i).le := rfl
    unfold full
    rw [←Category.assoc,fact,Category.assoc,g,hornIntoStart_map U V overlap a x]
  · change endPrism d t ≫ full=V t
    have fact : endPrism d t ≫ incl = endIntoStart i t ≫ inclusionOfLE (mixedPrism_filtration.{u} d i).le := rfl
    unfold full
    rw [←Category.assoc,fact,Category.assoc,g,endIntoStart_map U V overlap]

/-- The honest second mapping-path projection has ordinary horn lifting
whenever the two simplicial sets are Kan. No model structure is assumed. -/
theorem q₁_horn_lifts {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (d : Nat) (i : Fin (d+2)) : HasLiftingProperty (SSet.horn.{u} (d+1) i).ι (q₁ f) := by
  constructor
  intro U V sq
  obtain ⟨x,hx⟩ := SSet.KanComplex.hornFilling (U ≫ q₀ f)
  let ends : Fin 2 → (Δ[d+1] ⟶ Y) := fun t => if t=0 then x≫f else V
  have overlap (t : Fin 2) :
      (U ≫ pullback.snd f (eval Y 0)) ≫ eval Y t = (SSet.horn.{u} (d+1) i).ι ≫ ends t := by
    fin_cases t
    · change (U ≫ pullback.snd f (eval Y 0)) ≫ eval Y 0 = _ ≫ ends 0
      rw [Category.assoc,←pullback.condition,←Category.assoc]
      change (U ≫ q₀ f) ≫ f = _
      rw [hx]
      simp [ends]
    · change (U ≫ pullback.snd f (eval Y 0)) ≫ eval Y 1 = _ ≫ ends 1
      rw [Category.assoc]
      change U≫q₁ f = _ ≫ ends 1
      rw [sq.w]
      simp [ends]
  obtain ⟨h,hh,hEnds⟩ := both_eval_horn_fill (U ≫ pullback.snd f (eval Y 0)) ends overlap
  have eq : x≫f=h≫eval Y 0 := by simpa [ends] using (hEnds 0).symm
  let lift := pullback.lift x h eq
  refine ⟨⟨lift,?_,?_⟩⟩
  · apply pullback.hom_ext
    · simpa [lift,q₀,Category.assoc] using hx.symm
    · simpa [lift,Category.assoc] using hh
  · simpa [lift,q₁,← Category.assoc,ends] using hEnds 1

end SSet.OrdinaryKanMappingPath
