module

public import Mathlib
public import AutomaticCoherence.GeometricAmbientTrackNaturality
public import AutomaticCoherence.GeometricAmbientPentagon
public import AutomaticCoherence.NativeGeometricLeftUnitor

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan
open GeometricTrack GeometricTrackClasses

universe u
structure GeometricPathVertex (X : Type u) where
  point : X

namespace GeometricTrackClasses
variable {X : Type u} [TopologicalSpace X] {a b : X}

theorem morphism_has_track {p q : Path a b} (f : PObj p ⟶ PObj q) :
    ∃ H : p.Homotopy q, f=classOf H := by
  refine Quotient.inductionOn f ?_
  intro w
  exact ⟨asSquare w,by simp only [classOf,path_square_inverse]; rfl⟩

noncomputable def geomIso {p q : Path a b} (f : PObj p ⟶ PObj q) : PObj p ≅ PObj q :=
  ⟨f,Groupoid.inv f,Groupoid.comp_inv f,Groupoid.inv_comp f⟩

theorem cancel_right_before {p q r s : Path a b}
    (f : PObj p ⟶ PObj q) (g : PObj q ⟶ PObj s)
    (h : PObj p ⟶ PObj r) (k : PObj r ⟶ PObj s)
    (eq : f ≫ g = h ≫ k) :
    f=h ≫ k ≫ Groupoid.inv g := by
  apply (cancel_mono g).mp
  rw [Category.assoc,Category.assoc,Groupoid.inv_comp,Category.comp_id]
  exact eq

theorem cancel_left_before {p q r s : Path a b}
    (f : PObj p ⟶ PObj q) (g : PObj q ⟶ PObj s)
    (h : PObj p ⟶ PObj r) (k : PObj r ⟶ PObj s)
    (eq : f ≫ g = h ≫ k) :
    k=Groupoid.inv h ≫ f ≫ g := by
  apply (cancel_epi h).mp
  rw [←Category.assoc,Groupoid.comp_inv,Category.id_comp,eq]

/-- The independent ambient geometric path bicategory on all points,
with actual Mathlib paths and actual path-homotopy classes; no choice
from the native Kan complex appears in its operations or proofs. -/
noncomputable def pathBicategory (X : Type u) [TopologicalSpace X] :
    Bicategory (GeometricPathVertex X) where
  Hom a b := FundamentalGroupoid (Path a.point b.point)
  id a := PObj (Path.refl a.point)
  comp p q := PObj (p.as.trans q.as)
  homCategory _ _ := inferInstance
  whiskerLeft := fun {_ _ _} p {_ _} η => horizontal (𝟙 p) η
  whiskerRight := fun {_ _ _} {_ _} η q => horizontal η (𝟙 q)
  associator p q r := geomIso (classOf (Path.Homotopy.transAssoc p.as q.as r.as))
  leftUnitor p := geomIso (classOf (Path.Homotopy.reflTrans p.as))
  rightUnitor p := geomIso (classOf (Path.Homotopy.transRefl p.as))
  whiskerLeft_id p q := horizontal_id p.as q.as
  whiskerLeft_comp := by
    intro a b c p q q' q'' η θ
    simpa only [Category.id_comp] using horizontal_comp (𝟙 p) (𝟙 p) η θ
  id_whiskerLeft := by
    intro a b f g h
    obtain ⟨H,e⟩ := morphism_has_track h
    subst h
    exact cancel_right_before _ _ _ _ (ambient_left_natural H)
  comp_whiskerLeft := by
    intro a b c d f g h j η
    obtain ⟨H,e⟩ := morphism_has_track η
    subst η
    apply cancel_right_before
    have h := ambient_associator_natural (Path.Homotopy.refl f.as) (Path.Homotopy.refl g.as) H
    simp only [classOf_refl,horizontal_id] at h ⊢; exact h
  id_whiskerRight p q := horizontal_id p.as q.as
  comp_whiskerRight := by
    intro a b c p q r η θ j
    simpa only [Category.id_comp] using horizontal_comp η θ (𝟙 j) (𝟙 j)
  whiskerRight_id := by
    intro a b p q η
    obtain ⟨H,e⟩ := morphism_has_track η
    subst η
    apply cancel_right_before
    have h := (classOf_eq_iff _ _).mpr (ambientRightNaturality H)
    simp only [classOf_trans,classOf_hcomp,classOf_refl] at h ⊢; exact h
  whiskerRight_comp := by
    intro a b c d f g η q r
    obtain ⟨H,e⟩ := morphism_has_track η
    subst η
    apply cancel_left_before
    have h := ambient_associator_natural H (Path.Homotopy.refl q.as) (Path.Homotopy.refl r.as)
    simp only [classOf_refl,horizontal_id] at h ⊢; exact h
  whisker_assoc := by
    intro a b c d p q q' η r
    obtain ⟨H,e⟩ := morphism_has_track η
    subst η
    apply cancel_right_before
    have h := ambient_associator_natural (Path.Homotopy.refl p.as) H (Path.Homotopy.refl r.as)
    simp only [classOf_refl] at h ⊢; exact h
  whisker_exchange := by
    intro a b c p p' q q' η θ
    calc
      _ = horizontal η θ := by
        simpa only [Category.comp_id,Category.id_comp] using (horizontal_comp (𝟙 p) η θ (𝟙 q')).symm
      _ = _ := by
        simpa only [Category.comp_id,Category.id_comp] using horizontal_comp η (𝟙 p') (𝟙 q) θ
  pentagon p q r s := ambientPentagon_classes p.as q.as r.as s.as
  triangle p q := by
    have e := (classOf_eq_iff _ _).mpr (ambientTriangle p.as q.as)
    simp only [classOf_hcomp,classOf_trans,classOf_refl] at e ⊢; exact e

end GeometricTrackClasses
end HigherLambdaModel.Lambda.ExtensionalKan
