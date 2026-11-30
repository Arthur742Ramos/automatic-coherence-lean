module

public import Mathlib
public import AutomaticCoherence.NativeGeometricFillerTrees
public import AutomaticCoherence.GeometricPathBicategory
public import AutomaticCoherence.GeometricAmbientTrackNaturality

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
open GeometricTrack GeometricTrackClasses
variable {K : KanComplex}

/-- Actual finite typed routes through reassociations in arbitrary
nested contexts; each inverse is a route inverse, not equality of cells. -/
inductive Route : ∀ {a b : K.Obj}, Tree K a b → Tree K a b → Type
  | ident {a b} (T : Tree K a b) : Route T T
  | trans {a b} {T U V : Tree K a b} : Route T U → Route U V → Route T V
  | symm {a b} {T U : Tree K a b} : Route T U → Route U T
  | rotate {a b c d} (l : Tree K a b) (m : Tree K b c) (r : Tree K c d) :
      Route (.node (.node l m) r) (.node l (.node m r))
  | left {a b c} {l l' : Tree K a b} (R : Route l l') (r : Tree K b c) :
      Route (.node l r) (.node l' r)
  | right {a b c} (l : Tree K a b) {r r' : Tree K b c} (R : Route r r') :
      Route (.node l r) (.node l r')

def chosenRoute (F : NewFillers K) :
    ∀ {a b : K.Obj} {T U : Tree K a b}, Route T U → K.Path2 (eval F T) (eval F U)
  | _,_,_,_,.ident T => K.reflPath2 (eval F T)
  | _,_,_,_,.trans H J =>
    F.path2Back (F.model.transPath2 (F.path2 (chosenRoute F H)) (F.path2 (chosenRoute F J)))
  | _,_,_,_,.symm H => F.path2Back (F.model.symmPath2 (F.path2 (chosenRoute F H)))
  | _,_,_,_,.rotate l m r => F.path2Back
    (F.model.associatorPath2 (F.path (eval F l)) (F.path (eval F m)) (F.path (eval F r)))
  | _,_,_,_,.left H r =>
    F.path2Back (F.model.whiskerRightPath2 (F.path2 (chosenRoute F H)) (F.path (eval F r)))
  | _,_,_,_,.right l H =>
    F.path2Back (F.model.whiskerLeftPath2 (F.path (eval F l)) (F.path2 (chosenRoute F H)))

noncomputable def ambientRoute :
    ∀ {a b : K.Obj} {T U : Tree K a b}, Route T U → (PObj (geom T) ⟶ PObj (geom U))
  | _,_,_,_,.ident _ => 𝟙 _
  | _,_,_,_,.trans H J => ambientRoute H ≫ ambientRoute J
  | _,_,_,_,.symm H => Groupoid.inv (ambientRoute H)
  | _,_,_,_,.rotate l m r => classOf (Path.Homotopy.transAssoc (geom l) (geom m) (geom r))
  | _,_,_,_,.left H _ => horizontal (ambientRoute H) (𝟙 _)
  | _,_,_,_,.right _ H => horizontal (𝟙 _) (ambientRoute H)

/-- Purely categorical reassociation step used in `pushAssoc` (stated generically so that it
applies regardless of how the category instance on path classes is presented). -/
theorem pushAssoc_helper {C : Type*} [Category C] {s t t' u v w y z : C}
    {X : s ⟶ t} {P : t ⟶ u} {Q : u ⟶ v} {J : v ⟶ w} {A' : t ⟶ t'} {Z : t' ⟶ z} {W : z ⟶ w}
    {A : s ⟶ y} {Y : y ⟶ t'}
    (H : (P ≫ Q) ≫ J = (A' ≫ Z) ≫ W) (nat : X ≫ A' = A ≫ Y) :
    ((X ≫ P) ≫ Q) ≫ J = A ≫ (Y ≫ Z) ≫ W := by
  simp only [Category.assoc] at H ⊢
  rw [H, ← Category.assoc X, nat, Category.assoc]

theorem pushAssoc (F : NewFillers K) {a b c d : K.Obj}
    (l : Tree K a b) (m : Tree K b c) (r : Tree K c d) :
    v F (.node (.node l m) r) ≫ classOf (K.realizedPath2 (chosenRoute F (.rotate l m r))) =
      ambientRoute (.rotate l m r) ≫ v F (.node l (.node m r)) := by
  let L := v F l
  let M := v F m
  let R := v F r
  let cLM := classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F m)))
  let cMR := classOf (K.realizedTriangleHomotopy (triangle F (eval F m) (eval F r)))
  let cLMR := classOf (K.realizedTriangleHomotopy (triangle F (eval F (.node l m)) (eval F r)))
  let cLMR' := classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F (.node m r))))
  let J := classOf (K.realizedPath2 (chosenRoute F (.rotate l m r)))
  let A := ambientRoute (.rotate l m r)
  let A' := classOf (Path.Homotopy.transAssoc (K.realizedEdge (eval F l))
    (K.realizedEdge (eval F m)) (K.realizedEdge (eval F r)))
  have H := F.model.realized_associator_transport (F.path (eval F l)) (F.path (eval F m)) (F.path (eval F r))
  dsimp only at H
  simp only [classOf_hcomp,classOf_refl] at H
  change (horizontal cLM (𝟙 _) ≫ cLMR) ≫ J = (A' ≫ horizontal (𝟙 _) cMR) ≫ cLMR' at H
  obtain ⟨lH,hle⟩ := morphism_has_track L
  obtain ⟨mH,hme⟩ := morphism_has_track M
  obtain ⟨rH,hre⟩ := morphism_has_track R
  have nat : horizontal (horizontal L M) R ≫ A' = A ≫ horizontal L (horizontal M R) := by
    rw [hle,hme,hre]
    exact ambient_associator_natural lH mH rH
  change (horizontal (horizontal L M ≫ cLM) R ≫ cLMR) ≫ J =
    A ≫ horizontal L (horizontal M R ≫ cMR) ≫ cLMR'
  have splitL := horizontal_comp (horizontal L M) cLM R (𝟙 _)
  have splitR := horizontal_comp L (𝟙 _) (horizontal M R) cMR
  rw [Category.comp_id] at splitL splitR
  erw [splitL,splitR]
  exact pushAssoc_helper H nat

/-- Original route transport for arbitrary contexts and arbitrary
route lengths, relative to the actual ambient structural route. -/
theorem route_transport (F : NewFillers K) {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    v F T ≫ classOf (K.realizedPath2 (chosenRoute F R))=
      ambientRoute R ≫ v F U := by
  induction R with
  | ident T =>
    change v F T ≫ classOf (K.realizedPath2 (K.reflPath2 (eval F T)))=𝟙 _ ≫ v F T
    rw [K.realized_identity_transport,classOf_refl,Category.comp_id,Category.id_comp]
  | trans H J ihH ihJ =>
    have e := (classOf_eq_iff _ _).mpr
      (F.model.realized_vertical_transport (F.path2 (chosenRoute F H)) (F.path2 (chosenRoute F J)))
    rw [classOf_trans,realized_path2_same,realized_path2_same] at e
    change _ ≫ classOf (F.model.realizedPath2 (F.model.transPath2
      (F.path2 (chosenRoute F H)) (F.path2 (chosenRoute F J))))=
      (ambientRoute H ≫ ambientRoute J) ≫ _
    erw [←e,←Category.assoc,ihH,Category.assoc,ihJ,Category.assoc]
    rfl
  | symm H ih =>
    have e := F.model.realized_symm_transport (F.path2 (chosenRoute F H))
    change _ ≫ classOf (F.model.realizedPath2 (F.model.symmPath2 (F.path2 (chosenRoute F H)))) =
      Groupoid.inv (ambientRoute H) ≫ _
    rw [realized_path2_same F (chosenRoute F H)] at e
    rw [e]
    apply (cancel_mono (classOf (K.realizedPath2 (chosenRoute F H)))).mp
    erw [Category.assoc,Groupoid.inv_comp,Category.comp_id,Category.assoc,ih,
      ←Category.assoc,Groupoid.inv_comp,Category.id_comp]
  | rotate l m r => exact pushAssoc F l m r
  | @left a b c l l' H r ih =>
    let C := classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F r)))
    have h := F.model.realized_right_whisker_transport (F.path2 (chosenRoute F H)) (F.path (eval F r))
    change C ≫ classOf (K.realizedPath2 (chosenRoute F (.left H r))) =
      horizontal (classOf (K.realizedPath2 (chosenRoute F H))) (𝟙 (PObj (K.realizedEdge (eval F r)))) ≫
        classOf (K.realizedTriangleHomotopy (triangle F (eval F l') (eval F r))) at h
    change (horizontal (v F l) (v F r) ≫ C) ≫ _ =
      horizontal (ambientRoute H) (𝟙 _) ≫ (horizontal (v F l') (v F r) ≫ _)
    erw [Category.assoc,h,←Category.assoc,←horizontal_comp,Category.comp_id,ih]
    have split := horizontal_comp (ambientRoute H) (v F l') (𝟙 (PObj (geom r))) (v F r)
    rw [Category.id_comp] at split
    erw [split,Category.assoc]
    try rfl
  | @right a b c l r r' H ih =>
    let C := classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F r)))
    have h := F.model.realized_left_whisker_transport (F.path (eval F l)) (F.path2 (chosenRoute F H))
    change C ≫ classOf (K.realizedPath2 (chosenRoute F (.right l H))) =
      horizontal (𝟙 (PObj (K.realizedEdge (eval F l)))) (classOf (K.realizedPath2 (chosenRoute F H))) ≫
        classOf (K.realizedTriangleHomotopy (triangle F (eval F l) (eval F r'))) at h
    change (horizontal (v F l) (v F r) ≫ C) ≫ _ =
      horizontal (𝟙 _) (ambientRoute H) ≫ (horizontal (v F l) (v F r') ≫ _)
    erw [Category.assoc,h,←Category.assoc,←horizontal_comp,Category.comp_id,ih]
    have split := horizontal_comp (𝟙 (PObj (geom l))) (v F l) (ambientRoute H) (v F r')
    rw [Category.id_comp] at split
    erw [split,Category.assoc]
    try rfl

/-- Arbitrary routes have exactly the gauge comparison prescribed by
their actual ambient track, and the output is a single original Path3
for any independent final composition choice. -/
theorem route_gauge (F G C : NewFillers K) {a b : K.Obj} {T U : Tree K a b} (R : Route T U) :
    Nonempty (K.Path3
      (C.path2Back (C.model.transPath2 (C.path2 (chosenRoute F R)) (C.path2 (kappa F G U))))
      (C.path2Back (C.model.transPath2 (C.path2 (kappa F G T)) (C.path2 (chosenRoute G R))))) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  have h := (classOf_eq_iff _ _).mpr
    (C.model.realized_vertical_transport (C.path2 (chosenRoute F R)) (C.path2 (kappa F G U)))
  have h' := (classOf_eq_iff _ _).mpr
    (C.model.realized_vertical_transport (C.path2 (kappa F G T)) (C.path2 (chosenRoute G R)))
  change _ = classOf (K.realizedPath2 (C.path2Back (C.model.transPath2
    (C.path2 (chosenRoute F R)) (C.path2 (kappa F G U))))) at h
  change _ = classOf (K.realizedPath2 (C.path2Back (C.model.transPath2
    (C.path2 (kappa F G T)) (C.path2 (chosenRoute G R))))) at h'
  rw [←h,←h']
  change classOf ((K.realizedPath2 (chosenRoute F R)).trans (K.realizedPath2 (kappa F G U))) =
    classOf ((K.realizedPath2 (kappa F G T)).trans (K.realizedPath2 (chosenRoute G R)))
  rw [classOf_trans,classOf_trans,kappa_transport,kappa_transport]
  apply (cancel_epi (v F T)).mp
  rw [←Category.assoc,route_transport,Category.assoc,←Category.assoc (v F U),
    Groupoid.comp_inv,Category.id_comp]
  conv_rhs =>
    simp only [Category.assoc]
    rw [←Category.assoc (v F T) (Groupoid.inv (v F T)),Groupoid.comp_inv,Category.id_comp,route_transport]

end HigherLambdaModel.Lambda.ExtensionalKan.FillerTrees
