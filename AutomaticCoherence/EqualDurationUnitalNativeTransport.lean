module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalAmbientCoherence
public import AutomaticCoherence.NativeGeometricHorizontalTransport

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open GeometricTrack GeometricTrackClasses
noncomputable section
variable {K : KanComplex}

def edge : ∀ {a b : K.Obj}, Expr K a b → K.PathSpace a b
  | a,_,.unit => K.reflPath a
  | _,_,.leaf p => p
  | _,_,.node L R => K.compPath (edge L) (edge R)

def selected : ∀ {a b : K.Obj} {T U : Expr K a b}, Route T U → K.Path2 (edge T) (edge U)
  | _,_,T,_,.id _ => K.reflPath2 (edge T)
  | _,_,_,_,.trans R S => K.transPath2 (selected R) (selected S)
  | _,_,_,_,.symm R => K.symmPath2 (selected R)
  | _,_,_,_,.assoc L M N => K.associatorPath2 (edge L) (edge M) (edge N)
  | _,_,_,_,.left H R => K.whiskerRightPath2 (selected H) (edge R)
  | _,_,_,_,.right L H => K.whiskerLeftPath2 (edge L) (selected H)
  | _,_,_,_,.unitL T => K.leftUnitorPath2 (edge T)
  | _,_,_,_,.unitR T => K.rightUnitorPath2 (edge T)

def coordinates : ∀ {a b : K.Obj} (T : Expr K a b),
    PObj (path T) ⟶ PObj (K.realizedEdge (edge T))
  | a,_,.unit => eqToHom (congrArg PObj (K.realizedRefl a).symm)
  | _,_,.leaf p => 𝟙 (PObj (K.realizedEdge p))
  | _,_,.node L R => horizontal (coordinates L) (coordinates R) ≫ classOf (K.realizedCompHomotopy (edge L) (edge R))

theorem left_unit_shift {X : Type*} [TopologicalSpace X] {a b : X}
    {e : Path a a} (he : e=Path.refl a)
    {p q : Path a b} (H : PObj p ⟶ PObj q) :
    horizontal (eqToHom (congrArg PObj he.symm)) H ≫ classOf (leftUnitAt e q he) =
      classOf (Path.Homotopy.reflTrans p) ≫ H := by
  subst e
  have ⟨G,e⟩ := morphism_has_track H
  subst H
  rw [eqToHom_refl]
  exact ambient_left_natural G

theorem right_unit_shift {X : Type*} [TopologicalSpace X] {a b : X}
    {e : Path b b} (he : e=Path.refl b)
    {p q : Path a b} (H : PObj p ⟶ PObj q) :
    horizontal H (eqToHom (congrArg PObj he.symm)) ≫ classOf (rightUnitAt q e he) =
      classOf (Path.Homotopy.transRefl p) ≫ H := by
  subst e
  have ⟨G,e⟩ := morphism_has_track H
  subst H
  rw [eqToHom_refl,rightUnitAt_refl]
  have h := (classOf_eq_iff _ _).mpr (ambientRightNaturality G)
  simpa only [classOf_trans,classOf_refl,classOf_hcomp] using h

theorem pushAssoc {a b c d : K.Obj}
    (l : Expr K a b) (m : Expr K b c) (r : Expr K c d) :
    coordinates (.node (.node l m) r) ≫ classOf (K.realizedPath2 (selected (.assoc l m r))) =
      classOf (ambient (.assoc l m r)) ≫ coordinates (.node l (.node m r)) := by
  let L := coordinates l
  let M := coordinates m
  let R := coordinates r
  let cLM := classOf (K.realizedCompHomotopy (edge l) (edge m))
  let cMR := classOf (K.realizedCompHomotopy (edge m) (edge r))
  let cLMR := classOf (K.realizedCompHomotopy (K.compPath (edge l) (edge m)) (edge r))
  let cLMR' := classOf (K.realizedCompHomotopy (edge l) (K.compPath (edge m) (edge r)))
  let J := classOf (K.realizedPath2 (K.associatorPath2 (edge l) (edge m) (edge r)))
  let A := classOf (Path.Homotopy.transAssoc (path l) (path m) (path r))
  let A' := classOf (Path.Homotopy.transAssoc (K.realizedEdge (edge l))
    (K.realizedEdge (edge m)) (K.realizedEdge (edge r)))
  have H := K.realized_associator_transport (edge l) (edge m) (edge r)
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
  let w := horizontal (horizontal L M) R
  let v := horizontal L (horizontal M R)
  let C := horizontal cLM (𝟙 (PObj (K.realizedEdge (edge r))))
  let D := horizontal (𝟙 (PObj (K.realizedEdge (edge l)))) cMR
  change ((w ≫ C) ≫ cLMR) ≫ J = A ≫ (v ≫ D) ≫ cLMR'
  calc
    ((w ≫ C) ≫ cLMR) ≫ J = w ≫ ((C ≫ cLMR) ≫ J) := by simp only [Category.assoc]
    _ = w ≫ ((A' ≫ D) ≫ cLMR') := congrArg (fun f => w ≫ f) H
    _ = (w ≫ A') ≫ D ≫ cLMR' := by simp only [Category.assoc]
    _ = (A ≫ v) ≫ D ≫ cLMR' := congrArg (fun f => f ≫ D ≫ cLMR') nat
    _ = A ≫ (v ≫ D) ≫ cLMR' := by simp only [Category.assoc]


theorem native_transport {a b : K.Obj} {T U : Expr K a b} (R : Route T U) :
    coordinates T ≫ classOf (K.realizedPath2 (selected R)) =
      classOf (ambient R) ≫ coordinates U := by
  induction R with
  | id T =>
    change coordinates T ≫ classOf (K.realizedPath2 (K.reflPath2 (edge T))) =
      classOf (Path.Homotopy.refl (path T)) ≫ coordinates T
    rw [K.realized_identity_transport,classOf_refl,classOf_refl,Category.id_comp,Category.comp_id]
  | trans H J ihH ihJ =>
    have e := (classOf_eq_iff _ _).mpr (K.realized_vertical_transport (selected H) (selected J))
    rw [classOf_trans] at e
    change _ ≫ classOf (K.realizedPath2 (K.transPath2 (selected H) (selected J))) =
      classOf ((ambient H).trans (ambient J)) ≫ _
    rw [←e,classOf_trans,←Category.assoc,ihH,Category.assoc,ihJ,Category.assoc]
  | symm H ih =>
    change _ ≫ classOf (K.realizedPath2 (K.symmPath2 (selected H))) = classOf (ambient H).symm ≫ _
    rw [K.realized_symm_transport,classOf_symm]
    apply (cancel_mono (classOf (K.realizedPath2 (selected H)))).mp
    rw [Category.assoc,Groupoid.inv_comp,Category.comp_id,Category.assoc,ih,
      ←Category.assoc,Groupoid.inv_comp,Category.id_comp]
  | assoc l m r => exact pushAssoc l m r
  | @left a b c l l' H r ih =>
    let C := classOf (K.realizedCompHomotopy (edge l) (edge r))
    have h := K.realized_right_whisker_transport (selected H) (edge r)
    change (horizontal (coordinates l) (coordinates r) ≫ C) ≫
      classOf (K.realizedPath2 (K.whiskerRightPath2 (selected H) (edge r))) =
      classOf ((ambient H).hcomp (Path.Homotopy.refl (path r))) ≫
        (horizontal (coordinates l') (coordinates r) ≫ _)
    rw [classOf_hcomp,classOf_refl,Category.assoc,h,←Category.assoc,←horizontal_comp,Category.comp_id,ih]
    have split := horizontal_comp (classOf (ambient H)) (coordinates l') (𝟙 (PObj (path r))) (coordinates r)
    rw [Category.id_comp] at split
    rw [split,Category.assoc]
    rfl
  | @right a b c l r r' H ih =>
    let C := classOf (K.realizedCompHomotopy (edge l) (edge r))
    have h := K.realized_left_whisker_transport (edge l) (selected H)
    change (horizontal (coordinates l) (coordinates r) ≫ C) ≫
      classOf (K.realizedPath2 (K.whiskerLeftPath2 (edge l) (selected H))) =
      classOf ((Path.Homotopy.refl (path l)).hcomp (ambient H)) ≫
        (horizontal (coordinates l) (coordinates r') ≫ _)
    rw [classOf_hcomp,classOf_refl,Category.assoc,h,←Category.assoc,←horizontal_comp,Category.comp_id,ih]
    have split := horizontal_comp (𝟙 (PObj (path l))) (coordinates l) (classOf (ambient H)) (coordinates r')
    rw [Category.id_comp] at split
    rw [split,Category.assoc]
    rfl
  | @unitL a b T =>
    change (horizontal (eqToHom (congrArg PObj (K.realizedRefl a).symm)) (coordinates T) ≫
      classOf (K.realizedTriangleHomotopy (K.compTriangle (K.reflPath a) (edge T)))) ≫
        classOf (K.realizedPath2 (K.leftUnitorPath2 (edge T))) =
        classOf (Path.Homotopy.reflTrans (path T)) ≫ coordinates T
    rw [Category.assoc,K.realized_left_unitor_transport,left_unit_shift (K.realizedRefl a)]
  | @unitR a b T =>
    change (horizontal (coordinates T) (eqToHom (congrArg PObj (K.realizedRefl b).symm)) ≫
      classOf (K.realizedTriangleHomotopy (K.compTriangle (edge T) (K.reflPath b)))) ≫
        classOf (K.realizedPath2 (K.rightUnitorPath2 (edge T))) =
        classOf (Path.Homotopy.transRefl (path T)) ≫ coordinates T
    rw [Category.assoc,K.realized_right_unitor_transport,right_unit_shift (K.realizedRefl b)]

def u {a b : K.Obj} (T : Expr K a b) :
    PObj (uniform T) ⟶ PObj (K.realizedEdge (edge T)) :=
  classOf (referenceTrack T) ≫ coordinates T

/-- Exact unital analytic normal form, including empty words and
arbitrary occurrences of the original chosen left or right unitors. -/
theorem unital_equal_duration_normal_form {a b : K.Obj} {T U : Expr K a b} (R : Route T U) :
    classOf (K.realizedPath2 (selected R)) =
      Groupoid.inv (u T) ≫ eqToHom (congrArg PObj (route_uniform R)) ≫ u U := by
  apply (cancel_epi (u T)).mp
  have h : u T ≫ classOf (K.realizedPath2 (selected R)) =
      eqToHom (congrArg PObj (route_uniform R)) ≫ u U := by
    unfold u
    rw [Category.assoc,native_transport,←Category.assoc,ambient_reference_class,Category.assoc]
  rw [h,←Category.assoc,Groupoid.comp_inv,Category.id_comp]

theorem native_unital_path3_equal_duration {a b : K.Obj} {T U : Expr K a b} (R S : Route T U) :
    Nonempty (K.Path3 (selected R) (selected S)) := by
  apply (K.path3_iff_relative_realized_tracks _ _).mpr
  apply (classOf_eq_iff _ _).mp
  rw [unital_equal_duration_normal_form,unital_equal_duration_normal_form]

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
