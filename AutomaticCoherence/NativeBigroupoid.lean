module

public import AutomaticCoherence.NativeOtherNaturality
public import AutomaticCoherence.NativeFrontSeedUnconditional
public import AutomaticCoherence.HigherLambdaModel.Lambda.HorizontalFunctor
public import Mathlib

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Object wrapper separates the native 0-, 1-, and 2-morphism instances. -/
structure NativeBigroupoidObj (K : KanComplex) where
  vertex : K.Obj

open VerticalClasses in
/-- The original native Path3 quotient is the genuine local groupoid. -/
def localGroupoid (K : KanComplex) (a b : K.Obj) : Groupoid (K.PathSpace a b) where
  Hom p q := VerticalClasses.Hom K p q
  id p := identity K p
  comp h g := compose K h g
  id_comp h := identity_comp K h
  comp_id h := comp_identity K h
  assoc h g t := assoc K h g t
  inv h := inverse K h
  inv_comp h := inverse_comp K h
  comp_inv h := comp_inverse K h

namespace VerticalClasses

private theorem resolveRight (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} (x : Hom K p q) (y : Hom K q r) (z : Hom K p r)
    (e : compose K x y=z) : x=compose K z (inverse K y) := by
  calc
    x = compose K x (identity K q) := (comp_identity K x).symm
    _ = compose K x (compose K y (inverse K y)) := by rw [comp_inverse]
    _ = compose K (compose K x y) (inverse K y) := (assoc K x y _).symm
    _ = compose K z (inverse K y) := by rw [e]

private theorem resolveLeft (K : KanComplex) {a b : K.Obj}
    {p q r : K.PathSpace a b} (x : Hom K p q) (y : Hom K q r) (z : Hom K p r)
    (e : compose K x y=z) : y=compose K (inverse K x) z := by
  calc
    y = compose K (identity K q) y := (identity_comp K y).symm
    _ = compose K (compose K (inverse K x) x) y := by rw [inverse_comp]
    _ = compose K (inverse K x) (compose K x y) := assoc K _ x y
    _ = compose K (inverse K x) z := by rw [e]

private theorem leftUnitClass (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (h : Hom K p q) :
    whiskerLeft K (K.reflPath a) h =
      compose K (ofPath2 K (K.leftUnitorPath2 p))
        (compose K h (inverse K (ofPath2 K (K.leftUnitorPath2 q)))) := by
  refine Quotient.inductionOn h ?_
  intro η
  have e : compose K (whiskerLeft K (K.reflPath a) (ofPath2 K η))
      (ofPath2 K (K.leftUnitorPath2 q)) =
      compose K (ofPath2 K (K.leftUnitorPath2 p)) (ofPath2 K η) :=
    (equal_iff_path3 K _ _).mpr ⟨K.leftUnitorNaturalityPath3 η⟩
  rw [←assoc]
  exact resolveRight K _ _ _ e

private theorem rightUnitClass (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (h : Hom K p q) :
    whiskerRight K h (K.reflPath b) =
      compose K (ofPath2 K (K.rightUnitorPath2 p))
        (compose K h (inverse K (ofPath2 K (K.rightUnitorPath2 q)))) := by
  refine Quotient.inductionOn h ?_
  intro η
  have e : compose K (whiskerRight K (ofPath2 K η) (K.reflPath b))
      (ofPath2 K (K.rightUnitorPath2 q)) =
      compose K (ofPath2 K (K.rightUnitorPath2 p)) (ofPath2 K η) :=
    (equal_iff_path3 K _ _).mpr ⟨K.rightUnitorNaturality_native η⟩
  rw [←assoc]
  exact resolveRight K _ _ _ e

private theorem assocLastClass (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c)
    {r r' : K.PathSpace c d} (h : Hom K r r') :
    whiskerLeft K (K.compPath p q) h =
      compose K (ofPath2 K (K.associatorPath2 p q r))
        (compose K (whiskerLeft K p (whiskerLeft K q h))
          (inverse K (ofPath2 K (K.associatorPath2 p q r')))) := by
  refine Quotient.inductionOn h ?_
  intro η
  have e : compose K (whiskerLeft K (K.compPath p q) (ofPath2 K η))
      (ofPath2 K (K.associatorPath2 p q r')) =
      compose K (ofPath2 K (K.associatorPath2 p q r))
        (whiskerLeft K p (whiskerLeft K q (ofPath2 K η))) :=
    (equal_iff_path3 K _ _).mpr ⟨K.associatorNaturalityLast_native p q η⟩
  rw [←assoc]
  exact resolveRight K _ _ _ e

private theorem assocFirstClass (K : KanComplex) {a b c d : K.Obj}
    {p p' : K.PathSpace a b} (h : Hom K p p') (q : K.PathSpace b c) (r : K.PathSpace c d) :
    whiskerRight K h (K.compPath q r) =
      compose K (inverse K (ofPath2 K (K.associatorPath2 p q r)))
        (compose K (whiskerRight K (whiskerRight K h q) r)
          (ofPath2 K (K.associatorPath2 p' q r))) := by
  refine Quotient.inductionOn h ?_
  intro η
  have e : compose K (ofPath2 K (K.associatorPath2 p q r))
      (whiskerRight K (ofPath2 K η) (K.compPath q r)) =
      compose K (whiskerRight K (whiskerRight K (ofPath2 K η) q) r)
        (ofPath2 K (K.associatorPath2 p' q r)) :=
    (equal_iff_path3 K _ _).mpr ⟨K.symmPath3 (K.associatorNaturalityFirst_native η q r)⟩
  exact resolveLeft K _ _ _ e

private theorem assocMiddleClass (K : KanComplex) {a b c d : K.Obj}
    (p : K.PathSpace a b) {q q' : K.PathSpace b c} (h : Hom K q q') (r : K.PathSpace c d) :
    whiskerRight K (whiskerLeft K p h) r =
      compose K (ofPath2 K (K.associatorPath2 p q r))
        (compose K (whiskerLeft K p (whiskerRight K h r))
          (inverse K (ofPath2 K (K.associatorPath2 p q' r)))) := by
  refine Quotient.inductionOn h ?_
  intro η
  exact (equal_iff_path3 K _ _).mpr ⟨K.mixedWitness_native p η r⟩

private theorem pentagonClass (K : KanComplex) {a b c d e : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) (r : K.PathSpace c d) (s : K.PathSpace d e) :
    compose K (whiskerRight K (ofPath2 K (K.associatorPath2 p q r)) s)
      (compose K (ofPath2 K (K.associatorPath2 p (K.compPath q r) s))
        (whiskerLeft K p (ofPath2 K (K.associatorPath2 q r s)))) =
      compose K (ofPath2 K (K.associatorPath2 (K.compPath p q) r s))
        (ofPath2 K (K.associatorPath2 p q (K.compPath r s))) := by
  rw [←assoc]
  exact (equal_iff_path3 K _ _).mpr ⟨K.symmPath3 (K.pentagonWitness_native p q r s)⟩

private theorem triangleClass (K : KanComplex) {a b c : K.Obj}
    (p : K.PathSpace a b) (q : K.PathSpace b c) :
    compose K (ofPath2 K (K.associatorPath2 p (K.reflPath b) q))
      (whiskerLeft K p (ofPath2 K (K.leftUnitorPath2 q))) =
    whiskerRight K (ofPath2 K (K.rightUnitorPath2 p)) q :=
  (equal_iff_path3 K _ _).mpr ⟨K.trianglePath3 p q⟩

end VerticalClasses

open VerticalClasses in
private def localIso (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) : @CategoryTheory.Iso (K.PathSpace a b) (localGroupoid K a b).toCategory p q := by
  letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
  exact {
    hom := ofPath2 K η
    inv := inverse K (ofPath2 K η)
    hom_inv_id := comp_inverse K (ofPath2 K η)
    inv_hom_id := inverse_comp K (ofPath2 K η) }

/-- The original selected native recipes define a genuine unital
Mathlib bicategory, with local groupoids. No reflection or stronger
coherence structure is assumed. -/
noncomputable def KanComplex.nativeBicategory (K : KanComplex) : Bicategory (NativeBigroupoidObj K) where
  Hom a b := K.PathSpace a.vertex b.vertex
  id a := K.reflPath a.vertex
  comp p q := K.compPath p q
  homCategory a b := (localGroupoid K a.vertex b.vertex).toCategory
  whiskerLeft := fun {_ _ _} p {_ _} η => VerticalClasses.whiskerLeft K p η
  whiskerRight η q := VerticalClasses.whiskerRight K η q
  associator p q r := localIso K (K.associatorPath2 p q r)
  leftUnitor p := localIso K (K.leftUnitorPath2 p)
  rightUnitor p := localIso K (K.rightUnitorPath2 p)
  whiskerLeft_id p q := VerticalClasses.whiskerLeft_identity K p q
  whiskerLeft_comp := fun {_ _ _} p {_ _ _} f g => VerticalClasses.whiskerLeft_compose K p f g
  id_whiskerLeft η := VerticalClasses.leftUnitClass K η
  comp_whiskerLeft := fun {_ _ _ _} p q {_ _} η => VerticalClasses.assocLastClass K p q η
  id_whiskerRight p q := VerticalClasses.whiskerRight_identity K p q
  comp_whiskerRight f g q := VerticalClasses.whiskerRight_compose K f g q
  whiskerRight_id η := VerticalClasses.rightUnitClass K η
  whiskerRight_comp η q r := VerticalClasses.assocFirstClass K η q r
  whisker_assoc := fun {_ _ _ _} p {_ _} η r => VerticalClasses.assocMiddleClass K p η r
  whisker_exchange η θ := (VerticalClasses.whisker_interchange K η θ).symm
  pentagon p q r s := VerticalClasses.pentagonClass K p q r s
  triangle p q := VerticalClasses.triangleClass K p q


/-- Every native edge is an actual adjoint equivalence in the bundled
bicategory. The inverse is the original selected inverse path; Mathlib's
adjointification corrects the counit to satisfy the triangle. -/
noncomputable def KanComplex.nativePathEquivalence (K : KanComplex) {a b : NativeBigroupoidObj K}
    (p : K.PathSpace a.vertex b.vertex) :
    @Bicategory.Equivalence (NativeBigroupoidObj K) K.nativeBicategory a b := by
  letI : Bicategory (NativeBigroupoidObj K) := K.nativeBicategory
  letI : Groupoid (K.PathSpace a.vertex a.vertex) := localGroupoid K a.vertex a.vertex
  exact Bicategory.Equivalence.mkOfAdjointifyCounit
    (localIso K (K.rightInversePath2 p)).symm
    (localIso K (K.leftInversePath2 p))

@[simp] theorem KanComplex.nativePathEquivalence_forward (K : KanComplex) {a b : NativeBigroupoidObj K}
    (p : K.PathSpace a.vertex b.vertex) :
    letI : Bicategory (NativeBigroupoidObj K) := K.nativeBicategory
    (K.nativePathEquivalence p).hom = p := rfl

@[simp] theorem KanComplex.nativePathEquivalence_inverse (K : KanComplex) {a b : NativeBigroupoidObj K}
    (p : K.PathSpace a.vertex b.vertex) :
    letI : Bicategory (NativeBigroupoidObj K) := K.nativeBicategory
    (K.nativePathEquivalence p).inv = K.invPath p := rfl

end HigherLambdaModel.Lambda.ExtensionalKan
