module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.TopologicalSimplicialBarRealization
public import AutomaticCoherence.RealizationCanonicalNormalization

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- Keep every original simplex (including degenerate ones) as an
occurrence, but permit only injective ordinal maps between them. -/
structure MonicCarrier (X : SSet.{u}) where
  occurrence : X.Elementsᵒᵖ

instance (X : SSet.{u}) : Category (MonicCarrier X) where
  Hom a b := {f : a.occurrence ⟶ b.occurrence // Mono (carrierOrdinalMap f)}
  id a := ⟨𝟙 a.occurrence,by change Mono (𝟙 _); infer_instance⟩
  comp f g := ⟨f.val≫g.val,by
    rw [carrierOrdinalMap_comp]
    haveI := f.property
    haveI := g.property
    infer_instance⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def monicCarrierInclusion (X : SSet.{u}) : MonicCarrier X ⥤ X.Elementsᵒᵖ where
  obj a := a.occurrence
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The same last-vertex map on the genuinely indexed injective flags. -/
def monicCarrierLastVertex (X : SSet.{u}) :
    CategoryTheory.nerve (MonicCarrier X) ⟶ X :=
  CategoryTheory.nerveMap (X.monicCarrierInclusion) ≫ X.carrierFlagLastVertex

/-- Original cells retain their full arity in the fat realization.
Only the face-attachment (mono) relations are imposed. -/
def FatCell (X : SSet.{u}) := Σ n : Nat, X.obj (op (mk n))

def FatPrepoint (X : SSet.{u}) :=
  Σ u : FatCell X, (mk u.1).toTopObj

instance (X : SSet.{u}) : TopologicalSpace (FatPrepoint X) :=
  inferInstanceAs (TopologicalSpace (Σ u : FatCell X, (mk u.1).toTopObj))

inductive FatRel (X : SSet.{u}) : FatPrepoint X → FatPrepoint X → Prop
  | glue {m n : Nat} (f : mk m ⟶ mk n) (hf : Mono f)
      (x : X.obj (op (mk n))) (q : (mk m).toTopObj) :
      FatRel X ⟨⟨m,X.map f.op x⟩,q⟩ ⟨⟨n,x⟩,toTopMap f q⟩

def FatSpace (X : SSet.{u}) := Quot (FatRel X)

instance (X : SSet.{u}) : TopologicalSpace (FatSpace X) :=
  inferInstanceAs (TopologicalSpace (Quot (FatRel X)))

def fatRealization (X : SSet.{u}) : TopCat.{u} := TopCat.of (FatSpace X)

def fatCharacteristic (X : SSet.{u}) {n : Nat} (x : X.obj (op (mk n))) :
    C((mk n).toTopObj,X.fatRealization) :=
  ⟨fun p => Quot.mk _ ⟨⟨n,x⟩,p⟩,continuous_quot_mk.comp continuous_sigmaMk⟩

theorem fatCharacteristic_mono_naturality (X : SSet.{u}) {m n : Nat}
    (f : mk m ⟶ mk n) [Mono f] (x : X.obj (op (mk n))) (p : (mk m).toTopObj) :
    X.fatCharacteristic (X.map f.op x) p = X.fatCharacteristic x (toTopMap f p) :=
  Quot.sound (FatRel.glue f inferInstance x p)

/-- Actual continuous comparison between face-only and ordinary
realization. This does not yet claim they have the same homotopy type. -/
noncomputable def fatToOrdinary (X : SSet.{u}) : C(X.fatRealization,SSet.nnToTop.obj X) := by
  let f : FatPrepoint X → SSet.nnToTop.obj X := fun p => X.characteristicMapAt (mk p.1.1) p.1.2 p.2
  have cont : Continuous f := continuous_sigma fun c => (X.characteristicMapAt (mk c.1) c.2).continuous
  have rel : ∀ x y, FatRel X x y → f x=f y := by
    intro x y r
    cases r with
    | glue g m a t => exact X.characteristicMapAt_naturality g a t
  exact ⟨Quot.lift f rel,continuous_quot_lift rel cont⟩

/-- Positive-face normal form for fat realization, deliberately keeping
the original simplex label even if it is a degeneracy. -/
def FatInterior (X : SSet.{u}) :=
  Σ c : FatCell X, {q : (mk c.1).toTopObj // ∀ j, 0<q.val j}

private noncomputable def fatPositive (X : SSet.{u}) (P : FatPrepoint X) : FatInterior X := by
  let e := barycentricPositiveFace P.2
  let n := e.choose
  let i := e.choose_spec.choose
  let q := e.choose_spec.choose_spec.choose_spec.choose
  have pos := e.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  exact ⟨⟨n,X.map i.op P.1.2⟩,⟨q,pos⟩⟩

private theorem fatPositive_of_face (X : SSet.{u}) {m n : Nat}
    (x : X.obj (op (mk n))) (p : (mk n).toTopObj)
    (f : mk m ⟶ mk n) [Mono f] (q : (mk m).toTopObj)
    (pos : ∀ j, 0<q.val j) (e : toTopMap f q=p) :
    fatPositive X ⟨⟨n,x⟩,p⟩ = ⟨⟨m,X.map f.op x⟩,⟨q,pos⟩⟩ := by
  let R := barycentricPositiveFace p
  let d := R.choose
  let g := R.choose_spec.choose
  letI : Mono g := R.choose_spec.choose_spec.choose
  let t := R.choose_spec.choose_spec.choose_spec.choose
  have ht : toTopMap g t = p := R.choose_spec.choose_spec.choose_spec.choose_spec.1
  have pt : ∀ j, 0<t.val j := R.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  change (⟨⟨d,X.map g.op x⟩,⟨t,pt⟩⟩ : FatInterior X) = _
  have dd : m=d := positive_mono_rep_dim_eq f g q t pos pt (e.trans ht.symm)
  subst m
  have ff : f=g := positive_mono_rep_map_eq f g q t pos pt (e.trans ht.symm)
  subst f
  have qt : q=t := toTopMap_injective_of_mono g (e.trans ht.symm)
  subst q
  rfl

private theorem fatPositive_naturality (X : SSet.{u}) (a b : FatPrepoint X)
    (h : FatRel X a b) : fatPositive X a = fatPositive X b := by
  cases h with
  | @glue m n f mono x q =>
    letI : Mono f := mono
    obtain ⟨k,g,mg,t,ht,pt,_⟩ := barycentricPositiveFace q
    letI : Mono g := mg
    rw [fatPositive_of_face X (X.map f.op x) q g t pt ht,
      fatPositive_of_face X x (toTopMap f q) (g≫f) t pt
        ((toTopMap_comp_point g f t).trans (congrArg (toTopMap f) ht))]
    rw [op_comp,FunctorToTypes.map_comp_apply]

/-- Face-only geometric gluing has unique full positive coordinates and
a unique original carrier, with no Eilenberg-Zilber contraction. This
makes repeated original face incidences actual distinct occurrences. -/
noncomputable def fatInteriorEquiv (X : SSet.{u}) : FatInterior X ≃ X.fatRealization where
  toFun p := X.fatCharacteristic p.1.2 p.2.val
  invFun p := Quot.lift (fatPositive X) (fatPositive_naturality X) p
  left_inv p := by
    rcases p with ⟨⟨n,x⟩,⟨q,h⟩⟩
    change fatPositive X ⟨⟨n,x⟩,q⟩=_
    rw [fatPositive_of_face X x q (𝟙 (mk n)) q h (toTopMap_id_point _ _),
      op_id,FunctorToTypes.map_id_apply]
  right_inv p := by
    refine Quot.inductionOn p ?_
    rintro ⟨⟨n,x⟩,q⟩
    let t := barycentricPositiveFace q
    let k := t.choose
    let f := t.choose_spec.choose
    letI : Mono f := t.choose_spec.choose_spec.choose
    let s := t.choose_spec.choose_spec.choose_spec.choose
    have h : toTopMap f s=q := t.choose_spec.choose_spec.choose_spec.choose_spec.1
    change X.fatCharacteristic (X.map f.op x) s = X.fatCharacteristic x q
    rw [fatCharacteristic_mono_naturality,h]

end SSet
