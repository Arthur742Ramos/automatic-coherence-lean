module

public import AutomaticCoherence.SimplicialTopologicalCarrierBar
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- The disjoint union of genuine geometric cells of a simplicial
topological object, with both the internal point and the external
simplex coordinates visible. -/
def TopologicalBarPrepoint (T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :=
  Σ n : Nat, T.obj (op (mk n)) × (mk n).toTopObj

instance (T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : TopologicalSpace (TopologicalBarPrepoint T) :=
  inferInstanceAs (TopologicalSpace (Σ n : Nat, T.obj (op (mk n)) × (mk n).toTopObj))

/-- Literal generating coend relations; no unsupported claim that the
augmentation computes a homotopy equivalence. -/
inductive TopologicalBarRel (T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :
    TopologicalBarPrepoint T → TopologicalBarPrepoint T → Prop
  | glue {i j : Nat} (f : mk i ⟶ mk j) (x : T.obj (op (mk j))) (t : (mk i).toTopObj) :
      TopologicalBarRel T ⟨i,(T.map f.op) x,t⟩ ⟨j,x,toTopMap f t⟩

def TopologicalBarSpace (T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :=
  Quot (TopologicalBarRel T)

instance (T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : TopologicalSpace (TopologicalBarSpace T) :=
  inferInstanceAs (TopologicalSpace (Quot (TopologicalBarRel T)))

def topologicalBarRealization (T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : TopCat.{u} :=
  TopCat.of (TopologicalBarSpace T)

def topologicalBarInsert (T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :
    C(TopologicalBarPrepoint T,topologicalBarRealization T) :=
  ⟨Quot.mk _,continuous_quot_mk⟩

/-- Actual continuous descent under the quotient topology. It is also
applicable with a compact-open function space as target. -/
def topologicalBarDesc {T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {Z : Type*} [TopologicalSpace Z]
    (F : C(TopologicalBarPrepoint T,Z))
    (agree : ∀ a b, TopologicalBarRel T a b → F a=F b) :
    C(topologicalBarRealization T,Z) :=
  ⟨Quot.lift F agree,continuous_quot_lift agree F.continuous⟩

@[simp] theorem topologicalBarDesc_insert
    {T : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {Z : Type*} [TopologicalSpace Z]
    (F : C(TopologicalBarPrepoint T,Z))
    (agree : ∀ a b, TopologicalBarRel T a b → F a=F b) (x : TopologicalBarPrepoint T) :
    topologicalBarDesc F agree (topologicalBarInsert T x) = F x := rfl

/-- The continuous augmentation out of the actual topological bar
realization, not only from the individual object spaces. -/
noncomputable def carrierBarRealizedAugmentation (X : SSet.{u}) :
    C(topologicalBarRealization X.carrierBar,SSet.nnToTop.obj X) :=
  let F : C(TopologicalBarPrepoint X.carrierBar,SSet.nnToTop.obj X) :=
    ⟨fun x => X.carrierBarEvaluation (op (mk x.1)) x.2.1,
     continuous_sigma fun n => (X.carrierBarEvaluation (op (mk n))).continuous.comp continuous_fst⟩
  topologicalBarDesc F (by
    intro a b H
    cases H with
    | glue φ x t =>
      exact congrArg (fun g : (X.carrierBar.obj _ ⟶ SSet.nnToTop.obj X) => g x)
        (X.carrierBarAugmentation.naturality φ.op))

theorem continuous_sigma_product {ι : Type*} {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {f : (Sigma A × B) → Z}
    (h : ∀ i, Continuous (fun x : A i × B => f (⟨i,x.1⟩,x.2))) :
    Continuous f := by
  let g : (Σ i, A i × B) → Z := fun x => f (⟨x.1,x.2.1⟩,x.2.2)
  have hg : Continuous g := continuous_sigma h
  exact hg.comp Homeomorph.sigmaProdDistrib.continuous

/-- Forget only the internal coordinates; the external flag and its
barycentric coordinates form an actual point in the realization of
the ordinary nerve of carrier flags. -/
noncomputable def carrierBarForgetCoordinates (X : SSet.{u}) :
    C(topologicalBarRealization X.carrierBar,SSet.nnToTop.obj (CategoryTheory.nerve (X.Elementsᵒᵖ))) :=
  let F : C(TopologicalBarPrepoint X.carrierBar,
      SSet.nnToTop.obj (CategoryTheory.nerve (X.Elementsᵒᵖ))) :=
    ⟨fun x => (CategoryTheory.nerve (X.Elementsᵒᵖ)).characteristicMapAt (mk x.1) x.2.1.1 x.2.2,
      continuous_sigma fun n => continuous_sigma_product (fun z =>
        ((CategoryTheory.nerve (X.Elementsᵒᵖ)).characteristicMapAt (mk n) z).continuous.comp
          continuous_snd)⟩
  topologicalBarDesc F (by
    intro a b H
    cases H with
    | glue φ x t =>
      exact (CategoryTheory.nerve (X.Elementsᵒᵖ)).characteristicMapAt_naturality φ x.1 t)

end SSet
