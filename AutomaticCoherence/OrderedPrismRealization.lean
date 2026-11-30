module

public import Mathlib
public import AutomaticCoherence.OrderedPrismNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet.OrderedPrismMass
open SimplexCategory unitInterval
universe u
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

def pairOrd (f : P→o Q) : (P×Fin 2) →o (Q×Fin 2) :=
  ⟨fun p => (f p.1,p.2),fun _ _ h => ⟨f.monotone h.1,h.2⟩⟩

theorem nerveMap_comp {R : Type} [PartialOrder R] (f : P→o Q) (g : Q→o R) :
    orderedNerveMap.{u} (g.comp f)=orderedNerveMap.{u} f ≫ orderedNerveMap.{u} g := rfl

noncomputable def prismCharts (P : Type) [PartialOrder P]
    (A : (orderedNerve.{u} P).Subcomplex) :
    RealizationChartMap A.toSSet C(I,SSet.nnToTop.obj (orderedNerve.{u} (P×Fin 2))) where
  chart a x := (((SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd x.val.down))).hom.comp
    (standardPrism.{u} a.len)).comp ⟨Prod.swap,continuous_swap⟩).curry
  agree := by
    intro a b f x z
    induction a using SimplexCategory.rec
    induction b using SimplexCategory.rec
    apply ContinuousMap.ext
    intro t
    change SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd (x.val.down.comp f.toOrderHom)))
      (standardPrism.{u} _ (t,z)) =
        SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd x.val.down)) (standardPrism.{u} _ (t,toTopMap f z))
    have eq : pairOrd (x.val.down.comp f.toOrderHom) =
        (pairOrd x.val.down).comp (ordinalProduct f.toOrderHom) := rfl
    rw [eq,nerveMap_comp,Functor.map_comp]
    change SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd x.val.down))
      (SSet.nnToTop.map (orderedNerveMap.{u} (ordinalProduct f.toOrderHom)) (standardPrism.{u} _ (t,z)))=_
    rw [standardPrism_natural]
    rfl

/-- Actual geometric product prism on any ordered nerve subcomplex,
defined by chart descent on the realization of that exact subcomplex. -/
noncomputable def realizePrism (A : (orderedNerve.{u} P).Subcomplex) :
    C(I × SSet.nnToTop.obj A.toSSet,SSet.nnToTop.obj (orderedNerve.{u} (P×Fin 2))) :=
  (prismCharts P A).descend.uncurry.comp ⟨Prod.swap,continuous_swap⟩

theorem realizePrism_chart (A : (orderedNerve.{u} P).Subcomplex)
    (a : SimplexCategory) (x : A.toSSet.obj (op a)) (w : a.toTopObj) (t : I) :
    realizePrism A (t,A.toSSet.characteristicMapAt a x w) =
      SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd x.val.down)) (standardPrism.{u} a.len (t,w)) := by
  change ((prismCharts P A).descend (A.toSSet.characteristicMapAt a x w)) t=_
  rw [RealizationChartMap.descend_characteristic]
  rfl

theorem realizePrism_end (A : (orderedNerve.{u} P).Subcomplex) (s : Fin 2)
    (z : SSet.nnToTop.obj A.toSSet) :
    realizePrism A ((if s=0 then 0 else 1),z) =
      SSet.nnToTop.map (A.ι ≫ OrdinalCarrierData.endpoint s) z := by
  obtain ⟨n,x,w,rfl⟩ := A.toSSet.exists_characteristic_preimage z
  rw [realizePrism_chart,standardPrism_end,characteristicMapAt_map,characteristicMapAt_map]
  rfl

def prismFst (P : Type) [PartialOrder P] : orderedNerve.{u} (P×Fin 2) ⟶ orderedNerve.{u} P :=
  orderedNerveMap ⟨Prod.fst,fun _ _ h => h.1⟩

def prismOver (A : (orderedNerve.{u} P).Subcomplex) : (orderedNerve.{u} (P×Fin 2)).Subcomplex where
  obj a := {p | (prismFst P).app a p ∈ A.obj a}
  map f _ hp := A.map f hp

def prismChartOver (A : (orderedNerve.{u} P).Subcomplex) {n : ℕ}
    (x : A.toSSet.obj (op (mk n))) :
    orderedNerve.{u} (Fin (n+1)×Fin 2) ⟶ (prismOver A).toSSet where
  app a := ↾fun p => ⟨(orderedNerveMap.{u} (pairOrd x.val.down)).app a p,by
    let f : a.unop ⟶ mk n := Hom.mk ⟨fun i => (p.down i).1,fun _ _ h => (p.down.monotone h).1⟩
    exact A.map f.op x.property⟩
  naturality _ _ _ := rfl

/-- Covers the actual marked source subcomplex, not merely selected
vertices: the entire geometric time-strip lies in its exact native
product preimage. -/
theorem realizePrism_in_marked (A B : (orderedNerve.{u} P).Subcomplex)
    (inc : B ≤ A) (t : I) (z : SSet.nnToTop.obj B.toSSet) :
    realizePrism A (t,SSet.nnToTop.map (Subfunctor.homOfLe inc) z) ∈
      Set.range (SSet.nnToTop.map (prismOver B).ι) := by
  obtain ⟨n,x,w,rfl⟩ := B.toSSet.exists_characteristic_preimage z
  rw [characteristicMapAt_map,realizePrism_chart]
  refine ⟨SSet.nnToTop.map (prismChartOver B x) (standardPrism.{u} n (t,w)),?_⟩
  have e : prismChartOver B x ≫ (prismOver B).ι = orderedNerveMap.{u} (pairOrd x.val.down) := rfl
  have eq := congrArg (fun m => SSet.nnToTop.map m (standardPrism.{u} n (t,w))) e
  change SSet.nnToTop.map (prismChartOver B x ≫ (prismOver B).ι) (standardPrism.{u} n (t,w)) =
    SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd x.val.down)) (standardPrism.{u} n (t,w)) at eq
  rw [Functor.map_comp] at eq
  exact eq


theorem realizePrism_natural (f : P→o Q)
    (A : (orderedNerve.{u} P).Subcomplex) (B : (orderedNerve.{u} Q).Subcomplex)
    (h : A.toSSet ⟶ B.toSSet) (compatible : h ≫ B.ι = A.ι ≫ orderedNerveMap f)
    (t : I) (z : SSet.nnToTop.obj A.toSSet) :
    SSet.nnToTop.map (orderedNerveMap.{u} (pairOrd f)) (realizePrism A (t,z)) =
      realizePrism B (t,SSet.nnToTop.map h z) := by
  obtain ⟨n,x,p,rfl⟩ := A.toSSet.exists_characteristic_preimage z
  rw [characteristicMapAt_map,realizePrism_chart,realizePrism_chart]
  have hpoint : (h.app _ x).val.down=f.comp x.val.down :=
    by have hc := ConcreteCategory.congr_hom (NatTrans.congr_app compatible (op (mk n))) x
       exact congrArg ULift.down hc
  rw [hpoint]
  have eq : pairOrd (f.comp x.val.down)=(pairOrd f).comp (pairOrd x.val.down) := rfl
  rw [eq,nerveMap_comp,Functor.map_comp]
  rfl

end SSet.OrderedPrismMass
