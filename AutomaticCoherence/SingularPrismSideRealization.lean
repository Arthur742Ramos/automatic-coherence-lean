module

public import Mathlib
public import AutomaticCoherence.SingularOrdinaryPrismRoundTrip
public import AutomaticCoherence.RealizationSubcomplexEmbedding
public import AutomaticCoherence.TopologicalFaceCoordinates

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath OrderedPrismMass
universe u

def ordinaryPrismSide (n : ℕ) : (Prism.{u} (mk n)).Subcomplex where
  obj a := {p | isProper p}
  map f p h := by
    change ¬ Function.Surjective
      ((projection p).toOrderHom.comp f.unop.toOrderHom)
    exact fun surj => h (fun y => let ⟨i,e⟩ := surj y; ⟨f.unop.toOrderHom i,e⟩)

def ordinaryPrismSideToCylinder (n : ℕ) :
    (ordinaryPrismSide.{u} n).toSSet ⟶ cylinder (SSet.boundary.{u} n).toSSet where
  app a := ↾fun p => (markedLabel p.val p.property,ULift.up (time (a:=a.unop) (b:=mk n) p.val))
  naturality a b f := by
    ext p
    apply Prod.ext
    · apply Subtype.ext; apply stdSimplex.objEquiv.injective
      change stdSimplex.objEquiv (projectedLabel ((Prism.{u} (mk n)).map f p.val)) =
        f.unop ≫ stdSimplex.objEquiv (projectedLabel p.val)
      rw [projectedLabel,Equiv.apply_symm_apply,projectedLabel,Equiv.apply_symm_apply]
      rfl
    · rfl

def standardPrismIntoSide {m : ℕ} (i : Fin (m+2)) :
    Prism.{u} (mk m) ⟶ (ordinaryPrismSide.{u} (m+1)).toSSet where
  app a := ↾fun p => ⟨(prismMap (δ i)).app a p,by
    intro h
    obtain ⟨k,e⟩ := h i
    exact ordinalFactor_missed (projection p) i k e⟩
  naturality a b f := by
    ext p
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((prismMap (δ i)).naturality f) p

theorem standardPrismSide_range {m : ℕ} (z : I×simplexCoordinateBoundary (m+1)) :
    standardPrism.{u} (m+1) (z.1,z.2.val) ∈
      Set.range (SSet.nnToTop.map (ordinaryPrismSide.{u} (m+1)).ι) := by
  obtain ⟨i,hi⟩ := z.2.property
  obtain ⟨x,hx⟩ := topFace_image i z.2.val hi
  refine ⟨SSet.nnToTop.map (standardPrismIntoSide i) (standardPrism.{u} m (z.1,x)),?_⟩
  have E := DFunLike.congr_fun (congrArg (fun F => (SSet.nnToTop.map F).hom)
    (show standardPrismIntoSide.{u} i ≫ (ordinaryPrismSide.{u} (m+1)).ι=prismMap (δ i) from rfl)) 
    (standardPrism.{u} m (z.1,x))
  simp only [Functor.map_comp] at E
  change SSet.nnToTop.map (ordinaryPrismSide.{u} (m+1)).ι
    (SSet.nnToTop.map (standardPrismIntoSide i) (standardPrism.{u} m (z.1,x))) =
    SSet.nnToTop.map (prismMap (δ i)) (standardPrism.{u} m (z.1,x)) at E
  rw [E]
  have en := standardPrism_natural.{u} (n:=m) (m:=m+1) (δ i).toOrderHom (z.1,x)
  change SSet.nnToTop.map (prismMap (δ i)) (standardPrism.{u} m (z.1,x)) =
    standardPrism.{u} (m+1) (z.1,toTopMap (δ i) x) at en
  rw [en,hx]

/-- Actual native side realization, using exactly the geometric points on
the literal marked prism and the closed embedding of its subcomplex. -/
noncomputable def standardPrismSide (m : ℕ) :
    C(I×simplexCoordinateBoundary (m+1),
      SSet.nnToTop.obj (ordinaryPrismSide.{u} (m+1)).toSSet) := by
  let G (z : I×simplexCoordinateBoundary (m+1)) := (standardPrismSide_range.{u} z).choose
  refine ⟨G, (ordinaryPrismSide.{u} (m+1)).realization_closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr ?_⟩
  have e : (fun z => SSet.nnToTop.map (ordinaryPrismSide.{u} (m+1)).ι (G z)) =
      fun z : I×simplexCoordinateBoundary (m+1) => standardPrism.{u} (m+1) (z.1,z.2.val) :=
    funext fun z => (standardPrismSide_range.{u} z).choose_spec
  rw [show (fun z => SSet.nnToTop.map (ordinaryPrismSide.{u} (m+1)).ι (G z)) =
    (SSet.nnToTop.map (ordinaryPrismSide.{u} (m+1)).ι) ∘ G from rfl] at e
  rw [e]
  exact (standardPrism.{u} (m+1)).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem standardPrismSide_inclusion {m : ℕ} (z : I×simplexCoordinateBoundary (m+1)) :
    SSet.nnToTop.map (ordinaryPrismSide.{u} (m+1)).ι (standardPrismSide.{u} m z) =
      standardPrism.{u} (m+1) (z.1,z.2.val) :=
  (standardPrismSide_range.{u} z).choose_spec

end SSet
