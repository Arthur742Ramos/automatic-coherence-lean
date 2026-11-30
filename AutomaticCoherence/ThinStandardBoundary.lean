module

public import Mathlib
public import AutomaticCoherence.FatBoundaryAttachmentHomeomorphism
public import AutomaticCoherence.FatRealizationPointFibres
public import AutomaticCoherence.SimplicialRealizationContinuousDescent

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory

private noncomputable def standardThinProjectionCharts (m : Nat) :
    RealizationChartMap (StdBlockSimplex.{u} m) (mk m).toTopObj where
  chart _ x := ⟨toTopMap (stdSimplex.objEquiv x),continuous_toTopMap _⟩
  agree f x p := toTopMap_comp_point f (stdSimplex.objEquiv x) p

noncomputable def standardThinProjection (m : Nat) :
    C(SSet.nnToTop.obj (StdBlockSimplex.{u} m),(mk m).toTopObj) :=
  (standardThinProjectionCharts m).descend

theorem standardThinProjection_chart {m : Nat} {a : SimplexCategory}
    (f : a ⟶ mk m) (p : a.toTopObj) :
    standardThinProjection.{u} m ((StdBlockSimplex.{u} m).characteristicMapAt a
      (stdSimplex.objEquiv.symm f) p) = toTopMap f p :=
  (standardThinProjectionCharts m).descend_characteristic _ _ _

noncomputable def standardThinSection (m : Nat) :
    C((mk m).toTopObj,SSet.nnToTop.obj (StdBlockSimplex.{u} m)) :=
  (StdBlockSimplex.{u} m).characteristicMapAt _ (stdBlockLabel (𝟙 (mk m)))

theorem standardThinProjection_section (m : Nat) (p : (mk m).toTopObj) :
    standardThinProjection.{u} m (standardThinSection.{u} m p)=p :=
  (standardThinProjection_chart (𝟙 (mk m)) p).trans (toTopMap_id_point _ _)

theorem standardThinSection_projection (m : Nat) (q : SSet.nnToTop.obj (StdBlockSimplex.{u} m)) :
    standardThinSection.{u} m (standardThinProjection.{u} m q)=q := by
  obtain ⟨a,x,p,rfl⟩ := (StdBlockSimplex.{u} m).exists_characteristic_preimage q
  let f := stdSimplex.objEquiv x
  change standardThinSection.{u} m (standardThinProjection.{u} m
    ((StdBlockSimplex.{u} m).characteristicMapAt _ (stdSimplex.objEquiv.symm f) p))=_
  rw [standardThinProjection_chart]
  have equiv : (StdBlockSimplex.{u} m).map f.op (stdBlockLabel (𝟙 (mk m)))=x := by
    apply stdSimplex.objEquiv.injective
    exact Category.comp_id f
  change (StdBlockSimplex.{u} m).characteristicMapAt (mk m) (stdBlockLabel (𝟙 (mk m))) (toTopMap f p)=
    (StdBlockSimplex.{u} m).characteristicMapAt (mk a) x p
  rw [←(StdBlockSimplex.{u} m).characteristicMapAt_naturality f,equiv]

noncomputable def standardThinHomeomorph (m : Nat) :
    SSet.nnToTop.obj (StdBlockSimplex.{u} m) ≃ₜ (mk m).toTopObj where
  toFun := standardThinProjection m
  invFun := standardThinSection m
  left_inv := standardThinSection_projection m
  right_inv := standardThinProjection_section m
  continuous_toFun := (standardThinProjection m).continuous
  continuous_invFun := (standardThinSection m).continuous

theorem standardThinProjection_fat (m : Nat) (q : (StdBlockSimplex.{u} m).fatRealization) :
    standardThinProjection.{u} m ((StdBlockSimplex.{u} m).fatToOrdinary q)=standardFatProjection.{u} m q := by
  refine Quot.inductionOn q ?_
  rintro ⟨⟨d,x⟩,p⟩
  let f := stdSimplex.objEquiv x
  change standardThinProjection.{u} m ((StdBlockSimplex.{u} m).characteristicMapAt (mk d) (stdSimplex.objEquiv.symm f) p)=_
  rw [standardThinProjection_chart]
  rfl

theorem standardThinProjection_boundary_range (m : Nat)
    (q : SSet.nnToTop.obj (StdBlockSimplex.{u} m)) :
    q ∈ Set.range (SSet.nnToTop.map (SSet.boundary.{u} m).ι) ↔
      standardThinProjection.{u} m q ∈ simplexCoordinateBoundary m := by
  obtain ⟨v,rfl⟩ := (StdBlockSimplex.{u} m).fatToOrdinary_surjective q
  rw [standardThinProjection_fat,←Subcomplex.fatRealization_range_iff (SSet.boundary.{u} m)]
  have h := standardFatBoundary_range.{u} m
  exact Set.ext_iff.mp h v

/-- Exact thin boundary parametrization, compatible with the actual
simplicial boundary, not a diagonal replacement of the prescribed face. -/
noncomputable def standardThinBoundaryHomeomorph (m : Nat) :
    SSet.nnToTop.obj (SSet.boundary.{u} m).toSSet ≃ₜ simplexCoordinateBoundary m := by
  let f := SSet.nnToTop.map (SSet.boundary.{u} m).ι
  let B := standardThinHomeomorph.{u} m
  let g (x : SSet.nnToTop.obj (SSet.boundary.{u} m).toSSet) : simplexCoordinateBoundary m :=
    ⟨B (f x),(standardThinProjection_boundary_range m (f x)).mp (Set.mem_range_self x)⟩
  have emb := (SSet.boundary.{u} m).realization_closedEmbedding
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      exact emb.isEmbedding.injective (B.injective (congrArg Subtype.val h))
    · intro p
      have E := (standardThinProjection_boundary_range m (B.symm p.val)).mpr
        (by change B (B.symm p.val) ∈ _; rw [B.apply_symm_apply]; exact p.property)
      obtain ⟨x,hx⟩ := E
      refine ⟨x,Subtype.ext ?_⟩
      change B (f x)=p.val
      rw [hx,B.apply_symm_apply]
  let U := Equiv.ofBijective g bij
  refine ⟨U,(B.continuous.comp f.hom.continuous).subtype_mk _,?_⟩
  apply emb.isEmbedding.isInducing.continuous_iff.mpr
  convert B.symm.continuous.comp continuous_subtype_val using 1
  funext p
  have pEq : B (f (U.symm p))=p.val := congrArg Subtype.val (U.apply_symm_apply p)
  exact B.injective (pEq.trans (B.apply_symm_apply _).symm)

end SSet
