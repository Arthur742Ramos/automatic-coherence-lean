module

public import Mathlib
public import AutomaticCoherence.OrderedDescendantPointChart

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Topology
open scoped BigOperators NNReal
namespace SSet
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
open private label_finite from OrderedDescendantSimplicialSet
universe u

noncomputable section

variable {n k : Nat} (order : LinearOrder (ActiveVertex n (k+1)))
private abbrev Y (n k : Nat) (order : LinearOrder (ActiveVertex n (k+1))) := orderedDescendantSSet.{u} n k order
private abbrev L (n k : Nat) := Label (Fin (n+1)) (k+1)
private abbrev Stock (n k : Nat) := {T : Finset (L n k) // Descendant Finset.univ (k+1) T}

private def activeStockEmbedding (T : Stock n k) : ↥T.val ↪ ActiveVertex n (k+1) where
  toFun v := ⟨v.val,⟨T.val,T.property,v.property⟩⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun x : ActiveVertex n (k+1) => x.val) e)

private def sortedStock (T : Stock n k) : Finset (ActiveVertex n (k+1)) :=
  (Finset.univ : Finset ↥T.val).map (activeStockEmbedding T)

private theorem sortedStock_mem (T : Stock n k) (v : ActiveVertex n (k+1)) :
    v∈sortedStock T ↔ v.val∈T.val := by
  constructor
  · rintro h
    obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
    exact congrArg (fun z : ActiveVertex n (k+1) => z.val) e ▸ j.property
  · intro h
    exact Finset.mem_map.mpr ⟨⟨v.val,h⟩,Finset.mem_univ _,Subtype.ext rfl⟩

private theorem sortedStock_card (T : Stock n k) : (sortedStock T).card = T.val.card := by
  simp [sortedStock]

private def stockDimension (T : Stock n k) : Nat := T.val.card-1

private theorem stockCard (T : Stock n k) : (sortedStock T).card=stockDimension T+1 := by
  rw [sortedStock_card]
  have ne : T.val.Nonempty := T.property.nonempty (Finset.univ_nonempty)
  have pos := ne.card_pos
  unfold stockDimension
  omega

private noncomputable def stockVertex (T : Stock n k) (i : Fin (stockDimension T+1)) :
    ActiveVertex n (k+1) := by
  letI := order
  exact ((sortedStock T).orderIsoOfFin (stockCard T) i).val

private def stockChart (T : Stock n k) : (Y n k order).obj (op (mk (stockDimension T))) := by
  letI := order
  let E := (sortedStock T).orderIsoOfFin (stockCard T)
  let f : Fin (stockDimension T+1) →o ActiveVertex n (k+1) :=
    ⟨stockVertex order T,fun i j h => E.monotone h⟩
  exact ULift.up ⟨f,⟨T.val,T.property,fun i =>
    (sortedStock_mem T _).mp ((E i).property)⟩⟩

private def stockChar (T : Stock n k) :
    C((mk (stockDimension T)).toTopObj,SSet.nnToTop.obj (Y n k order)) :=
  (Y n k order).characteristicMapAt _ (stockChart order T)

private theorem all_stockChar_cover (z : SSet.nnToTop.obj (Y n k order)) :
    ∃ T : Stock n k, z ∈ Set.range (stockChar order T) := by
  letI := order
  obtain ⟨d,P,w,rfl⟩ := (Y n k order).exists_characteristic_preimage z
  obtain ⟨T,hT,sub⟩ := P.down.property
  let U : Stock n k := ⟨T,hT⟩
  let iso := (sortedStock U).orderIsoOfFin (stockCard U)
  let g : Fin (d+1) →o Fin (stockDimension U+1) :=
    ⟨fun i => iso.symm ⟨P.down.val i,(sortedStock_mem U _).mpr (sub i)⟩,fun i j h =>
      iso.symm.monotone (P.down.val.monotone h)⟩
  let f : mk d ⟶ mk (stockDimension U) := SimplexCategory.Hom.mk g
  have maps : (Y n k order).map f.op (stockChart order U)=P := by
    apply ULift.ext
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    change (iso (iso.symm ⟨P.down.val i,(sortedStock_mem U _).mpr (sub i)⟩)).val = _
    rw [iso.apply_symm_apply]
  refine ⟨U,toTopMap f w,?_⟩
  unfold stockChar
  rw [←(Y n k order).characteristicMapAt_naturality,maps]

private theorem stockSum {T : Stock n k} {R : Type*} [AddCommMonoid R] (f : L n k → R) :
    ∑ i : Fin (stockDimension T+1), f (stockVertex order T i).val =
      ∑ j ∈ T.val, f j := by
  classical
  letI := order
  let E := (sortedStock T).orderIsoOfFin (stockCard T)
  let p := activeStockEmbedding T
  calc
    _ = ∑ a : ↥(sortedStock T), f a.val.val :=
      Fintype.sum_equiv E.toEquiv _ _ (fun _ => rfl)
    _ = ∑ a ∈ sortedStock T, f a.val := by
      exact Finset.sum_coe_sort (sortedStock T) (fun a => f a.val)
    _ = _ := by
      rw [sortedStock,Finset.sum_map]
      exact Finset.sum_coe_sort T.val f

private theorem stock_geometric_preimage (T : Stock n k) (z : (mk n).toTopObj)
    (mem : z∈standardCell n (k+1) T.val) :
    ∃ w : (mk (stockDimension T)).toTopObj,
      orderedGridCoordinates.{u} order (stockChar order T w)=z := by
  classical
  obtain ⟨coeff,W,he⟩ := mem
  let v (i : Fin (stockDimension T+1)) := stockVertex order T i
  have inT (i : Fin (stockDimension T+1)) : (v i).val∈T.val :=
    (sortedStock_mem T _).mp (((sortedStock T).orderIsoOfFin (stockCard T) i).property)
  let V (i : Fin (stockDimension T+1)) : NNReal := ⟨coeff (v i).val,W.1 _ (inT i)⟩
  let w : (mk (stockDimension T)).toTopObj :=
    ⟨V,NNReal.eq (by
      change ((∑ i, V i : NNReal) : ℝ)=1
      rw [NNReal.coe_sum]
      exact (stockSum order coeff).trans W.2)⟩
  refine ⟨w,?_⟩
  have pointE := orderedGridCoordinates_chart order (stockChart.{u} order T) w
  change orderedGridCoordinates order (stockChar order T w)=_ at pointE
  rw [pointE]
  apply toTopObj.ext
  funext i
  apply NNReal.eq
  have eq := congrFun he i
  rw [Finset.sum_apply] at eq
  simp only [Pi.smul_apply,smul_eq_mul] at eq
  change ((∑ j, V j * (v j).coord.val i : NNReal) : ℝ) = _
  rw [NNReal.coe_sum]
  simp only [NNReal.coe_mul,ActiveVertex.coord_eq]
  exact (stockSum order (fun a => coeff a*point (e n) (k+1) a i)).trans eq.symm

theorem orderedGridCoordinates_surjective : Function.Surjective (orderedGridCoordinates.{u} order) := by
  intro z
  obtain ⟨T,dT,hT⟩ := standardFace_cover_at_depth n (k+1) z Finset.univ (by simp)
  obtain ⟨w,eq⟩ := stock_geometric_preimage order ⟨T,dT⟩ z hT
  exact ⟨stockChar order ⟨T,dT⟩ w,eq⟩

theorem orderedGridCoordinates_isCompact : IsCompact (Set.univ : Set (SSet.nnToTop.obj (Y n k order))) := by
  classical
  letI := label_finite n (k+1)
  letI : Fintype (L n k) := Fintype.ofFinite _
  letI : Finite (Stock n k) := inferInstance
  letI : Fintype (Stock n k) := Fintype.ofFinite _
  rw [show (Set.univ : Set (SSet.nnToTop.obj (Y n k order)))=⋃ T : Stock n k, Set.range (stockChar order T) from by
    ext z
    exact (iff_true_intro (Set.mem_iUnion.mpr (all_stockChar_cover order z))).symm]
  apply isCompact_iUnion
  intro T
  letI := toTopObj_compact (mk (stockDimension T))
  exact isCompact_range (stockChar order T).continuous

/-- Geometric realization of the actual ordered finite barycentric
descendant grid is homeomorphic to the original standard simplex.
The forward map is precisely the affine map used for tagging. -/
noncomputable def orderedGridHomeomorph : SSet.nnToTop.obj (Y n k order) ≃ₜ (mk n).toTopObj := by
  letI : CompactSpace (SSet.nnToTop.obj (Y n k order)) := ⟨orderedGridCoordinates_isCompact order⟩
  let f := orderedGridCoordinates order
  let E := Equiv.ofBijective f ⟨orderedGridCoordinates_injective order,orderedGridCoordinates_surjective order⟩
  exact E.toHomeomorphOfContinuousClosed f.continuous (f.continuous.isClosedMap)

@[simp] theorem orderedGridHomeomorph_toFun (x : SSet.nnToTop.obj (Y n k order)) :
    orderedGridHomeomorph order x=orderedGridCoordinates order x := rfl

end
end SSet
