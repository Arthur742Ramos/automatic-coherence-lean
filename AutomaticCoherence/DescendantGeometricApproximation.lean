module

public import Mathlib
public import AutomaticCoherence.DescendantCoordinateRealization
public import AutomaticCoherence.RegularFlagCompactStockBlend
public import AutomaticCoherence.SecondFlagLastVertexGeometricTrack

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision
universe u

namespace RegularFlagCommonCarrier

/-- When all vertices of a native simplex occur in a positive chart, its
realization lies in that particular chart, with its order preserved. -/
theorem witness_of_stars {X : SSet.{u}} {n : Nat} (p : Real X)
    (J : ComposableArrows (RegularFlagFace X) n) (w : (mk n).toTopObj)
    (stars : ∀ j : Fin (n+1), p ∈ nerveCoordinateOpenStar _ (J.obj j)) :
    Nonempty (Witness X p ((RegularSecondFlagNerve X).characteristicMapAt (mk n) J w)) := by
  classical
  let N := RegularSecondFlagNerve X
  obtain ⟨d,C,t,ht,pos⟩ := N.exists_positive_nondegenerate_characteristic_preimage p
  have present (j : Fin (n+1)) : ∃ i : Fin (d+1), C.val.obj i=J.obj j :=
    (nerveCoordinateOpenStar_positiveChart_iff _ C.val t pos _).mp (ht ▸ stars j)
  let f (j : Fin (n+1)) := (present j).choose
  have e (j : Fin (n+1)) : C.val.obj (f j)=J.obj j := (present j).choose_spec
  have order : Monotone f := by
    intro i j ij
    by_contra! ji
    have bad : C.val.obj (f j) < C.val.obj (f i) :=
      (nondegenerate_regularFlag_order_strict _ C) ji
    rw [e,e] at bad
    exact (not_lt_of_ge (leOfHom (J.map (homOfLE ij)))) bad
  let opf : mk n ⟶ mk d := SimplexCategory.Hom.mk ⟨f,order⟩
  have lab : N.map opf.op C.val=J := by
    let L := N.map opf.op C.val
    have h (j : Fin (n+1)) : L.obj j=J.obj j := e j
    exact Functor.ext_of_iso
      (NatIso.ofComponents (fun j => eqToIso (h j)) (fun _ => Subsingleton.elim _ _)) h
  have charEq : N.characteristicMapAt (mk d) C.val (toTopMap opf w) =
      N.characteristicMapAt (mk n) J w := by
    erw [←N.characteristicMapAt_naturality,lab]
  exact ⟨⟨⟨d,C⟩,t,toTopMap opf w,ht,charEq,pos⟩⟩

end RegularFlagCommonCarrier

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

noncomputable def coordinateMap : C(SSet.nnToTop.obj D.source,(SimplexCategory.mk (m+1)).toTopObj) :=
  (orderedDescendantCoordinates (m+1) k D.vertexOrder).descend

noncomputable def continuousLabels : C((SimplexCategory.mk (m+1)).toTopObj,RegularFlagCommonCarrier.Real X) :=
  (⟨X.secondFlagOrderComplexHomeomorph.symm,X.secondFlagOrderComplexHomeomorph.symm.continuous⟩ :
    C(X.fatRealization,RegularFlagCommonCarrier.Real X)).comp G

theorem common_carrier (z : SSet.nnToTop.obj D.source) : Nonempty
    (RegularFlagCommonCarrier.Witness X (continuousLabels (X:=X) (G:=G) (D.coordinateMap z))
      (SSet.nnToTop.map D.globalLabels z)) := by
  obtain ⟨d,C,w,rfl,_⟩ := D.source.exists_positive_nondegenerate_characteristic_preimage z
  obtain ⟨T,dt,mem⟩ := C.val.down.property
  let pos := affineBlend w (fun j => (C.val.down.val j).coord)
  have hpos : pos ∈ standardCell (m+1) (k+1) T := blend_active_mem_standardCell w _ mem
  have v (j : Fin (d+1)) : X.secondFlagOrderComplexHomeomorph.symm (G pos) ∈
      nerveCoordinateOpenStar _ (D.tag (C.val.down.val j)) :=
    D.star _ T dt _ (mem j) pos hpos
  erw [characteristicMapAt_map]
  change Nonempty (RegularFlagCommonCarrier.Witness X
    (X.secondFlagOrderComplexHomeomorph.symm
      (G ((orderedDescendantCoordinates (m+1) k D.vertexOrder).descend
        (D.source.characteristicMapAt (SimplexCategory.mk d) C.val w)))) _)
  have coords : (orderedDescendantCoordinates (m+1) k D.vertexOrder).descend
      (D.source.characteristicMapAt (SimplexCategory.mk d) C.val w)=pos :=
    (orderedDescendantCoordinates (m+1) k D.vertexOrder).descend_characteristic
      (SimplexCategory.mk d) C.val w
  rw [coords]
  exact RegularFlagCommonCarrier.witness_of_stars _ (D.globalLabels.app _ C.val) w v

/-- Genuine geometric interpolation on the actual ordered finite source
grid. Preservation of the original marked edges is a separate statement. -/
theorem labels_geometric_homotopy :
    Nonempty (((continuousLabels (X:=X) (G:=G)).comp D.coordinateMap).Homotopy
      (SSet.nnToTop.map D.globalLabels).hom) := by
  let L := continuousLabels (X:=X) (G:=G)
  letI := toTopObj_compact (SimplexCategory.mk (m+1))
  obtain ⟨h,_⟩ := RegularFlagCommonCarrier.relative_blend_of_compact_stock
    (L.comp D.coordinateMap) (SSet.nnToTop.map D.globalLabels).hom ∅
    (Set.range L) (isCompact_range L.continuous) (fun _ ⟨z,h⟩ => ⟨D.coordinateMap z,h⟩)
    D.common_carrier (by simp)
  exact ⟨h.toHomotopy⟩

/-- From the original projected fat map, on the actual subdivided
domain, to realization of its native labels. This is an absolute
homotopy; no assertion about strict marked boundary is made. -/
theorem native_geometric_homotopy :
    Nonempty (((X.fatToOrdinary.comp G).comp D.coordinateMap).Homotopy
      (SSet.nnToTop.map D.nativeLabels).hom) := by
  obtain ⟨fst⟩ := D.labels_geometric_homotopy
  let P : C(RegularFlagCommonCarrier.Real X,SSet.nnToTop.obj X) := X.fatToOrdinary.comp
    ⟨X.secondFlagOrderComplexHomeomorph,X.secondFlagOrderComplexHomeomorph.continuous⟩
  let second := X.secondFlagLastVertexHomotopy.compContinuousMap (SSet.nnToTop.map D.globalLabels).hom
  let both := (ContinuousMap.Homotopy.comp (.refl P) fst).trans second
  refine ⟨both.cast ?_ ?_⟩
  · apply ContinuousMap.ext
    intro z
    change X.fatToOrdinary (X.secondFlagOrderComplexHomeomorph
      (X.secondFlagOrderComplexHomeomorph.symm (G (D.coordinateMap z)))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  · simp only [nativeLabels,Functor.map_comp]
    rfl

end ExactFacetSubdivisionTags
end SSet
