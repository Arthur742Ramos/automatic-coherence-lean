module

public import Mathlib
public import AutomaticCoherence.NativeLastVertexNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

namespace ExactFacetSubdivisionTags
variable {X : SSet.{u}} {m k : Nat}
  {G : C((SimplexCategory.mk (m+1)).toTopObj,X.fatRealization)}
  {F : Fin (m+2) → (StdBlockSimplex.{u} m ⟶ X)} (D : ExactFacetSubdivisionTags X m k G F)

noncomputable def vertexOrder : LinearOrder (ActiveVertex (m+1) (k+1)) :=
  descendantTagVertexOrder D.tag

noncomputable def source : SSet.{u} :=
  orderedDescendantSSet.{u} (m+1) k D.vertexOrder

/-- The actual source facet subcomplex consists of exactly the ordered
simplex labels contained in some true descendant of that original
facet, not arbitrary indices on a different grid. -/
def sourceFacet (i : Fin (m+2)) : D.source.Subcomplex where
  obj a := {p | ∃ t : Finset (Label (Fin (m+2)) (k+1)),
    Descendant ({i}ᶜ : Finset (Fin (m+2))) (k+1) t ∧ ∀ j : Fin (a.unop.len+1), (p.down.val j).val∈t}
  map f := by
    rintro p ⟨t,h,e⟩
    exact ⟨t,h,fun j => e (f.unop.toOrderHom j)⟩

private theorem source_common_tags (t : Finset (Label (Fin (m+2)) (k+1)))
    (dt : Descendant Finset.univ (k+1) t)
    (v w : ActiveVertex (m+1) (k+1)) (hv : v.val∈t) (hw : w.val∈t) :
    D.tag v≤D.tag w ∨ D.tag w≤D.tag v := by
  let Q := X.secondFlagOrderComplexHomeomorph.symm (G v.coord)
  let A : Set (RegularFlagFace X) := {D.tag v,D.tag w}
  have H : ∀ z∈A,Q∈nerveCoordinateOpenStar _ z := by
    intro z hz
    rcases (show z=D.tag v ∨ z=D.tag w from hz) with rfl|rfl
    · exact D.star _ t dt v hv _ (v.coord_mem hv)
    · exact D.star _ t dt w hw _ (v.coord_mem hv)
  obtain ⟨d,J,hJ⟩ := X.regularSecondFlag_common_stars_actual_simplex A Q H
  obtain ⟨i,hi⟩ := hJ (show D.tag v∈A from Or.inl rfl)
  obtain ⟨j,hj⟩ := hJ (show D.tag w∈A from Or.inr rfl)
  rw [←hi,←hj]
  have mono := (nondegenerate_regularFlag_order_strict X J).monotone
  exact (le_total i j).imp (fun h => mono h) (fun h => mono h)

noncomputable def globalLabels : D.source ⟶ RegularSecondFlagNerve X :=
  descendantTagSimplicialMap D.tag D.source_common_tags

private theorem facet_vertex_zero (i : Fin (m+2)) {a : SimplexCategoryᵒᵖ}
    (p : (D.sourceFacet i).toSSet.obj a) (j : Fin (a.unop.len+1)) :
    (p.val.down.val j).coord.val i=0 := by
  obtain ⟨t,dt,P⟩ := p.property
  exact standardCell_on_deleted_vertex i dt ((p.val.down.val j).coord_mem (P j))

private theorem facetLiftMonotone (i : Fin (m+2)) {a : SimplexCategoryᵒᵖ}
    (p : (D.sourceFacet i).toSSet.obj a) :
    Monotone (fun j : Fin (a.unop.len+1) =>
      D.facetTag i (p.val.down.val j) (D.facet_vertex_zero i p j)) := by
  letI : LinearOrder (ActiveVertex (m+1) (k+1)) := D.vertexOrder
  let T (j : Fin (a.unop.len+1)) := D.facetTag i (p.val.down.val j) (D.facet_vertex_zero i p j)
  obtain ⟨t,dt,P⟩ := p.property
  let z := (p.val.down.val 0).coord
  have hz := (p.val.down.val 0).coord_mem (P 0)
  let Q := standardChartFlagLift.{u} m (pullbackDeletedVertex i ⟨z,standardCell_on_deleted_vertex i dt hz⟩)
  have H : ∀ b∈Set.range T,Q∈nerveCoordinateOpenStar _ b := by
    rintro _ ⟨j,rfl⟩
    exact D.facetStar i t dt (p.val.down.val j) (P j) z hz
  obtain ⟨d,J,Jrange⟩ := (StdBlockSimplex.{u} m).regularSecondFlag_common_stars_actual_simplex
    (Set.range T) Q H
  intro s v sv
  obtain ⟨l,el⟩ := Jrange (Set.mem_range_self s)
  obtain ⟨r,er⟩ := Jrange (Set.mem_range_self v)
  have ms := (nondegenerate_regularFlag_order_strict _ J).monotone
  have monoT : T s≤T v ∨ T v≤T s := by
    rw [←el,←er]
    exact (le_total l r).imp (fun h => ms h) (fun h => ms h)
  have a1 : (T s).val.dimension=(D.tag (p.val.down.val s)).val.dimension :=
    (congrArg (fun x : RegularFlagFace X => x.val.dimension)
      (D.facetTag_map i (p.val.down.val s) (D.facet_vertex_zero i p s)))
  have a2 : (T v).val.dimension=(D.tag (p.val.down.val v)).val.dimension :=
    (congrArg (fun x : RegularFlagFace X => x.val.dimension)
      (D.facetTag_map i (p.val.down.val v) (D.facet_vertex_zero i p v)))
  have cmp : (T s).val.dimension≤(T v).val.dimension :=
    a1 ▸ a2 ▸ ((descendantTagVertexOrder_rank_mono D.tag) (p.val.down.val.monotone sv))
  rcases monoT with h|h
  · exact h
  · rcases lt_or_eq_of_le h with lt|eq
    · exact False.elim (not_lt_of_ge cmp (RegularFlagFace.strict_dimension _ lt))
    · exact eq.ge

/-- Every marked original facet has a genuine lift of the global grid
labels into its own exact standard label space. -/
noncomputable def facetLabels (i : Fin (m+2)) :
    (D.sourceFacet i).toSSet ⟶ RegularSecondFlagNerve (StdBlockSimplex.{u} m) where
  app _ := ↾fun p => (D.facetLiftMonotone i p).functor
  naturality a b f := by
    ext p
    let U := (D.facetLiftMonotone i ((D.sourceFacet i).toSSet.map f p)).functor
    let V := (RegularSecondFlagNerve (StdBlockSimplex.{u} m)).map f ((D.facetLiftMonotone i p).functor)
    change U=V
    have he (j : Fin (b.unop.len+1)) : U.obj j=V.obj j := rfl
    let iso : U ≅ V := NatIso.ofComponents (fun j => eqToIso (he j)) (fun _ => Subsingleton.elim _ _)
    exact Functor.ext_of_iso iso he

/-- The exact simplicial square on a literal original facet. -/
theorem labels_factor_facet (i : Fin (m+2)) :
    (D.sourceFacet i).ι ≫ D.globalLabels = D.facetLabels i ≫ regularSecondNerveMap (F i) := by
  apply NatTrans.ext
  funext a p
  let U := (D.globalLabels).app a p.val
  let V := (regularSecondNerveMap (F i)).app a ((D.facetLabels i).app a p)
  change U=V
  have he (j : Fin (a.unop.len+1)) : U.obj j=V.obj j :=
    (D.facetTag_map i (p.val.down.val j) (D.facet_vertex_zero i p j)).symm
  let iso : U ≅ V := NatIso.ofComponents (fun j => eqToIso (he j)) (fun _ => Subsingleton.elim _ _)
  exact Functor.ext_of_iso iso he

noncomputable def nativeLabels : D.source ⟶ X := D.globalLabels ≫ X.secondFlagOriginalLastVertex

/-- The original native labelled grid factors *strictly* on each
marked facet through its actual original standard simplex. This
is a geometric-to-simplicial carrier result, not yet erasure of the
finite grid to an unrefined native top cell. -/
theorem nativeLabels_factor_facet (i : Fin (m+2)) :
    (D.sourceFacet i).ι ≫ D.nativeLabels =
      D.facetLabels i ≫ (StdBlockSimplex.{u} m).secondFlagOriginalLastVertex ≫ F i := by
  unfold nativeLabels
  rw [←Category.assoc,D.labels_factor_facet,Category.assoc,secondFlagOriginalLastVertex_natural]

end ExactFacetSubdivisionTags
end SSet
