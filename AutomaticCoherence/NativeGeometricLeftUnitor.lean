module

public import Mathlib
public import AutomaticCoherence.NativeGeometricTriangleComparison

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan
open unitInterval SimplexCategory GeometricTrack GeometricTrackClasses
open private curve firstEdge secondEdge diagonal triangleHomotopy from NativeRealizedComposition

namespace GeometricTrack
variable {X : Type*} [TopologicalSpace X] {a b : X}

noncomputable def leftUnitAt (e : Path a a) (p : Path a b) (he : e=Path.refl a) :
    (e.trans p).Homotopy p :=
  (Path.Homotopy.reflTrans p).cast (by rw [he]) rfl

theorem leftUnitAt_eval {Y : Type*} [TopologicalSpace Y] {u v : Y}
    (f : C(X,Y)) (e : Path a a) (p : Path a b)
    (E : Path u u) (P : Path u v) (he : e=Path.refl a) (hE : E=Path.refl u)
    (hp : ∀ t, f (p t)=P t) (z : I×I) :
    f (leftUnitAt e p he z)=leftUnitAt E P hE z :=
  left_unitor_eval f p P hp z

end GeometricTrack

noncomputable section

private def standardEdge : Path (edgeParameter 0) (edgeParameter 1) :=
  ⟨⟨edgeParameter,toTopObjOneHomeo.symm.continuous.comp continuous_symm⟩,rfl,rfl⟩
private def stdσ : C((SimplexCategory.mk 2).toTopObj,(SimplexCategory.mk 1).toTopObj) :=
  ⟨toTopMap (SimplexCategory.σ (0:Fin 2)),continuous_toTopMap _⟩

private theorem stdσ_curve0 (t : I) : stdσ (curve 0 t)=standardEdge t := by
  change toTopMap (SimplexCategory.σ (0:Fin 2)) (toTopMap (δ (0:Fin 3)) (edgeParameter t))=edgeParameter t
  rw [←toTopMap_comp_point,δ_comp_σ_self' (by decide : (0:Fin 3)=(0:Fin 2).castSucc),toTopMap_id_point]

private theorem stdσ_curve1 (t : I) : stdσ (curve 1 t)=standardEdge t := by
  change toTopMap (SimplexCategory.σ (0:Fin 2)) (toTopMap (δ (1:Fin 3)) (edgeParameter t))=edgeParameter t
  rw [←toTopMap_comp_point,δ_comp_σ_succ' (by decide : (1:Fin 3)=(0:Fin 2).succ),toTopMap_id_point]

private theorem stdσ_curve2 (t : I) : stdσ (curve 2 t)=(Path.refl (edgeParameter 0)) t := by
  change toTopMap (SimplexCategory.σ (0:Fin 2)) (toTopMap (δ (2:Fin 3)) (edgeParameter t))=edgeParameter 0
  rw [←toTopMap_comp_point,δ_comp_σ_of_gt' (by decide : (0:Fin 2).succ<(2:Fin 3)),toTopMap_comp_point,edgeParameter_zero]
  congr 1
  apply Subsingleton.elim

/-- Projecting the actual source-degenerate characteristic triangle
gives the ambient left unitor up to an endpoint-fixed relative track. -/
theorem KanComplex.realized_source_degenerate_transport (K : KanComplex)
    {a b : K.Obj} (p : K.PathSpace a b) :
    classOf (K.realizedTriangleHomotopy (K.sourceDegenerateTriangle p)) =
      classOf (leftUnitAt (K.realizedEdge (K.reflPath a)) (K.realizedEdge p) (K.realizedRefl a)) := by
  let z := Path.refl (edgeParameter 0)
  let T := AutomaticCoherence.Geometric.triangleTrack (SimplexCategory.mk 1) z standardEdge standardEdge
  let U := Path.Homotopy.reflTrans standardEdge
  let C := SimplicialSet.characteristicMap K.toSimplicialSet 1 p.simplex
  let R := K.realizedTriangleHomotopy (K.sourceDegenerateTriangle p)
  let L := leftUnitAt (K.realizedEdge (K.reflPath a)) (K.realizedEdge p) (K.realizedRefl a)
  have eT : C.comp T.toContinuousMap=R.toContinuousMap := by
    apply ContinuousMap.ext
    intro x
    have h := path_trans_eval stdσ firstEdge secondEdge z standardEdge stdσ_curve2 stdσ_curve0 x.2
    change stdσ ((firstEdge.trans secondEdge) x.2)=(z.trans standardEdge) x.2 at h
    have hd : stdσ (diagonal x.2)=standardEdge x.2 := stdσ_curve1 _
    change C (mix (SimplexCategory.mk 1) x.1 ((z.trans standardEdge) x.2) (standardEdge x.2)) =
      K.toSimplicialSet.characteristicMap 2 (K.toSimplicialSet.degen 1 0 p.simplex)
        (mix (SimplexCategory.mk 2) x.1 ((firstEdge.trans secondEdge) x.2) (diagonal x.2))
    rw [show (0:Nat)=(0:Fin 2).val from rfl, K.toSimplicialSet.characteristicMap_degen 1 (0:Fin 2),toTopMap_mix]
    change C _=C (mix (SimplexCategory.mk 1) x.1 (stdσ ((firstEdge.trans secondEdge) x.2)) (stdσ (diagonal x.2)))
    rw [h,hd]
  have eU : C.comp U.toContinuousMap=L.toContinuousMap := by
    apply ContinuousMap.ext
    intro x
    exact left_unitor_eval C standardEdge (K.realizedEdge p) (fun _ => rfl) x
  have agrees (x : I×I) (hx : x∈trackBoundary) : T x=U x := by
    obtain ⟨s,t⟩ := x
    change s=0 ∨ s=1 ∨ t=0 ∨ t=1 at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (T.apply_zero _).trans (U.apply_zero _).symm
    · exact (T.apply_one _).trans (U.apply_one _).symm
    · exact (T.source _).trans (U.source _).symm
    · exact (T.target _).trans (U.target _).symm
  apply (classOf_eq_iff _ _).mpr
  exact ⟨((AutomaticCoherence.Geometric.simplexHomotopyRel (SimplexCategory.mk 1) T.toContinuousMap
    U.toContinuousMap trackBoundary agrees).compContinuousMap C).cast eT eU⟩

theorem KanComplex.realized_left_unitor_transport (K : KanComplex)
    {a b : K.Obj} (p : K.PathSpace a b) :
    classOf (K.realizedTriangleHomotopy (K.compTriangle (K.reflPath a) p)) ≫
      classOf (K.realizedPath2 (K.leftUnitorPath2 p)) =
    classOf (leftUnitAt (K.realizedEdge (K.reflPath a)) (K.realizedEdge p) (K.realizedRefl a)) := by
  rw [K.realized_triangle_transport_of_tetrahedron _ _ _ (K.leftUnitorTetrahedron p),
    ←Category.assoc,Groupoid.comp_inv,Category.id_comp,K.realized_source_degenerate_transport]

end
end HigherLambdaModel.Lambda.ExtensionalKan
