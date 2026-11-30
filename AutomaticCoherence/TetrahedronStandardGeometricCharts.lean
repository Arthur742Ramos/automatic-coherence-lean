module

public import Mathlib
public import AutomaticCoherence.NativeRealizedComposition
public import AutomaticCoherence.GeometricTetrahedron

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.TetrahedronGeometry
open SimplexCategory unitInterval
open private curve from NativeRealizedComposition

noncomputable section

def edgeOrd {n : Nat} (a b : Fin (n+1)) (o : a≤b) : mk 1 ⟶ mk n :=
  SimplexCategory.Hom.mk ⟨![a,b],by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact o
    · exact False.elim ((by decide : ¬(1 : Fin 2)≤0) h)
    · exact le_rfl⟩

def vertexOrd {n : Nat} (a : Fin (n+1)) : mk 0 ⟶ mk n :=
  SimplexCategory.const _ _ a

noncomputable def vertex (a : Fin 4) : (mk 3).toTopObj :=
  toTopMap (vertexOrd a) (default : (mk 0).toTopObj)

def edge (a b : Fin 4) (o : a≤b) : Path (vertex a) (vertex b) where
  toFun := fun t => toTopMap (edgeOrd a b o) (edgeParameter t)
  continuous_toFun := (continuous_toTopMap _).comp (toTopObjOneHomeo.symm.continuous.comp continuous_symm)
  source' := by
    rw [edgeParameter_zero,←toTopMap_comp_point]
    apply congrArg (fun h => toTopMap h (default : (mk 0).toTopObj))
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl
  target' := by
    rw [edgeParameter_one,←toTopMap_comp_point]
    apply congrArg (fun h => toTopMap h (default : (mk 0).toTopObj))
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl

def e01 := edge 0 1 (by decide)
def e02 := edge 0 2 (by decide)
def e03 := edge 0 3 (by decide)
def e12 := edge 1 2 (by decide)
def e13 := edge 1 3 (by decide)
def e23 := edge 2 3 (by decide)

def triangle012 : (e01.trans e12).Homotopy e02 :=
  AutomaticCoherence.Geometric.triangleTrack _ e01 e02 e12
def triangle023 : (e02.trans e23).Homotopy e03 :=
  AutomaticCoherence.Geometric.triangleTrack _ e02 e03 e23
def triangle123 : (e12.trans e23).Homotopy e13 :=
  AutomaticCoherence.Geometric.triangleTrack _ e12 e13 e23
def triangle013 : (e01.trans e13).Homotopy e03 :=
  AutomaticCoherence.Geometric.triangleTrack _ e01 e03 e13

theorem curve_face {i : Fin 4} {j : Fin 3} (a b : Fin 4) (o : a≤b)
    (E : δ j ≫ δ i=edgeOrd a b o) (t : I) :
    toTopMap (δ i) (curve j t)=edge a b o t := by
  change toTopMap (δ i) (toTopMap (δ j) (edgeParameter t)) =
    toTopMap (edgeOrd a b o) (edgeParameter t)
  rw [←toTopMap_comp_point,E]

theorem face3_edge2 (t : I) : toTopMap (δ (3:Fin 4)) (curve 2 t)=e01 t :=
  curve_face 0 1 (by decide) (by decide) t
theorem face3_edge1 (t : I) : toTopMap (δ (3:Fin 4)) (curve 1 t)=e02 t :=
  curve_face 0 2 (by decide) (by decide) t
theorem face3_edge0 (t : I) : toTopMap (δ (3:Fin 4)) (curve 0 t)=e12 t :=
  curve_face 1 2 (by decide) (by decide) t
theorem face2_edge2 (t : I) : toTopMap (δ (2:Fin 4)) (curve 2 t)=e01 t :=
  curve_face 0 1 (by decide) (by decide) t
theorem face2_edge1 (t : I) : toTopMap (δ (2:Fin 4)) (curve 1 t)=e03 t :=
  curve_face 0 3 (by decide) (by decide) t
theorem face2_edge0 (t : I) : toTopMap (δ (2:Fin 4)) (curve 0 t)=e13 t :=
  curve_face 1 3 (by decide) (by decide) t
theorem face1_edge2 (t : I) : toTopMap (δ (1:Fin 4)) (curve 2 t)=e02 t :=
  curve_face 0 2 (by decide) (by decide) t
theorem face1_edge1 (t : I) : toTopMap (δ (1:Fin 4)) (curve 1 t)=e03 t :=
  curve_face 0 3 (by decide) (by decide) t
theorem face1_edge0 (t : I) : toTopMap (δ (1:Fin 4)) (curve 0 t)=e23 t :=
  curve_face 2 3 (by decide) (by decide) t
theorem face0_edge2 (t : I) : toTopMap (δ (0:Fin 4)) (curve 2 t)=e12 t :=
  curve_face 1 2 (by decide) (by decide) t
theorem face0_edge1 (t : I) : toTopMap (δ (0:Fin 4)) (curve 1 t)=e13 t :=
  curve_face 1 3 (by decide) (by decide) t
theorem face0_edge0 (t : I) : toTopMap (δ (0:Fin 4)) (curve 0 t)=e23 t :=
  curve_face 2 3 (by decide) (by decide) t

end
end HigherLambdaModel.Lambda.ExtensionalKan.TetrahedronGeometry
