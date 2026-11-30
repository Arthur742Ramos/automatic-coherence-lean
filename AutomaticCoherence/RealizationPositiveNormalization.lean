module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.RealizationBarycentricSupport

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits

namespace SimplexCategory

theorem toTopMap_comp_point {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (x : a.toTopObj) : toTopMap (f≫g) x = toTopMap g (toTopMap f x) :=
  congrArg (fun h : nnToTop₀.obj a ⟶ nnToTop₀.obj c => h x) (nnToTop₀.map_comp f g)

theorem toTopMap_id_point (a : SimplexCategory) (x : a.toTopObj) : toTopMap (𝟙 a) x = x :=
  congrArg (fun h : nnToTop₀.obj a ⟶ nnToTop₀.obj a => h x) (nnToTop₀.map_id a)

theorem toTopMap_positive_of_epi {a b : SimplexCategory} (f : a ⟶ b) [Epi f]
    (x : a.toTopObj) (pos : ∀ j : Fin (a.len+1), 0<x.val j) (i : Fin (b.len+1)) :
    0<(toTopMap f x).val i := by
  apply (mem_barycentricSupport _ _).mp
  rw [barycentricSupport_toTopMap,Finset.mem_image]
  obtain ⟨j,rfl⟩ := epi_iff_surjective.mp (inferInstance : Epi f) i
  exact ⟨j,(mem_barycentricSupport x j).mpr (pos j),rfl⟩

end SimplexCategory

namespace SSet
open SimplexCategory

/-- A positive-coordinate, nondegenerate potential geometric
representative. The dimension, simplex and coordinates are all retained. -/
def InteriorCellPoint (X : SSet.{u}) :=
  Σ n : Nat, X.nonDegenerate n × {x : (mk n).toTopObj // ∀ j : Fin (n+1), 0<x.val j}

/-- Normalize a positive-coordinate pair by its genuine
Eilenberg–Zilber decomposition, pushing its coordinate vector forward. -/
noncomputable def reducePositive (X : SSet.{u}) {n : Nat}
    (x : X.obj (op (mk n))) (t : (mk n).toTopObj)
    (pos : ∀ j : Fin (n+1), 0<t.val j) : InteriorCellPoint X := by
  let m := (X.exists_nonDegenerate x).choose
  let f := (X.exists_nonDegenerate x).choose_spec.choose
  letI : Epi f := (X.exists_nonDegenerate x).choose_spec.choose_spec.choose
  let y := (X.exists_nonDegenerate x).choose_spec.choose_spec.choose_spec.choose
  exact ⟨m,y,⟨toTopMap f t,fun j => toTopMap_positive_of_epi f t pos j⟩⟩

theorem reducePositive_of_decomposition (X : SSet.{u}) {n m : Nat}
    (x : X.obj (op (mk n))) (t : (mk n).toTopObj)
    (pos : ∀ j : Fin (n+1), 0<t.val j)
    (f : mk n ⟶ mk m) [Epi f] (y : X.nonDegenerate m)
    (rel : x = X.map f.op y.val) :
    X.reducePositive x t pos = ⟨m,y,⟨toTopMap f t,fun j => toTopMap_positive_of_epi f t pos j⟩⟩ := by
  unfold reducePositive
  let m' := (X.exists_nonDegenerate x).choose
  let g := (X.exists_nonDegenerate x).choose_spec.choose
  letI : Epi g := (X.exists_nonDegenerate x).choose_spec.choose_spec.choose
  let w := (X.exists_nonDegenerate x).choose_spec.choose_spec.choose_spec.choose
  have hw : x = X.map g.op w.val :=
    (X.exists_nonDegenerate x).choose_spec.choose_spec.choose_spec.choose_spec
  change (⟨m',w,⟨toTopMap g t,_⟩⟩ : InteriorCellPoint X) = _
  have e := X.unique_nonDegenerate_dim x g w hw f y rel
  cases e
  have eS := X.unique_nonDegenerate_simplex x g w hw f y rel
  have eF := X.unique_nonDegenerate_map x g w hw f y rel
  apply congrArg (Sigma.mk (β:=fun k => X.nonDegenerate k × {z : (mk k).toTopObj // ∀ j : Fin (k+1), 0<z.val j}) m')
  apply Prod.ext
  · exact eS
  · apply Subtype.ext
    exact congrArg (fun h : mk n ⟶ mk m' => toTopMap h t) eF

theorem reducePositive_epi_naturality (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) [Epi f] (x : X.obj (op (mk m)))
    (t : (mk n).toTopObj) (pos : ∀ j : Fin (n+1), 0<t.val j) :
    X.reducePositive (X.map f.op x) t pos =
      X.reducePositive x (toTopMap f t) (fun j => toTopMap_positive_of_epi f t pos j) := by
  obtain ⟨d,g,hg,y,hy⟩ := X.exists_nonDegenerate x
  letI : Epi g := hg
  have h : X.map f.op x = X.map (f≫g).op y.val := by
    rw [hy,op_comp,FunctorToTypes.map_comp_apply]
  rw [X.reducePositive_of_decomposition _ _ _ (f≫g) y h,
    X.reducePositive_of_decomposition _ _ _ g y hy]
  apply congrArg (Sigma.mk (β:=fun k => X.nonDegenerate k × {z : (mk k).toTopObj // ∀ j : Fin (k+1), 0<z.val j}) d)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact toTopMap_comp_point f g t

end SSet
