module

public import AutomaticCoherence.TopologicalHornCompatibility
public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

namespace TopCat
universe u
variable (T : TopCat.{u})

private theorem singular_map_point {a b : SimplexCategory} (f : a ⟶ b)
    (u : (nnToSSet.obj T).obj (op b)) (z : a.toTopObj) :
    T.nnToSSetObjEquiv (op a) ((nnToSSet.obj T).map f.op u) z =
      T.nnToSSetObjEquiv (op b) u (SimplexCategory.toTopMap f z) := rfl

private theorem hornFaceCompatibility {n : Nat} (k : Fin (n+3))
    (i j : Fin (n+2)) (h : i≤j) (hi : i.castSucc≠k) (hj : j.succ≠k) :
    let H : SSet.{u} := (SSet.horn (n+2) k : SSet.{u})
    H.map (SimplexCategory.δ i).op (SSet.horn.face k j.succ hj) =
      H.map (SimplexCategory.δ j).op (SSet.horn.face k i.castSucc hi) := by
  dsimp only
  apply Subtype.ext
  change ULift.up (SimplexCategory.δ i ≫ SimplexCategory.δ j.succ) =
    ULift.up (SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc)
  exact congrArg ULift.up (SimplexCategory.δ_comp_δ h)

private noncomputable def singularFace {n : Nat} (k : Fin (n+2))
    (φ : (SSet.horn (n+1) k : SSet) ⟶ nnToSSet.obj T)
    (i : {i : Fin (n+2) // i≠k}) : C((SimplexCategory.mk n).toTopObj,T) :=
  T.nnToSSetObjEquiv (op (SimplexCategory.mk n)) (φ.app _ (SSet.horn.face k i.val i.property))

private theorem singularFacesAgree {n : Nat} (k : Fin (n+2))
    (φ : (SSet.horn (n+1) k : SSet) ⟶ nnToSSet.obj T) :
    SimplexCategory.FacesAgree k (singularFace T k φ) := by
  cases n with
  | zero => exact SimplexCategory.facesAgree_zero k _
  | succ n =>
    apply SimplexCategory.facesAgree_of_pairs
    intro i j h hi hj z
    unfold singularFace
    rw [←singular_map_point, ←singular_map_point]
    rw [←FunctorToTypes.naturality _ _ φ, ←FunctorToTypes.naturality _ _ φ]
    rw [hornFaceCompatibility k i j h hi hj]

/-- Every ordinary singular horn map has a genuine singular filler. This
uses the explicit barycentric retraction followed by finite closed gluing,
not a hypothesis that the singular functor is right Quillen. -/
theorem singular_hornFilling {n : Nat} (k : Fin (n+2))
    (φ : (SSet.horn (n+1) k : SSet) ⟶ nnToSSet.obj T) :
    ∃ ψ : Δ[n+1] ⟶ nnToSSet.obj T, φ = (SSet.horn (n+1) k).ι ≫ ψ := by
  let f := SimplexCategory.extendGeometricHorn k (singularFace T k φ) (singularFacesAgree T k φ)
  let u := (T.nnToSSetObjEquiv (op (SimplexCategory.mk (n+1)))).symm f
  refine ⟨SSet.yonedaEquiv.symm u, ?_⟩
  apply SSet.horn.hom_ext
  intro j hj
  have e : (nnToSSet.obj T).map (SimplexCategory.δ j).op u =
      φ.app _ (SSet.horn.face k j hj) := by
    apply (T.nnToSSetObjEquiv (op (SimplexCategory.mk n))).injective
    ext z
    rw [singular_map_point]
    change (T.nnToSSetObjEquiv (op (SimplexCategory.mk (n+1)))
      ((T.nnToSSetObjEquiv (op (SimplexCategory.mk (n+1)))).symm f)) _ = _
    rw [Equiv.apply_symm_apply]
    exact SimplexCategory.extendGeometricHorn_face k (singularFace T k φ) _ ⟨j,hj⟩ z
  rw [←e, NatTrans.comp_app]
  rfl

open SSet.modelCategoryQuillen in
/-- The genuine Mathlib singular simplicial set of every topological space
is Kan. Arbitrary targets, including the empty space, are allowed. -/
theorem singular_kan : SSet.KanComplex (nnToSSet.obj T) := by
  change HomotopicalAlgebra.Fibration (Limits.terminal.from (nnToSSet.obj T))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B h hh
  unfold SSet.modelCategoryQuillen.J at hh
  simp only [MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨k⟩⟩ := hh
  constructor
  intro f g sq
  obtain ⟨ψ,hψ⟩ := singular_hornFilling T k f
  exact ⟨⟨ψ,hψ.symm,Limits.terminal.hom_ext _ _⟩⟩

end TopCat
