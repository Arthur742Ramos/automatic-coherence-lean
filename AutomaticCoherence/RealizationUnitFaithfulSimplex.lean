module

public import Mathlib
public import AutomaticCoherence.RelativeEmbeddedCarrier
public import AutomaticCoherence.NativeRealizationToSingular
public import AutomaticCoherence.TopologicalSimplexMix

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval NNReal
open unitInterval
namespace SimplexCategory

private noncomputable def midpoint : I := ⟨1/2,by constructor <;> norm_num⟩

private theorem midpoint_pos : 0 < toNNReal midpoint := by
  change (0 : ℝ) < (1/2 : ℝ)
  norm_num

private theorem midpoint_symm_pos : 0 < toNNReal (symm midpoint) := by
  change (0 : ℝ) < 1-(1/2 : ℝ)
  norm_num

/-- Monotone simplex operators are detected on interior barycentric
points alone, even when all target vertices realize to the same point
under a later non-injective characteristic map. -/
theorem hom_eq_of_pos_toTopMap_eq {a b : SimplexCategory} (f g : a ⟶ b)
    (p₀ : a.toTopObj) (p₀pos : ∀ j, 0<p₀.val j)
    (h : ∀ p : a.toTopObj, (∀ j, 0<p.val j) → toTopMap f p = toTopMap g p) :
    f=g := by
  have base := h p₀ p₀pos
  have atPoint (v : a.toTopObj) : toTopMap f v = toTopMap g v := by
    have hm (j : Fin (a.len+1)) : 0<(mix a midpoint p₀ v).val j :=
      add_pos_of_pos_of_nonneg (mul_pos midpoint_symm_pos (p₀pos j)) (by positivity)
    have e := h (mix a midpoint p₀ v) hm
    rw [toTopMap_mix,toTopMap_mix,base] at e
    apply toTopObj.ext
    funext j
    have e' := congrArg (fun x : b.toTopObj => x.val j) e
    change toNNReal (symm midpoint) * (toTopMap g p₀).val j +
      toNNReal midpoint * (toTopMap f v).val j =
      toNNReal (symm midpoint) * (toTopMap g p₀).val j +
      toNNReal midpoint * (toTopMap g v).val j at e'
    exact mul_left_cancel₀ midpoint_pos.ne' (add_left_cancel e')
  apply Hom.ext
  apply OrderHom.ext
  funext i
  apply geometricVertex_injective b
  rw [←toTopMap_geometricVertex,←toTopMap_geometricVertex,atPoint]

end SimplexCategory

namespace SSet
open SimplexCategory

private noncomputable def positivePoint (a : SimplexCategory) : a.toTopObj :=
  ⟨fun _ => (a.len+1 : NNReal)⁻¹, by
    change (∑ _j : Fin (a.len+1), (a.len+1 : NNReal)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)⟩

private theorem positivePoint_pos (a : SimplexCategory) (i : Fin (a.len+1)) :
    0 < (positivePoint a).val i := by
  change 0 < (a.len+1 : NNReal)⁻¹
  positivity

/-- Geometric realization remembers every simplex as its full
characteristic map. The canonical unit into continuous singular
simplices is pointwise injective, including repeated vertices and fully
or partially degenerate original simplices. -/
theorem characteristicMapAt_injective (X : SSet.{u}) (n : ℕ) :
    Function.Injective (X.characteristicMapAt (mk n)) := by
  intro x y e
  obtain ⟨m,f,ef,a,xa⟩ := X.exists_nonDegenerate x
  obtain ⟨m',g,eg,b,yb⟩ := X.exists_nonDegenerate y
  letI : Epi f := ef
  letI : Epi g := eg
  have he (p : (mk n).toTopObj) (P : ∀ j, 0<p.val j) :
      (⟨m,a,⟨toTopMap f p,toTopMap_positive_of_epi f p P⟩⟩ : InteriorCellPoint X) =
      ⟨m',b,⟨toTopMap g p,toTopMap_positive_of_epi g p P⟩⟩ := by
    apply X.interiorCellEquiv.injective
    change X.characteristicMapAt (mk m) a.val (toTopMap f p) =
      X.characteristicMapAt (mk m') b.val (toTopMap g p)
    rw [←X.characteristicMapAt_naturality f a.val p,←X.characteristicMapAt_naturality g b.val p,←xa,←yb,e]
  let p₀ := positivePoint (mk n)
  have hp₀ := positivePoint_pos (mk n)
  have md : m=m' := congrArg Sigma.fst (he p₀ hp₀)
  subst m'
  have ab : a=b := by
    have e' := eq_of_heq (Sigma.ext_iff.mp (he p₀ hp₀)).2
    exact congrArg Prod.fst e'
  subst b
  have fg : f=g := by
    apply hom_eq_of_pos_toTopMap_eq _ _ p₀ hp₀
    intro p P
    have e' := eq_of_heq (Sigma.ext_iff.mp (he p P)).2
    exact congrArg (fun z => z.2.val) e'
  subst g
  exact xa.trans yb.symm

theorem realizationUnit_characteristic (X : SSet.{u}) (n : ℕ)
    (x : X.obj (op (mk n))) :
    (SSet.nnToTop.obj X).nnToSSetObjEquiv _ ((nnSSetTopAdj.unit.app X).app (op (mk n)) x) =
      X.characteristicMapAt (mk n) x := by
  unfold nnSSetTopAdj
  rw [Presheaf.uliftYonedaAdjunction_unit_app_app]
  rfl

/-- The actual singular-realization unit is a monomorphism of ordinary
simplicial sets, rather than merely injective on points or homotopy
classes. This is not a fibration or left inverse claim. -/
theorem realizationUnit_mono (X : SSet.{u}) : Mono (nnSSetTopAdj.unit.app X) := by
  haveI component (d : SimplexCategoryᵒᵖ) : Mono ((nnSSetTopAdj.unit.app X).app d) := by
    obtain ⟨n,rfl⟩ : ∃ n, d=op (mk n) :=
      ⟨d.unop.len,(congrArg op (mk_len d.unop)).symm⟩
    apply (CategoryTheory.mono_iff_injective _).mpr
    intro a b equal
    apply X.characteristicMapAt_injective n
    rw [←X.realizationUnit_characteristic,←X.realizationUnit_characteristic,equal]
  exact NatTrans.mono_of_mono_app _

/-- The standard realization functor is faithful on maps of arbitrary
simplicial sets. Equality is not taken merely up to homotopy. -/
theorem toTop_faithful : SSet.nnToTop.{u}.Faithful where
  map_injective {X Y} f g hn := by
    apply NatTrans.ext
    funext d
    obtain ⟨n,rfl⟩ : ∃ n, d=op (mk n) :=
      ⟨d.unop.len,(congrArg op (mk_len d.unop)).symm⟩
    funext x
    apply Y.characteristicMapAt_injective n
    apply ContinuousMap.ext
    intro t
    exact (characteristicMapAt_map f _ x t).symm.trans
      ((congrArg (fun v : SSet.nnToTop.obj X ⟶ SSet.nnToTop.obj Y =>
        v (X.characteristicMapAt (mk n) x t)) hn).trans
          (characteristicMapAt_map g _ x t))

end SSet

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The genuine native realization unit is injective degreewise.
Consequently, equality of literal geometric face maps pins the exact
original simplex labels, not just their endpoint homotopy classes. -/
theorem SimplicialSet.nativeRealizationUnit_injective (S : SimplicialSet) (n : ℕ) :
    Function.Injective (S.nativeRealizationUnit.simplex n) := by
  intro x y e
  apply (S.ordinaryDegree n).symm.injective
  apply S.ordinary.characteristicMapAt_injective n
  exact e

end HigherLambdaModel.Lambda.ExtensionalKan
