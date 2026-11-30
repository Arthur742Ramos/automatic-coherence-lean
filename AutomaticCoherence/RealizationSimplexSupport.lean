module

public import AutomaticCoherence.NativeRealization
public import AutomaticCoherence.TopologicalFaceCoordinates
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet

/-- Characteristic map of an actual ordinal simplex, in unlifted
coordinates and formed using precisely Mathlib's realization. -/
noncomputable def characteristicMapAt (X : SSet.{u}) (a : SimplexCategory)
    (x : X.obj (op a)) : C(a.toTopObj, nnToTop.obj X) :=
  (SSet.nnToTopSimplex.inv.app a ≫ SSet.nnToTop.map (SSet.yonedaEquiv.symm x)).hom.comp
    ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩

theorem characteristicMapAt_naturality (X : SSet.{u}) {a b : SimplexCategory}
    (f : a ⟶ b) (x : X.obj (op b)) (p : a.toTopObj) :
    X.characteristicMapAt a (X.map f.op x) p =
      X.characteristicMapAt b x (SimplexCategory.toTopMap f p) := by
  have hy : SSet.yonedaEquiv.symm (X.map f.op x) =
      SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm x :=
    uliftYonedaEquiv_symm_map f.op x
  unfold characteristicMapAt
  rw [hy,Functor.map_comp,←Category.assoc]
  have hn := SSet.nnToTopSimplex.inv.naturality f
  change SimplexCategory.nnToTop.map f ≫ SSet.nnToTopSimplex.inv.app b =
    SSet.nnToTopSimplex.inv.app a ≫ SSet.nnToTop.map (SSet.stdSimplex.map f) at hn
  rw [←hn,Category.assoc]
  rfl

/-- The characteristic maps of the ordinary simplicial set jointly cover
its actual Mathlib geometric realization. -/
theorem exists_characteristic_preimage (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    ∃ (n : Nat) (x : X.obj (op (SimplexCategory.mk n))) (t : (SimplexCategory.mk n).toTopObj),
      X.characteristicMapAt _ x t = p := by
  letI : SSet.nnToTop.{u}.IsLeftAdjoint := nnSSetTopAdj.isLeftAdjoint
  have hC := isColimitOfPreserves (forget TopCat.{u})
    (isColimitOfPreserves SSet.nnToTop (Presheaf.colimitOfRepresentable.{u} X))
  obtain ⟨j,f,hf⟩ := Types.jointly_surjective_of_isColimit hC p
  let a := j.unop.1.unop
  let x := j.unop.2
  let n := a.len
  have ha : SimplexCategory.mk n = a := rfl
  let y : (SimplexCategory.nnToTop.{u}.obj a) := (SSet.nnToTopSimplex.hom.app a) f
  have out : X.characteristicMapAt a x y.down = p := by
    unfold characteristicMapAt
    change (SSet.nnToTop.map (SSet.yonedaEquiv.symm x))
      ((SSet.nnToTopSimplex.inv.app a) y) = p
    change (SSet.nnToTop.map (SSet.yonedaEquiv.symm x)) f = p at hf
    have hy : (SSet.nnToTopSimplex.inv.app a) y = f := by
      change ((SSet.nnToTopSimplex.hom.app a ≫ SSet.nnToTopSimplex.inv.app a)) f = f
      rw [SSet.nnToTopSimplex.hom_inv_id_app]
      rfl
    rw [hy,hf]
  exact ⟨n,x,y.down,out⟩

/-- Every point of the pinned Mathlib realization has an actual interior
representative in a nondegenerate simplex: no zero barycentric coordinate
and no degeneracy. This is the pointwise normalization step toward
relative simplicial approximation. -/
theorem exists_positive_nondegenerate_characteristic_preimage
    (X : SSet.{u}) (p : SSet.nnToTop.obj X) :
    ∃ (n : Nat) (x : X.nonDegenerate n) (t : (SimplexCategory.mk n).toTopObj),
      X.characteristicMapAt _ x.val t = p ∧ ∀ j : Fin (n+1), 0 < t.val j := by
  classical
  let good (n : Nat) : Prop := ∃ (x : X.obj (op (SimplexCategory.mk n))) (t : (SimplexCategory.mk n).toTopObj),
    X.characteristicMapAt _ x t = p
  have ex : ∃ n, good n := X.exists_characteristic_preimage p
  let n := Nat.find ex
  obtain ⟨x,t,ht⟩ := Nat.find_spec ex
  have nd : x ∈ X.nonDegenerate n := by
    rw [mem_nonDegenerate_iff_notMem_degenerate]
    rintro ⟨m,hm,f,y,rfl⟩
    have h : good m := ⟨y,SimplexCategory.toTopMap f t,
      (X.characteristicMapAt_naturality f y t).symm.trans ht⟩
    exact (Nat.not_le_of_lt hm) (Nat.find_min' ex h)
  refine ⟨n,⟨x,nd⟩,t,ht,?_⟩
  intro j
  by_contra hpos
  have hz : t.val j=0 := le_antisymm (le_of_not_gt hpos) (zero_le)
  suffices impossible : ∀ (l : Nat) (x' : X.obj (op (SimplexCategory.mk l)))
      (t' : (SimplexCategory.mk l).toTopObj) (j' : Fin (l+1)),
      X.characteristicMapAt _ x' t' = p → t'.val j' = 0 →
      (∀ m, good m → l ≤ m) → False by
    exact impossible n x t j ht hz (fun _ h => Nat.find_min' ex h)
  intro l
  cases l with
  | zero =>
    intro x' t' j' _ hz' _
    have hs : ∑ i : Fin 1, t'.val i = 1 := t'.property
    rw [Fin.sum_univ_one] at hs
    have hj : j'=0 := by apply Fin.ext; have := j'.isLt; simp
    rw [hj,hs] at hz'
    exact one_ne_zero hz'
  | succ k =>
    intro x' t' j' ht' hz' least
    obtain ⟨y,hy⟩ := SimplexCategory.topFace_image j' t' hz'
    have e := X.characteristicMapAt_naturality (SimplexCategory.δ j') x' y
    rw [hy,ht'] at e
    exact (Nat.not_succ_le_self k) (least k ⟨X.map (SimplexCategory.δ j').op x',y,e⟩)

end SSet
