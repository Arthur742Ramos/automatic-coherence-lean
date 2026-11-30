module

public import AutomaticCoherence.NativeSimplicialSkeleton
public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet
open SimplexCategory

theorem nativeSkeleton_mono (X : SSet.{u}) {n m : Nat} (h : n≤m) :
    X.nativeSkeleton n ≤ X.nativeSkeleton m := by
  intro a x hx
  obtain ⟨k,b,f,y,e⟩ := hx
  exact ⟨k,b.trans h,f,y,e⟩

def nativeSkeletonStep (X : SSet.{u}) (n : Nat) :
    (X.nativeSkeleton n).toSSet ⟶ (X.nativeSkeleton (n+1)).toSSet where
  app a := ↾fun x => ⟨x.val,(X.nativeSkeleton_mono (Nat.le_succ n) a x.property)⟩
  naturality _ _ _ := rfl

private theorem not_epi_composite_image_len_lt {a b : SimplexCategory} (f : a ⟶ b)
    (he : ¬Epi f) : (image f).len < b.len := by
  have d := len_le_of_mono (image.ι f)
  refine lt_of_le_of_ne d (fun dim => ?_)
  have eq : image f=b := SimplexCategory.ext _ _ dim
  have ei : Epi (image.ι f) := by
    have ident : ∀ (m n : SimplexCategory) (q : m ⟶ n), Mono q → m=n → Epi q := by
      intro m n q mono same
      subst n
      induction m using SimplexCategory.rec
      rw [SimplexCategory.eq_id_of_mono q]
      infer_instance
    exact ident _ _ _ inferInstance eq
  letI : Epi (image.ι f) := ei
  apply he
  rw [←image.fac f]
  infer_instance

theorem boundary_map_mem_previous {X : SSet.{u}} {a : SimplexCategory} {n : Nat}
    (f : a ⟶ mk (n+1)) (y : X.nonDegenerate (n+1)) :
    X.map f.op y.val ∈ (X.nativeSkeleton n).obj (op a) ↔ ¬Epi f := by
  induction a using SimplexCategory.rec with
  | h d =>
    constructor
    · intro v e
      letI : Epi f := e
      have m := (X.nativeSkeleton_mem_of_epi_core f y).mp v
      omega
    · intro h
      have d := not_epi_composite_image_len_lt f h
      let k := (image f).len
      have E : image f=mk k := SimplexCategory.ext _ _ rfl
      refine ⟨k,by exact Nat.le_of_lt_succ d,factorThruImage f≫eqToHom E,
        X.map (eqToHom E.symm ≫ image.ι f).op y.val,?_⟩
      rw [←FunctorToTypes.map_comp_apply,←op_comp,Category.assoc,←Category.assoc (eqToHom E),
        eqToHom_trans,eqToHom_refl,Category.id_comp,image.fac]

/-- Each newly attached simplex includes its entire degeneracy family
in the next skeleton, via actual ordinal composition. -/
def nativeSkeletonTopChart (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1)) :
    StdBlockSimplex (n+1) ⟶ (X.nativeSkeleton (n+1)).toSSet where
  app a := ↾fun f => ⟨X.map (stdSimplex.objEquiv f).op y.val,
    ⟨n+1,le_rfl,stdSimplex.objEquiv f,y.val,rfl⟩⟩
  naturality a b q := by
    ext f
    apply Subtype.ext
    change X.map (q.unop≫stdSimplex.objEquiv f).op y.val =
      X.map q (X.map (stdSimplex.objEquiv f).op y.val)
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

/-- The chart restricted to the literal simplicial boundary attaches
to the previous skeleton. In the interior Eilenberg–Zilber fixes the
unique new label. -/
def nativeSkeletonAttach (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1)) :
    (SSet.boundary.{u} (n+1)).toSSet ⟶ (X.nativeSkeleton n).toSSet where
  app a := ↾fun f => ⟨X.map (stdSimplex.objEquiv f.val).op y.val,by
    have h : ¬Epi (stdSimplex.objEquiv f.val) :=
      fun E => f.property (epi_iff_surjective.mp E)
    have K := (boundary_map_mem_previous (stdSimplex.objEquiv f.val) y).mpr h
    exact K⟩
  naturality a b q := by
    ext f
    apply Subtype.ext
    change X.map (q.unop≫stdSimplex.objEquiv f.val).op y.val =
      X.map q (X.map (stdSimplex.objEquiv f.val).op y.val)
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

theorem nativeSkeletonChart_square (X : SSet.{u}) {n : Nat} (y : X.nonDegenerate (n+1)) :
    (SSet.boundary.{u} (n+1)).ι ≫ X.nativeSkeletonTopChart y =
      X.nativeSkeletonAttach y ≫ X.nativeSkeletonStep n := by
  ext a x
  rfl

end SSet
