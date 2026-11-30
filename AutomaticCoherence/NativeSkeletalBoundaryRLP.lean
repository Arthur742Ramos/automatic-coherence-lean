module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.NativeSkeletalLiftZero
public import AutomaticCoherence.NativeHornAttachmentInterpreter

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory
universe u

namespace RelativeSkeletalLift
variable {X K L : SSet.{u}} {A : X.Subcomplex} {p : K⟶L} {uA : A.toSSet⟶K} {v : X⟶L}
    (sq : CommSq uA A.ι p v) (all : ∀ n, HasLiftingProperty (SSet.boundary.{u} n).ι p)

noncomputable def tower : (n : Nat) → RelativeSkeletalLift p uA v n
  | 0 => haveI := all 0; RelativeSkeletalLift.zero sq
  | n+1 => haveI := all (n+1); (tower n).next sq

theorem tower_step (n : Nat) :
    X.nativeSkeletonStep n≫(tower sq all (n+1)).map=(tower sq all n).map := by
  haveI := all (n+1)
  exact (tower sq all n).next_coherent sq

theorem tower_compatible {n m : Nat} (le : n ≤ m) :
    inclusionOfLE (X.nativeSkeleton_mono le)≫(tower sq all m).map=(tower sq all n).map := by
  induction le with
  | refl =>
    have id : inclusionOfLE (X.nativeSkeleton_mono (le_refl n))=
      𝟙 (X.nativeSkeleton n).toSSet := rfl
    rw [id,Category.id_comp]
  | @step m nm ih =>
    have e : inclusionOfLE (X.nativeSkeleton_mono (Nat.le.step nm))=
        inclusionOfLE (X.nativeSkeleton_mono nm)≫X.nativeSkeletonStep m := rfl
    rw [e,Category.assoc,tower_step,ih]

def levelCell (a : SimplexCategoryᵒᵖ) (x : X.obj a) : (X.nativeSkeleton a.unop.len).toSSet.obj a :=
  ⟨x,⟨a.unop.len,le_rfl,eqToHom (SimplexCategory.ext rfl),X.map (eqToHom
    (SimplexCategory.ext rfl : SimplexCategory.mk a.unop.len = a.unop)).op x,by
      rw [←FunctorToTypes.map_comp_apply,←op_comp,eqToHom_trans,eqToHom_refl,op_id,FunctorToTypes.map_id_apply]⟩⟩

theorem tower_eval {n m : Nat} (le : n ≤ m) (a : SimplexCategoryᵒᵖ)
    (x : (X.nativeSkeleton n).toSSet.obj a) :
    (tower sq all m).map.app a ⟨x.val,X.nativeSkeleton_mono le a x.property⟩=
      (tower sq all n).map.app a x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (tower_compatible sq all le) a) x

/-- Glue the compatible dimensionwise lifts to an actual full map.
Each point is evaluated at its finite dimension, with the max of the
two dimensions used solely to verify naturality. -/
noncomputable def full : X⟶K where
  app a := ↾fun x => (tower sq all a.unop.len).map.app a (levelCell a x)
  naturality a b f := by
    ext x
    let n := max a.unop.len b.unop.len
    have ha : a.unop.len ≤ n := le_max_left _ _
    have hb : b.unop.len ≤ n := le_max_right _ _
    have e := tower_eval sq all ha a (levelCell a x)
    have e' := tower_eval sq all hb b (levelCell b (X.map f x))
    change _=(K.map f ((tower sq all a.unop.len).map.app a (levelCell a x)))
    change (tower sq all b.unop.len).map.app b (levelCell b (X.map f x))=_
    rw [←e,←e']
    let v : (X.nativeSkeleton n).toSSet.obj a :=
      ⟨x,X.nativeSkeleton_mono ha a (levelCell a x).property⟩
    exact ConcreteCategory.congr_hom ((tower sq all n).map.naturality f) v

theorem full_old : A.ι≫full sq all=uA := by
  apply NatTrans.ext
  funext a
  ext x : 3
  exact (tower sq all a.unop.len).old a (levelCell a x.val) x.property

theorem full_over : full sq all≫p=v := by
  apply NatTrans.ext
  funext a
  ext x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower sq all a.unop.len).over a) (levelCell a x)

end RelativeSkeletalLift

/-- No simplicial model structure is needed: literal standard boundary
lifting implies lifting against inclusion of every actual subcomplex. -/
theorem subcomplex_rlp_of_boundaries {X K L : SSet.{u}} (p : K⟶L)
    (all : ∀ n, HasLiftingProperty (SSet.boundary.{u} n).ι p) (A : X.Subcomplex) :
    HasLiftingProperty A.ι p := by
  constructor
  intro u v sq
  exact ⟨⟨RelativeSkeletalLift.full sq all,RelativeSkeletalLift.full_old sq all,RelativeSkeletalLift.full_over sq all⟩⟩

end SSet
