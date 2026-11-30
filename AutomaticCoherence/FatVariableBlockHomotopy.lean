module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.BarycentricBlockSquare

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory

/-- Block contraction over a moving base point of a fixed coarse
simplex. The coarse coordinates are the actual pushforward of the fine
coordinates, not independent or fixed parameters. -/
noncomputable def fatVariableBlockHomotopy (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) :
    C(unitInterval × (mk n).toTopObj,X.fatRealization) :=
  ⟨fun z => X.fatCharacteristic (X.map (blockProject f).op y)
      (mix _ z.1 (toTopMap (blockInsertOld f) z.2) (toTopMap (f≫blockInsertFresh f) z.2)),
   (X.fatCharacteristic (X.map (blockProject f).op y)).continuous.comp
     ((continuous_mix _).comp
       (continuous_fst.prodMk (((continuous_toTopMap (blockInsertOld f)).comp continuous_snd).prodMk
         ((continuous_toTopMap (f≫blockInsertFresh f)).comp continuous_snd))))⟩

theorem fatVariableBlockHomotopy_eq (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (q : (mk n).toTopObj) (t : unitInterval) :
    X.fatVariableBlockHomotopy f y (t,q) = X.fatBlockHomotopy f y (toTopMap f q) (t,q) := by
  change X.fatCharacteristic (X.map (blockProject f).op y)
    (mix _ t (toTopMap (blockInsertOld f) q) (toTopMap (f≫blockInsertFresh f) q)) = _
  rw [toTopMap_comp_point]
  rfl

@[simp] theorem fatVariableBlockHomotopy_zero (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (q : (mk n).toTopObj) :
    X.fatVariableBlockHomotopy f y (0,q) = X.fatCharacteristic (X.map f.op y) q :=
  (X.fatVariableBlockHomotopy_eq f y q 0).trans (X.fatBlockHomotopy_zero f y _ q)

@[simp] theorem fatVariableBlockHomotopy_one (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (q : (mk n).toTopObj) :
    X.fatVariableBlockHomotopy f y (1,q) = X.fatCharacteristic y (toTopMap f q) :=
  (X.fatVariableBlockHomotopy_eq f y q 1).trans (X.fatBlockHomotopy_one f y _ q)

theorem fatToOrdinary_fatVariableBlockHomotopy (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (q : (mk n).toTopObj) (t : unitInterval) :
    X.fatToOrdinary (X.fatVariableBlockHomotopy f y (t,q)) =
      X.characteristicMapAt (mk m) y (toTopMap f q) :=
  by rw [fatVariableBlockHomotopy_eq,X.fatToOrdinary_fatBlockHomotopy f y _ q rfl t]

/-- Simultaneous partial face deletion in both fine and coarse
ordinals. This is strictly compatible before realization descends, so
a zero coarse coordinate can drop its entire block. -/
theorem fatBlockHomotopy_naturality_square (X : SSet.{u}) {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono g] [Mono h] (comm : f'≫h=g≫f)
    (y : X.obj (op (mk m))) (p : (mk m').toTopObj) (q : (mk n').toTopObj) (t : unitInterval) :
    X.fatBlockHomotopy f' (X.map h.op y) p (t,q) =
      X.fatBlockHomotopy f y (toTopMap h p) (t,toTopMap g q) := by
  let e := blockSquareMap f f' g h comm
  letI : Mono e := blockSquareMap_mono f f' g h comm
  have label : X.map e.op (X.map (blockProject f).op y) =
      X.map (blockProject f').op (X.map h.op y) := by
    rw [←FunctorToTypes.map_comp_apply,←op_comp,show e≫blockProject f=blockProject f'≫h from
      blockSquareMap_project f f' g h comm,op_comp,FunctorToTypes.map_comp_apply]
  change X.fatCharacteristic (X.map (blockProject f').op (X.map h.op y))
    (mix _ t (toTopMap (blockInsertOld f') q) (toTopMap (blockInsertFresh f') p)) =
      X.fatCharacteristic (X.map (blockProject f).op y)
        (mix _ t (toTopMap (blockInsertOld f) (toTopMap g q))
           (toTopMap (blockInsertFresh f) (toTopMap h p)))
  have old : toTopMap e (toTopMap (blockInsertOld f') q) =
      toTopMap (blockInsertOld f) (toTopMap g q) := by
    rw [←toTopMap_comp_point,show blockInsertOld f'≫e=g≫blockInsertOld f from blockSquareMap_old f f' g h comm,
      toTopMap_comp_point]
  have fresh : toTopMap e (toTopMap (blockInsertFresh f') p) =
      toTopMap (blockInsertFresh f) (toTopMap h p) := by
    rw [←toTopMap_comp_point,show blockInsertFresh f'≫e=h≫blockInsertFresh f from blockSquareMap_fresh f f' g h comm,
      toTopMap_comp_point]
  rw [←label,X.fatCharacteristic_mono_naturality,toTopMap_mix,old,fresh]

@[simp] theorem fatVariableBlockHomotopy_naturality_fine (X : SSet.{u}) {n n' m : Nat}
    (g : mk n' ⟶ mk n) [Mono g] (f : mk n ⟶ mk m)
    (y : X.obj (op (mk m))) (q : (mk n').toTopObj) (t : unitInterval) :
    X.fatVariableBlockHomotopy (g≫f) y (t,q) =
      X.fatVariableBlockHomotopy f y (t,toTopMap g q) := by
  rw [fatVariableBlockHomotopy_eq,fatVariableBlockHomotopy_eq,toTopMap_comp_point,X.fatBlockHomotopy_naturality]

theorem fatVariableBlockHomotopy_naturality_square (X : SSet.{u}) {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono g] [Mono h] (comm : f'≫h=g≫f)
    (y : X.obj (op (mk m))) (q : (mk n').toTopObj) (t : unitInterval) :
    X.fatVariableBlockHomotopy f' (X.map h.op y) (t,q) =
      X.fatVariableBlockHomotopy f y (t,toTopMap g q) := by
  rw [fatVariableBlockHomotopy_eq,fatVariableBlockHomotopy_eq,
    X.fatBlockHomotopy_naturality_square f f' g h comm]
  rw [←toTopMap_comp_point,comm,toTopMap_comp_point]

end SSet
