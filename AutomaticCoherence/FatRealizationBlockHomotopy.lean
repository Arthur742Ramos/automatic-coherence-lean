module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.BarycentricBlockExpansion
public import AutomaticCoherence.TopologicalSimplexMix

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory

/-- Insert an additional coordinate in each fibre of the ordinal map,
then move the weight to the additional coordinates. This is an actual
continuous map into the fat realization. -/
noncomputable def fatBlockHomotopy (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (p : (mk m).toTopObj) :
    C(unitInterval × (mk n).toTopObj,X.fatRealization) :=
  ⟨fun z => X.fatCharacteristic (X.map (blockProject f).op y)
    (mix _ z.1 (toTopMap (blockInsertOld f) z.2) (toTopMap (blockInsertFresh f) p)),
   (X.fatCharacteristic (X.map (blockProject f).op y)).continuous.comp
     ((continuous_mix _).comp
       (continuous_fst.prodMk (((continuous_toTopMap (blockInsertOld f)).comp continuous_snd).prodMk
         (continuous_const (y:=toTopMap (blockInsertFresh f) p)))))⟩

private theorem old_push {n m : Nat} (f : mk n ⟶ mk m) (q : (mk n).toTopObj) :
    toTopMap (blockProject f) (toTopMap (blockInsertOld f) q)=toTopMap f q := by
  rw [←toTopMap_comp_point,blockInsertOld_project]

private theorem new_push {n m : Nat} (f : mk n ⟶ mk m) (p : (mk m).toTopObj) :
    toTopMap (blockProject f) (toTopMap (blockInsertFresh f) p)=p := by
  rw [←toTopMap_comp_point,blockInsertFresh_project,toTopMap_id_point]

@[simp] theorem fatBlockHomotopy_zero (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (p : (mk m).toTopObj) (q : (mk n).toTopObj) :
    X.fatBlockHomotopy f y p (0,q) = X.fatCharacteristic (X.map f.op y) q := by
  letI := blockInsertOld_mono f
  change X.fatCharacteristic (X.map (blockProject f).op y)
    (mix _ 0 (toTopMap (blockInsertOld f) q) (toTopMap (blockInsertFresh f) p)) = _
  rw [mix_zero,←@SSet.fatCharacteristic_mono_naturality X _ _ (blockInsertOld f) (blockInsertOld_mono f)]
  rw [←FunctorToTypes.map_comp_apply,←op_comp,blockInsertOld_project]

@[simp] theorem fatBlockHomotopy_one (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (p : (mk m).toTopObj) (q : (mk n).toTopObj) :
    X.fatBlockHomotopy f y p (1,q) = X.fatCharacteristic y p := by
  letI := blockInsertFresh_mono f
  change X.fatCharacteristic (X.map (blockProject f).op y)
    (mix _ 1 (toTopMap (blockInsertOld f) q) (toTopMap (blockInsertFresh f) p)) = _
  rw [mix_one,←@SSet.fatCharacteristic_mono_naturality X _ _ (blockInsertFresh f) (blockInsertFresh_mono f)]
  rw [←FunctorToTypes.map_comp_apply,←op_comp,blockInsertFresh_project,op_id,
    FunctorToTypes.map_id_apply]

/-- The entire track remains over the same ordinary realization point
whenever the original coordinate distribution is in that fibre. -/
theorem fatToOrdinary_fatBlockHomotopy (X : SSet.{u}) {n m : Nat}
    (f : mk n ⟶ mk m) (y : X.obj (op (mk m))) (p : (mk m).toTopObj)
    (q : (mk n).toTopObj) (h : toTopMap f q=p) (t : unitInterval) :
    X.fatToOrdinary (X.fatBlockHomotopy f y p (t,q)) = X.characteristicMapAt (mk m) y p := by
  change X.characteristicMapAt _ (X.map (blockProject f).op y)
    (mix _ t (toTopMap (blockInsertOld f) q) (toTopMap (blockInsertFresh f) p)) = _
  rw [X.characteristicMapAt_naturality,toTopMap_mix,old_push,new_push,h,mix_self]

/-- Exact compatibility under every original monic face gluing.
Consequently the contraction cannot depend on choosing one displayed
face instead of another occurrence of the same padded carrier. -/
theorem fatBlockHomotopy_naturality (X : SSet.{u}) {n n' m : Nat}
    (g : mk n' ⟶ mk n) [Mono g] (f : mk n ⟶ mk m)
    (y : X.obj (op (mk m))) (p : (mk m).toTopObj) (q : (mk n').toTopObj) (t : unitInterval) :
    X.fatBlockHomotopy (g≫f) y p (t,q) = X.fatBlockHomotopy f y p (t,toTopMap g q) := by
  letI := blockMap_mono g f
  have label : X.map (blockMap g f).op (X.map (blockProject f).op y) =
      X.map (blockProject (g≫f)).op y := by
    rw [←FunctorToTypes.map_comp_apply,←op_comp,blockMap_project]
  change X.fatCharacteristic (X.map (blockProject (g≫f)).op y)
      (mix _ t (toTopMap (blockInsertOld (g≫f)) q) (toTopMap (blockInsertFresh (g≫f)) p)) =
    X.fatCharacteristic (X.map (blockProject f).op y)
      (mix _ t (toTopMap (blockInsertOld f) (toTopMap g q)) (toTopMap (blockInsertFresh f) p))
  have old : toTopMap (blockMap g f) (toTopMap (blockInsertOld (g≫f)) q) =
      toTopMap (blockInsertOld f) (toTopMap g q) := by
    rw [←toTopMap_comp_point,blockMap_old,toTopMap_comp_point]
  have fresh : toTopMap (blockMap g f) (toTopMap (blockInsertFresh (g≫f)) p) =
      toTopMap (blockInsertFresh f) p := by
    rw [←toTopMap_comp_point,blockMap_fresh]
  rw [←label,@SSet.fatCharacteristic_mono_naturality X _ _ (blockMap g f) (blockMap_mono g f),toTopMap_mix,old,fresh]

end SSet
