module

public import Mathlib
public import AutomaticCoherence.FatStandardBlockPair

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet
open SimplexCategory

/-- Simplicial morphisms give genuine continuous fat realization maps;
a degenerate output simplex still keeps its full original arity. -/
noncomputable def fatRealizationMap {X Y : SSet.{u}} (F : X ⟶ Y) :
    C(X.fatRealization,Y.fatRealization) := by
  let f : FatPrepoint X → Y.fatRealization := fun q =>
    Y.fatCharacteristic (F.app _ q.1.2) q.2
  have rel (a b : FatPrepoint X) (h : FatRel X a b) : f a=f b := by
    cases h with
    | @glue k n g hm x q =>
      letI : Mono g := hm
      have e : F.app _ (X.map g.op x)=Y.map g.op (F.app _ x) := ConcreteCategory.congr_hom (F.naturality g.op) x
      change Y.fatCharacteristic (F.app _ (X.map g.op x)) q =
        Y.fatCharacteristic (F.app _ x) (toTopMap g q)
      rw [e,Y.fatCharacteristic_mono_naturality]
  have cont : Continuous f := by
    apply continuous_sigma
    rintro ⟨n,x⟩
    exact (Y.fatCharacteristic (F.app _ x)).continuous
  exact ⟨Quot.lift f rel,continuous_quot_lift rel cont⟩

theorem fatRealizationMap_chart {X Y : SSet.{u}} (F : X ⟶ Y) {n : Nat}
    (x : X.obj (op (mk n))) (p : (mk n).toTopObj) :
    fatRealizationMap F (X.fatCharacteristic x p) = Y.fatCharacteristic (F.app _ x) p := rfl

private theorem fatRealizationMap_variableBlock {X Y : SSet.{u}} (F : X ⟶ Y) {n m : Nat}
    (f : mk n ⟶ mk m) (x : X.obj (op (mk m))) (q : (mk n).toTopObj) (t : unitInterval) :
    fatRealizationMap F (X.fatVariableBlockHomotopy f x (t,q)) =
      Y.fatVariableBlockHomotopy f (F.app _ x) (t,q) := by
  change Y.fatCharacteristic (F.app _ (X.map (blockProject f).op x)) _ =
    Y.fatCharacteristic (Y.map (blockProject f).op (F.app _ x)) _
  have e : F.app (op (mk (m + 1 + n))) (X.map (blockProject f).op x) = Y.map (blockProject f).op (F.app _ x) :=
    ConcreteCategory.congr_hom (F.naturality (blockProject f).op) x
  rw [e]

/-- The universal moving-base block homotopy is natural under every
monic coarse face inclusion, including after going through actual fat
quotients. This is not a naturality claim for degeneracy collapse. -/
theorem standardFatBlockTrack_naturality_mono {m m' : Nat} (h : mk m' ⟶ mk m) [Mono h]
    (t : unitInterval) (q : (StdBlockSimplex.{u} m').fatRealization) :
    fatRealizationMap (SSet.stdSimplex.map h) (standardFatBlockTrack.{u} m' (t,q)) =
      standardFatBlockTrack.{u} m (t,fatRealizationMap (SSet.stdSimplex.map h) q) := by
  refine Quot.inductionOn q ?_
  rintro ⟨⟨n,x⟩,p⟩
  let f := stdSimplex.objEquiv x
  change fatRealizationMap (SSet.stdSimplex.map h) (standardFatBlockTrack.{u} m'
    (t,(StdBlockSimplex.{u} m').fatCharacteristic (stdBlockLabel f) p)) =
    standardFatBlockTrack.{u} m (t,fatRealizationMap (SSet.stdSimplex.map h)
      ((StdBlockSimplex.{u} m').fatCharacteristic (stdBlockLabel f) p))
  rw [standardFatBlockTrack_chart,fatRealizationMap_variableBlock,fatRealizationMap_chart]
  change (StdBlockSimplex.{u} m).fatVariableBlockHomotopy f (stdBlockLabel ((𝟙 (mk m'))≫h)) (t,p) =
    standardFatBlockTrack.{u} m (t,(StdBlockSimplex.{u} m).fatCharacteristic (stdBlockLabel (f≫h)) p)
  rw [Category.id_comp,standardFatBlockTrack_chart]
  have lab : stdBlockLabel h = (StdBlockSimplex.{u} m).map h.op (stdBlockLabel (𝟙 (mk m))) := by
    change stdBlockLabel h = stdBlockLabel (h≫𝟙 (mk m))
    rw [Category.comp_id]
  rw [lab]
  have sq : f≫h=𝟙 (mk n)≫(f≫h) := (Category.id_comp _).symm
  rw [fatVariableBlockHomotopy_naturality_square (StdBlockSimplex.{u} m) (f≫h) f (𝟙 _) h sq,
    toTopMap_id_point]

end SSet
