module

public import AutomaticCoherence.NativeRealizedComposition
public import Mathlib

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The native ordinary fundamental groupoid has the original vertices
and exact target-degenerate Path2 relation on native edges. -/
structure NativeFundamentalGroupoid (K : KanComplex) where
  vertex : K.Obj

instance (K : KanComplex) : Groupoid (NativeFundamentalGroupoid K) where
  Hom a b := NativePathClasses.Hom K a.vertex b.vertex
  id a := NativePathClasses.identity K a.vertex
  comp p q := NativePathClasses.compose K p q
  id_comp p := NativePathClasses.identity_comp K p
  comp_id p := NativePathClasses.comp_identity K p
  assoc p q r := NativePathClasses.assoc K p q r
  inv p := NativePathClasses.inverse K p
  inv_comp p := NativePathClasses.inverse_comp K p
  comp_inv p := NativePathClasses.comp_inverse K p

theorem KanComplex.realizedRefl (K : KanComplex) (a : K.Obj) :
    K.realizedEdge (K.reflPath a) = Path.refl (K.toSimplicialSet.realizedVertex a) := by
  let S := K.toSimplicialSet
  ext t
  change S.characteristicMap 1 (K.degen 0 0 a) (edgeParameter t) = S.realizedVertex a
  have h := S.characteristicMap_degen 0 (0 : Fin 1) a (edgeParameter t)
  change S.characteristicMap 1 (K.degen 0 0 a) (edgeParameter t) = _ at h
  rw [h]
  apply congrArg (S.characteristicMap 0 a)
  apply Subsingleton.elim

def pathClass {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    Path.Homotopic.Quotient a b := Quotient.mk _ p

/-- Actual functor into the genuine Mathlib topological fundamental
groupoid of the geometric realization. Composition is certified by
the original chosen triangle's characteristic homotopy. -/
noncomputable def KanComplex.fundamentalRealizationFunctor (K : KanComplex) :
    NativeFundamentalGroupoid K ⥤ FundamentalGroupoid K.toSimplicialSet.realization where
  obj a := ⟨K.toSimplicialSet.realizedVertex a.vertex⟩
  map {a b} h := Quotient.liftOn h
    (fun p => pathClass (K.realizedEdge p))
    (by
      intro p q h
      change Nonempty (K.Path2 p q) at h
      obtain ⟨η⟩ := h
      exact Quotient.sound ⟨K.realizedPath2 η⟩)
  map_id a := by
    change pathClass (K.realizedEdge (K.reflPath a.vertex)) =
      pathClass (Path.refl (K.toSimplicialSet.realizedVertex a.vertex))
    rw [K.realizedRefl]
  map_comp {a b c} h j := by
    refine Quotient.inductionOn₂ h j ?_
    intro p q
    change pathClass (K.realizedEdge (K.compPath p q)) =
      pathClass ((K.realizedEdge p).trans (K.realizedEdge q))
    exact Quotient.sound ⟨(K.realizedCompHomotopy p q).symm⟩

@[simp] theorem KanComplex.fundamentalRealizationFunctor_ofPath (K : KanComplex)
    {a b : NativeFundamentalGroupoid K} (p : K.PathSpace a.vertex b.vertex) :
    K.fundamentalRealizationFunctor.map (NativePathClasses.ofPath K p : a ⟶ b) =
      pathClass (K.realizedEdge p) := rfl

/-- Every point in the actual realization is connected to the original
vertex of one of its characteristic simplices, by a literal affine
path inside that simplex. -/
theorem KanComplex.exists_realizedVertex_path (K : KanComplex) (z : K.toSimplicialSet.realization) :
    ∃ a : K.Obj, Nonempty (Path (K.toSimplicialSet.realizedVertex a) z) := by
  let S := K.toSimplicialSet
  obtain ⟨n,x,t,e⟩ := S.ordinary.exists_characteristic_preimage z
  let b : SimplexCategory.mk 0 ⟶ SimplexCategory.mk n :=
    SimplexCategory.const _ _ 0
  let a := S.ordinaryDegree 0 (S.ordinary.map b.op x)
  let p0 := SimplexCategory.toTopMap b (default : (SimplexCategory.mk 0).toTopObj)
  let c := S.ordinary.characteristicMapAt (SimplexCategory.mk n) x
  have point : S.ordinary.characteristicMapAt (SimplexCategory.mk 0)
      (S.ordinary.map b.op x) (default : (SimplexCategory.mk 0).toTopObj) = S.realizedVertex a := by
    unfold SimplicialSet.realizedVertex SimplicialSet.characteristic
    change S.ordinary.characteristicMapAt (SimplexCategory.mk 0) (S.ordinary.map b.op x)
      (default : (SimplexCategory.mk 0).toTopObj) =
      S.ordinary.characteristicMapAt (SimplexCategory.mk 0)
        ((S.ordinaryDegree 0).symm (S.ordinaryDegree 0 (S.ordinary.map b.op x)))
        (default : (SimplexCategory.mk 0).toTopObj)
    rw [Equiv.symm_apply_apply]
  have source : c p0 = S.realizedVertex a :=
    (S.ordinary.characteristicMapAt_naturality b x _).symm.trans point
  refine ⟨a,⟨⟨⟨fun s => c (SimplexCategory.mix (SimplexCategory.mk n) s p0 t),?_⟩,?_,?_⟩⟩⟩
  · exact c.continuous.comp ((SimplexCategory.continuous_mix (SimplexCategory.mk n)).comp
    (continuous_id.prodMk (continuous_const (y:=(p0,t)))))
  · change c (SimplexCategory.mix (SimplexCategory.mk n) 0 p0 t) = _
    rw [SimplexCategory.mix_zero]
    exact source
  · change c (SimplexCategory.mix (SimplexCategory.mk n) 1 p0 t) = _
    rw [SimplexCategory.mix_one]
    exact e

/-- This actual functor is essentially surjective on objects. No
fullness or faithfulness claim is hidden in the statement. -/
theorem KanComplex.fundamentalRealizationFunctor_essSurj (K : KanComplex) :
    K.fundamentalRealizationFunctor.EssSurj := by
  constructor
  intro z
  obtain ⟨a,⟨p⟩⟩ := K.exists_realizedVertex_path z.as
  refine ⟨⟨a⟩,⟨?_⟩⟩
  exact @asIso _ _ _ _ (pathClass p : FundamentalGroupoid.mk (K.toSimplicialSet.realizedVertex a) ⟶ z)
    (IsIso.of_groupoid _)

end HigherLambdaModel.Lambda.ExtensionalKan
