module

public import Mathlib
public import AutomaticCoherence.SingularOrdinaryRelative
public import AutomaticCoherence.OrdinaryPathHomotopies
public import AutomaticCoherence.NativeSingularIntervalClassFullness

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet
open SimplexCategory unitInterval OrdinaryKanMappingPath
universe u

/-- Degree zero: every singular point can be compared to an actual
unit-image vertex by an ordinary simplicial homotopy. The homotopy
in the singular object is real, not an assertion of exact surjectivity. -/
theorem realizationUnit_vertex_homotopy_lift (X : SSet.{u})
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk 0))) :
    ∃ a : X.obj (op (mk 0)),
      OrdinaryHomotopic (singularCharacteristic ((nnSSetTopAdj.unit.app X).app _ a))
        (singularCharacteristic T) := by
  let Y := SSet.nnToTop.obj X
  let z := Y.nnToSSetObjEquiv _ T (default : (mk 0).toTopObj)
  obtain ⟨n,x,t,e⟩ := X.exists_characteristic_preimage z
  let b : mk 0⟶mk n := SimplexCategory.const _ _ 0
  let a := X.map b.op x
  let p₀ := toTopMap b (default : (mk 0).toTopObj)
  let c := X.characteristicMapAt (mk n) x
  let H : C(I × (mk 0).toTopObj,Y) :=
    ⟨fun q => c (mix (mk n) q.1 p₀ t),
      c.continuous.comp ((continuous_mix (mk n)).comp (continuous_fst.prodMk
        (continuous_const (y:=(p₀,t)))))⟩
  refine ⟨a,mapOfCell _ 0 (singularOrdinaryPrism H),?_,?_⟩
  · apply singularOrdinaryPrism_eval (t:=0)
    intro y
    change c (mix (mk n) 0 p₀ t)=Y.nnToSSetObjEquiv _ ((nnSSetTopAdj.unit.app X).app _ a) y
    erw [mix_zero,X.realizationUnit_characteristic]
    have e : y=(default : (mk 0).toTopObj) := Subsingleton.elim _ _
    rw [e]
    exact (X.characteristicMapAt_naturality b x _).symm
  · apply singularOrdinaryPrism_eval (t:=1)
    intro y
    change c (mix (mk n) 1 p₀ t)=Y.nnToSSetObjEquiv _ T y
    rw [mix_one,show y=(default : (mk 0).toTopObj) from Subsingleton.elim _ _]
    exact e

/-- Degree one: with the original native boundary specified, the
singular 1-simplex admits one actual native Kan edge and an actual
relative *ordinary singular cylinder* to its unit image. -/
theorem realizationUnit_edge_homotopy_lift (X : SSet.{u}) [SSet.KanComplex X]
    (T : (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).obj (op (mk 1)))
    (label : Fin 2 → X.obj (op (mk 0)))
    (faces : ∀ i, (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)).map (δ i).op T =
      (nnSSetTopAdj.unit.app X).app _ (label i)) :
    ∃ N : X.obj (op (mk 1)), (∀ i, X.map (δ i).op N=label i) ∧
      ∃ F : Δ[1]⟶pathObject (TopCat.nnToSSet.obj (SSet.nnToTop.obj X)),
        F≫eval _ 0=singularCharacteristic T ∧
        F≫eval _ 1=singularCharacteristic ((nnSSetTopAdj.unit.app X).app _ N) ∧
        (SSet.boundary.{u} 1).ι≫F=
          (SSet.boundary.{u} 1).ι≫singularCharacteristic T≫constantPath _ := by
  obtain ⟨N,nfaces,⟨R⟩⟩ := X.singularUnit_interval_class_full T label faces
  let U := (nnSSetTopAdj.unit.app X).app (op (mk 1)) N
  have e : X.characteristicMapAt (mk 1) N=(SSet.nnToTop.obj X).nnToSSetObjEquiv _ U :=
    (X.realizationUnit_characteristic 1 N).symm
  exact ⟨N,nfaces,singularOrdinaryHomotopyRel T U (e ▸ R)⟩

end SSet
