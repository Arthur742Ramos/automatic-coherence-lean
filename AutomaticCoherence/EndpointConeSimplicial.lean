module

public import Mathlib
public import AutomaticCoherence.EndpointConeNaturality

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SSet.EndpointCone
open SimplexCategory unitInterval
universe u

variable {X : Type u} [TopologicalSpace X]

def pinchedPrecomp {c d : SimplexCategory} (f : c ⟶ d) {a b : X}
    (F : PinnedSimplex d.len a b) : PinnedSimplex c.len a b := by
  refine ⟨F.val.comp (SimplexCategory.nnToTop₀.map (coneHom f)).hom,?_,?_⟩
  · let q := geometricVertex c 0
    change F.val (toTopMap (coneHom f) (geometricVertex (mk (c.len+1)) 0))=a
    rw [←cone_zero c.len q,cone_natural,cone_zero]
    exact F.property.1
  · intro q
    change F.val (toTopMap (coneHom f) (toTopMap (δ (0 : Fin (c.len+2))) q))=b
    rw [←cone_one c.len q,cone_natural,cone_one]
    exact F.property.2 _

@[simp] theorem pinchedPrecomp_eval {c d : SimplexCategory} (f : c ⟶ d) {a b : X}
    (F : PinnedSimplex d.len a b) (z : (mk (c.len+1)).toTopObj) :
    (pinchedPrecomp f F).val z=F.val (toTopMap (coneHom f) z) := rfl

/-- The actual pinched singular simplicial set in degreewise continuous
simplex presentation. The simplicial operators adjoin and fix ordinal
vertex zero, irrespective of whether the remaining map is injective. -/
def pinchedSingular (a b : X) : SSet.{u} where
  obj c := PinnedSimplex c.unop.len a b
  map f := ↾fun F => pinchedPrecomp f.unop F
  map_id c := by
    ext F
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change (pinchedPrecomp (𝟙 c.unop) F).val z=F.val z
    rw [pinchedPrecomp_eval,coneHom_id]
    exact congrArg F.val (CategoryTheory.congr_fun
      (SimplexCategory.nnToTop₀.map_id (mk (c.unop.len+1))) z)
  map_comp f g := by
    ext F
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change (pinchedPrecomp (g.unop≫f.unop) F).val z=
      (pinchedPrecomp g.unop (pinchedPrecomp f.unop F)).val z
    repeat rw [pinchedPrecomp_eval]
    rw [←toTopMap_comp_point,←coneHom_comp]

/-- In the compact-open path space, the explicit cone formula gives an
actual isomorphism with Mathlib's singular simplicial set, for every
pair of points and in all dimensions. -/
noncomputable def pinchedSingularIso (a b : X) :
    pinchedSingular a b ≅ TopCat.nnToSSet.obj (TopCat.of (_root_.Path a b)) := by
  let P := TopCat.of (_root_.Path a b)
  refine NatIso.ofComponents (fun c => Equiv.toIso
    ((familyEquiv c.unop.len a b).trans (P.nnToSSetObjEquiv c).symm)) ?_
  intro c d f
  ext F
  apply (P.nnToSSetObjEquiv d).injective
  apply ContinuousMap.ext
  intro x
  apply _root_.Path.ext
  funext t
  change toFamily (pinchedPrecomp f.unop F) x t = toFamily F (toTopMap f.unop x) t
  erw [toFamily_eval,toFamily_eval,pinchedPrecomp_eval,cone_natural]

theorem pinchedSingularIso_eval (a b : X) {n : ℕ} (F : PinnedSimplex n a b)
    (z : (mk n).toTopObj) (t : I) :
    (TopCat.of (_root_.Path a b)).nnToSSetObjEquiv _ ((pinchedSingularIso a b).hom.app (op (mk n)) F) z t =
      F.val (cone n (z,t)) := by
  unfold pinchedSingularIso
  change ((TopCat.of (_root_.Path a b)).nnToSSetObjEquiv _)
    (((TopCat.of (_root_.Path a b)).nnToSSetObjEquiv (op (mk n))).symm (toFamily F)) z t=_
  rw [Equiv.apply_symm_apply,toFamily_eval]

end SSet.EndpointCone
