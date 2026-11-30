module

public import Mathlib
public import AutomaticCoherence.OrdinaryBoundaryGluing
public import AutomaticCoherence.NativePinchedBoundaryLifting
public import AutomaticCoherence.OrdinarySimplicialAction

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory

/-- When the ordinary presentation map and exactly the supplied native
map have matching degree components, ordinary boundary RLP supplies
the native facet extension problem, including the degree-zero step. -/
theorem nativeBoundaryLifts_of_ordinary {S T : SimplicialSet}
    (p : NativeSimplicialMap S T) (P : S.ordinary⟶T.ordinary)
    (hP : ∀ n (x : S.ordinary.obj (op (mk n))),
      T.ordinaryDegree n (P.app _ x)=p.simplex n (S.ordinaryDegree n x))
    (h : ∀ n, HasLiftingProperty (SSet.boundary n).ι P) :
    NativeBoundary.Lifts p where
  vertex y := by
    letI := h 0
    obtain ⟨x,e⟩ := SSet.vertex_surj_of_boundary_zero P ((T.ordinaryDegree 0).symm y)
    refine ⟨S.ordinaryDegree 0 x,?_⟩
    rw [←hP,e,Equiv.apply_symm_apply]
  simplex n B y align := by
    let BB : SSet.OrdinaryBoundaryData S.ordinary n :=
      { facet := fun i => (S.ordinaryDegree n).symm (B.facet i)
        compatible := by
          cases n with
          | zero => exact True.intro
          | succ m =>
            intro i j ij i' j' hi hj
            apply (S.ordinaryDegree m).injective
            rw [S.ordinary_face,S.ordinary_face,Equiv.apply_symm_apply,Equiv.apply_symm_apply,hi,hj]
            exact B.compatible i j ij }
    letI := h (n+1)
    have align' (i : Fin (n+2)) : P.app _ (BB.facet i)=
        T.ordinary.map (δ i).op ((T.ordinaryDegree (n+1)).symm y) := by
      apply (T.ordinaryDegree n).injective
      rw [hP,T.ordinary_face,Equiv.apply_symm_apply]
      rw [Equiv.apply_symm_apply,align]
    obtain ⟨x,e,faces⟩ := SSet.OrdinaryBoundaryData.face_lift P BB _ align'
    refine ⟨S.ordinaryDegree (n+1) x,fun i => ?_,?_⟩
    · rw [←S.ordinary_face n i,faces]
      exact Equiv.apply_symm_apply _ _
    · rw [←hP,e,Equiv.apply_symm_apply]

end HigherLambdaModel.Lambda.ExtensionalKan
