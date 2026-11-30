module

public import Mathlib
public import AutomaticCoherence.NativePinchedFactorEquivalence

@[expose] public section

open CategoryTheory Opposite
namespace HigherLambdaModel.Lambda.ExtensionalKan
open SimplexCategory SSet.OrdinaryKanMappingPath

noncomputable def compareIn (S : SimplicialSet) : NativeSimplicialMap S (ordinaryNative S.ordinary) where
  simplex n := (S.ordinaryDegree n).symm
  face_comm n i hi x := by
    let j : Fin (n+2) := ⟨i,by omega⟩
    apply (S.ordinaryDegree n).injective
    change S.ordinaryDegree n ((S.ordinaryDegree n).symm (S.face n i x))=
      S.ordinaryDegree n ((ordinaryNative S.ordinary).face n j.val ((S.ordinaryDegree (n+1)).symm x))
    rw [ordinaryNative_face,S.ordinary_face,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  degen_comm n i hi x := by
    let j : Fin (n+1) := ⟨i,by omega⟩
    apply (S.ordinaryDegree (n+1)).injective
    change S.ordinaryDegree (n+1) ((S.ordinaryDegree (n+1)).symm (S.degen n i x))=
      S.ordinaryDegree (n+1) ((ordinaryNative S.ordinary).degen n j.val ((S.ordinaryDegree n).symm x))
    rw [ordinaryNative_degen,S.ordinary_degen,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

noncomputable def compareOut (S : SimplicialSet) : NativeSimplicialMap (ordinaryNative S.ordinary) S where
  simplex n := S.ordinaryDegree n
  face_comm n i hi x := by
    let j : Fin (n+2) := ⟨i,by omega⟩
    change S.ordinaryDegree n ((ordinaryNative S.ordinary).face n j.val x)=S.face n j.val (S.ordinaryDegree (n+1) x)
    erw [ordinaryNative_face,S.ordinary_face]
  degen_comm n i hi x := by
    let j : Fin (n+1) := ⟨i,by omega⟩
    change S.ordinaryDegree (n+1) ((ordinaryNative S.ordinary).degen n j.val x)=S.degen n j.val (S.ordinaryDegree n x)
    erw [ordinaryNative_degen,S.ordinary_degen]

theorem compare_out_in (S : SimplicialSet) :
    (compareOut S).comp (compareIn S)=NativeSimplicialMap.id _ := by
  apply NativeSimplicialMap.extDegree
  intro n x
  exact Equiv.apply_symm_apply _ _

theorem compare_in_out (S : SimplicialSet) :
    (compareIn S).comp (compareOut S)=NativeSimplicialMap.id _ := by
  apply NativeSimplicialMap.extDegree
  intro n x
  exact Equiv.symm_apply_apply _ _

theorem NativeBoundary.Lifts.postIso {A B C : SimplicialSet} {p : NativeSimplicialMap A B}
    (hp : Lifts p) (g : NativeSimplicialMap B C) (h : NativeSimplicialMap C B)
    (gh : g.comp h=NativeSimplicialMap.id C) (hg : h.comp g=NativeSimplicialMap.id B) :
    Lifts (g.comp p) where
  vertex c := by
    obtain ⟨a,e⟩ := hp.vertex (h.simplex 0 c)
    refine ⟨a,?_⟩
    change g.simplex 0 (p.simplex 0 a)=c
    rw [e]
    exact congrArg (fun f : NativeSimplicialMap C C => f.simplex 0 c) gh
  simplex n F y align := by
    have e (i : Fin (n+2)) : p.simplex n (F.facet i)=B.face n i.val (h.simplex (n+1) y) := by
      have w := congrArg (h.simplex n) (align i)
      change h.simplex n (g.simplex n (p.simplex n (F.facet i)))=
        h.simplex n (C.face n i.val y) at w
      rw [h.face_comm n i.val (by omega)] at w
      have z := congrArg (fun f : NativeSimplicialMap B B => f.simplex n (p.simplex n (F.facet i))) hg
      exact z.symm.trans w
    obtain ⟨x,faces,hover⟩ := hp.simplex n F (h.simplex (n+1) y) e
    refine ⟨x,faces,?_⟩
    change g.simplex (n+1) (p.simplex (n+1) x)=y
    rw [hover]
    exact congrArg (fun f : NativeSimplicialMap C C => f.simplex (n+1) y) gh

/-- Exact §3.3 endpoint-fixed comparison for the original native
pinched objects, with actual ordinary simplicial homotopy inverse
data as input. The conclusion is stronger than a weak-equivalence
tag: two genuine original simplicial cylinder homotopies are given. -/
theorem NativeSimplicialMap.pinched_ordinary_homotopy_equivalence {S T : SimplicialSet}
    [SSet.KanComplex S.ordinary] [SSet.KanComplex T.ordinary]
    (f : NativeSimplicialMap S T) (hf : ordinaryHomotopyEquivalence f.ordinary)
    (a b : S.Obj) : ordinaryHomotopyEquivalence (f.pinched a b).ordinary := by
  let P := mappingPath f.ordinary
  let M := ordinaryNative P
  let i : NativeSimplicialMap S M := (ordinaryNativeMap (constantSection f.ordinary)).comp (compareIn S)
  let p₀ : NativeSimplicialMap M S := (compareOut S).comp (ordinaryNativeMap (q₀ f.ordinary))
  let p₁ : NativeSimplicialMap M T := (compareOut T).comp (ordinaryNativeMap (q₁ f.ordinary))
  have hn₀ : p₀.comp i=NativeSimplicialMap.id _ := by
    apply NativeSimplicialMap.extDegree
    intro n x
    change S.ordinaryDegree n ((q₀ f.ordinary).app _
      ((constantSection f.ordinary).app _ ((S.ordinaryDegree n).symm x)))=x
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (constantSection_q₀ f.ordinary) (op (SimplexCategory.mk n)))
      ((S.ordinaryDegree n).symm x)
    change (q₀ f.ordinary).app _ ((constantSection f.ordinary).app _ ((S.ordinaryDegree n).symm x))=
      (S.ordinaryDegree n).symm x at e
    rw [e,Equiv.apply_symm_apply]
  have hn₁ : p₁.comp i=f := by
    apply NativeSimplicialMap.extDegree
    intro n x
    change T.ordinaryDegree n ((q₁ f.ordinary).app _
      ((constantSection f.ordinary).app _ ((S.ordinaryDegree n).symm x)))=f.simplex n x
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (constantSection_q₁ f.ordinary) (op (SimplexCategory.mk n)))
      ((S.ordinaryDegree n).symm x)
    change (q₁ f.ordinary).app _ ((constantSection f.ordinary).app _ ((S.ordinaryDegree n).symm x))=
      f.ordinary.app _ ((S.ordinaryDegree n).symm x) at e
    rw [e,f.ordinary_degree,Equiv.apply_symm_apply]
  have r₀ : NativeBoundary.Lifts p₀ :=
    (ordinaryNative_boundary_lifts (q₀ f.ordinary) (q₀_boundary_lifts f.ordinary)).postIso
      (compareOut S) (compareIn S) (compare_out_in S) (compare_in_out S)
  have r₁ : NativeBoundary.Lifts p₁ :=
    (ordinaryNative_boundary_lifts (q₁ f.ordinary) (q₁_boundary_lifts f.ordinary hf)).postIso
      (compareOut T) (compareIn T) (compare_out_in T) (compare_in_out T)
  exact f.pinched_homotopy_equivalence_of_factor i p₀ p₁ hn₀ hn₁ r₀ r₁ a b

end HigherLambdaModel.Lambda.ExtensionalKan
