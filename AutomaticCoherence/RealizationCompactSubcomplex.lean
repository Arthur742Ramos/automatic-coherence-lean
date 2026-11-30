module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.RealizationCompactCellSupport

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet
open SimplexCategory

theorem characteristicMapAt_map {X Y : SSet.{u}} (F : X ⟶ Y) (a : SimplexCategory)
    (x : X.obj (op a)) (p : a.toTopObj) :
    (SSet.nnToTop.map F) (X.characteristicMapAt a x p) =
      Y.characteristicMapAt a (F.app (op a) x) p := by
  have h : SSet.yonedaEquiv.symm (F.app (op a) x) = SSet.yonedaEquiv.symm x ≫ F := by
    ext b f
    change Y.map f.down.op (F.app (op a) x) = F.app b (X.map f.down.op x)
    rw [←FunctorToTypes.naturality]
  unfold characteristicMapAt
  rw [h,Functor.map_comp,←Category.assoc]
  rfl

private instance finite_ord_hom (a b : SimplexCategory) : Finite (a⟶b) :=
  Finite.of_injective (fun f : a⟶b => f.toOrderHom.toFun)
    (fun _ _ h => Hom.ext _ _ (OrderHom.ext _ _ h))

private noncomputable def finiteGenerated (X : SSet.{u}) (L : Finset (InteriorCellLabel X)) :
    X.Subcomplex :=
  ⨆ l : (L : Set (InteriorCellLabel X)), Subcomplex.ofSimplex l.val.2.val

private theorem finiteGenerated_finite_cellLabels (X : SSet.{u}) (L : Finset (InteriorCellLabel X)) :
    Finite (InteriorCellLabel (X.finiteGenerated L).toSSet) := by
  classical
  let A := X.finiteGenerated L
  let Index := Σ l : (L : Set (InteriorCellLabel X)),
      Σ k : Fin (l.val.1+1), (mk k.val ⟶ mk l.val.1)
  letI (l : (L : Set (InteriorCellLabel X))) (k : Fin (l.val.1+1)) :
      Fintype (mk k.val ⟶ mk l.val.1) := Fintype.ofFinite _
  letI (l : (L : Set (InteriorCellLabel X))) :
      Fintype (Σ k : Fin (l.val.1+1), (mk k.val ⟶ mk l.val.1)) := inferInstance
  letI : Fintype Index := inferInstanceAs (Fintype
    (Σ l : (L : Set (InteriorCellLabel X)), Σ k : Fin (l.val.1+1), (mk k.val ⟶ mk l.val.1)))
  let code (i : Index) : Σ n : Nat, X.obj (op (mk n)) :=
    ⟨i.2.1.val, X.map i.2.2.op i.1.val.2.val⟩
  let incl (z : InteriorCellLabel A.toSSet) : Σ n : Nat, X.obj (op (mk n)) :=
    ⟨z.1,z.2.val.val⟩
  have inj : Function.Injective incl := by
    rintro ⟨k,y⟩ ⟨j,z⟩ h
    have e := congrArg Sigma.fst h
    change k=j at e
    subst j
    have he := eq_of_heq (Sigma.ext_iff.mp h).2
    have eq : y=z := Subtype.ext (Subtype.ext he)
    subst z
    rfl
  have himg : ∀ z, incl z ∈ Set.range code := by
    rintro ⟨k,y⟩
    have hy := y.val.property
    change y.val.val ∈ (X.finiteGenerated L).obj _ at hy
    unfold finiteGenerated at hy
    rw [Subpresheaf.iSup_obj,Set.mem_iUnion] at hy
    obtain ⟨l,hl⟩ := hy
    obtain ⟨f,eq⟩ := (Subcomplex.mem_ofSimplex_obj_iff l.val.2.val y.val.val).mp hl
    have nd : y.val.val ∈ X.nonDegenerate k := (A.mem_nonDegenerate_iff y.val).mp y.property
    haveI : Mono f := X.mono_of_nonDegenerate ⟨y.val.val,nd⟩ f l.val.2.val eq
    have le : k≤l.val.1 := len_le_of_mono f
    let i : Index := ⟨l,⟨k,by omega⟩,f⟩
    refine ⟨i,?_⟩
    exact congrArg (Sigma.mk k) eq
  letI : Finite (Set.range code) := (Set.finite_range code).to_subtype
  exact Finite.of_injective (fun z => (⟨incl z,himg z⟩ : Set.range code))
    (fun x y h => inj (congrArg Subtype.val h))

/-- Every compact subset of the actual Mathlib realization comes from
the realization of a genuine subcomplex with only finitely many
nondegenerate simplices. This is image containment, not just a pointwise
bound on dimensions or a finite collection of unrelated charts. -/
theorem compact_subset_realization_of_finite_subcomplex (X : SSet.{u})
    (C : Set (SSet.nnToTop.obj X)) (hC : IsCompact C) :
    ∃ A : X.Subcomplex, Finite (InteriorCellLabel A.toSSet) ∧
      C ⊆ Set.range (SSet.nnToTop.map A.ι) := by
  obtain ⟨L,hL⟩ := X.isCompact_subsets_finite_characteristics C hC
  let A := X.finiteGenerated L
  refine ⟨A,X.finiteGenerated_finite_cellLabels L,?_⟩
  intro p hp
  obtain ⟨v,hvChart⟩ := Set.mem_iUnion.mp (hL hp)
  obtain ⟨hvin,hp'⟩ := Set.mem_iUnion.mp hvChart
  obtain ⟨t,rfl⟩ := hp'
  have hmem : v.2.val ∈ A.obj (op (mk v.1)) := by
    change v.2.val ∈ (X.finiteGenerated L).obj _
    unfold finiteGenerated
    rw [Subpresheaf.iSup_obj,Set.mem_iUnion]
    exact ⟨⟨v,hvin⟩,Subcomplex.mem_ofSimplex_obj _⟩
  let w : A.toSSet.obj (op (mk v.1)) := ⟨v.2.val,hmem⟩
  refine ⟨A.toSSet.characteristicMapAt _ w t,?_⟩
  rw [characteristicMapAt_map]
  rfl

end SSet
