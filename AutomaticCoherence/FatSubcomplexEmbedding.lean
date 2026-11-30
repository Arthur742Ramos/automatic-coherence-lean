module

public import Mathlib
public import AutomaticCoherence.FatSkeletonTopologicalPushout

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet
open SimplexCategory

theorem fatRealization_isClosed_iff (X : SSet.{u}) (B : Set X.fatRealization) :
    IsClosed B ↔ ∀ (d : Nat) (x : X.obj (op (mk d))), IsClosed (X.fatCharacteristic x ⁻¹' B) := by
  let q : FatPrepoint X → X.fatRealization := Quot.mk (FatRel X)
  have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
  rw [←hq.isClosed_preimage]
  erw [isClosed_sigma_iff]
  constructor
  · intro h d x
    exact h ⟨d,x⟩
  · intro h z
    exact h z.1 z.2

private def Subcomplex.liftFatInterior {X : SSet.{u}} (A : X.Subcomplex)
    (r : A.toSSet.FatInterior) : X.FatInterior :=
  ⟨⟨r.1.1,r.1.2.val⟩,r.2⟩

private theorem Subcomplex.liftFatInterior_injective {X : SSet.{u}} (A : X.Subcomplex) :
    Function.Injective A.liftFatInterior := by
  rintro ⟨⟨n,x⟩,p⟩ ⟨⟨m,y⟩,q⟩ h
  have e : n=m := congrArg (fun v : X.FatInterior => v.1.1) h
  subst m
  have lab : x=y := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst h)).2)
  subst y
  have coord : p=q := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst q
  rfl

private theorem Subcomplex.liftFatInterior_map {X : SSet.{u}} (A : X.Subcomplex)
    (r : A.toSSet.FatInterior) :
    fatRealizationMap A.ι (A.toSSet.fatInteriorEquiv r)=X.fatInteriorEquiv (A.liftFatInterior r) := rfl

theorem Subcomplex.fatRealization_injective {X : SSet.{u}} (A : X.Subcomplex) :
    Function.Injective (fatRealizationMap A.ι) := by
  intro p q h
  obtain ⟨r,rfl⟩ := A.toSSet.fatInteriorEquiv.surjective p
  obtain ⟨s,rfl⟩ := A.toSSet.fatInteriorEquiv.surjective q
  rw [A.liftFatInterior_map,A.liftFatInterior_map] at h
  exact congrArg A.toSSet.fatInteriorEquiv (A.liftFatInterior_injective (X.fatInteriorEquiv.injective h))

private instance finite_ordinal_hom (a b : SimplexCategory) : Finite (a⟶b) :=
  Finite.of_injective (fun f : a⟶b => f.toOrderHom.toFun)
    (fun _ _ h => Hom.ext _ _ (OrderHom.ext _ _ h))

private def FatFaceIndex (d : Nat) := Σ j : Fin (d+1), {f : mk j.val ⟶ mk d // Mono f}

private noncomputable def fatSubcomplexPiece {X : SSet.{u}} (A : X.Subcomplex)
    (B : Set A.toSSet.fatRealization) {d : Nat} (x : X.obj (op (mk d)))
    (i : FatFaceIndex d) : Set (mk d).toTopObj := by
  classical
  exact if h : X.map i.2.val.op x ∈ A.obj _ then
    toTopMap i.2.val '' (A.toSSet.fatCharacteristic ⟨X.map i.2.val.op x,h⟩ ⁻¹' B)
    else ∅

private theorem fatSubcomplexPiece_closed {X : SSet.{u}} (A : X.Subcomplex)
    (B : Set A.toSSet.fatRealization) (closed : IsClosed B) {d : Nat}
    (x : X.obj (op (mk d))) (i : FatFaceIndex d) :
    IsClosed (fatSubcomplexPiece A B x i) := by
  letI := toTopObj_compact (mk i.1.val)
  unfold fatSubcomplexPiece
  split_ifs with h
  · exact (continuous_toTopMap i.2.val).isClosedMap _
      (closed.preimage (A.toSSet.fatCharacteristic ⟨X.map i.2.val.op x,h⟩).continuous)
  · exact isClosed_empty

private theorem Subcomplex.fat_characteristic_preimage_image {X : SSet.{u}} (A : X.Subcomplex)
    (B : Set A.toSSet.fatRealization) (d : Nat) (x : X.obj (op (mk d))) :
    X.fatCharacteristic x ⁻¹' ((fatRealizationMap A.ι) '' B) =
      ⋃ i : FatFaceIndex d, fatSubcomplexPiece A B x i := by
  classical
  ext t
  simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_image]
  constructor
  · rintro ⟨q,qB,hqt⟩
    obtain ⟨k,f,fm,p,hp,pp,_⟩ := barycentricPositiveFace t
    letI : Mono f := fm
    let r := A.toSSet.fatInteriorEquiv.symm q
    have qr : A.toSSet.fatInteriorEquiv r=q := A.toSSet.fatInteriorEquiv.apply_symm_apply q
    have ev : X.fatInteriorEquiv (A.liftFatInterior r) =
        X.fatInteriorEquiv ⟨⟨k,X.map f.op x⟩,⟨p,pp⟩⟩ := by
      rw [←A.liftFatInterior_map,qr,hqt]
      change X.fatCharacteristic x t = X.fatCharacteristic (X.map f.op x) p
      rw [X.fatCharacteristic_mono_naturality f,hp]
    have E := X.fatInteriorEquiv.injective ev
    have inA : X.map f.op x ∈ A.obj (op (mk k)) := by
      rcases r with ⟨⟨n,y⟩,v⟩
      have w : n=k := congrArg (fun z : X.FatInterior => z.1.1) E
      subst k
      have lab : y.val = X.map f.op x :=
        eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst E)).2
      exact lab ▸ y.property
    let i : FatFaceIndex d := ⟨⟨k,by have e := len_le_of_mono f; change k ≤ d at e; omega⟩,⟨f,fm⟩⟩
    refine ⟨i,?_⟩
    unfold fatSubcomplexPiece
    change t ∈ (if h : X.map f.op x ∈ A.obj (op (mk k)) then
      toTopMap f '' (A.toSSet.fatCharacteristic ⟨X.map f.op x,h⟩ ⁻¹' B) else ∅)
    rw [dif_pos inA]
    refine ⟨p,?_,hp⟩
    change A.toSSet.fatCharacteristic ⟨X.map f.op x,inA⟩ p ∈ B
    have eq : A.toSSet.fatCharacteristic ⟨X.map f.op x,inA⟩ p = q := by
      apply A.fatRealization_injective
      rw [fatRealizationMap_chart,hqt]
      exact (X.fatCharacteristic_mono_naturality f x p).trans (congrArg (X.fatCharacteristic x) hp)
    exact eq ▸ qB
  · rintro ⟨i,hi⟩
    unfold fatSubcomplexPiece at hi
    split_ifs at hi with h
    · obtain ⟨p,hp,rfl⟩ := hi
      letI : Mono i.2.val := i.2.property
      refine ⟨A.toSSet.fatCharacteristic ⟨X.map i.2.val.op x,h⟩ p,hp,?_⟩
      rw [fatRealizationMap_chart]
      exact X.fatCharacteristic_mono_naturality i.2.val x p
    · exact False.elim hi

/-- Fat realization preserves closed embeddings of actual simplicial
subcomplexes, even though its cells include all degenerate labels. -/
theorem Subcomplex.fatRealization_closedEmbedding {X : SSet.{u}} (A : X.Subcomplex) :
    Topology.IsClosedEmbedding (fatRealizationMap A.ι) := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (fatRealizationMap A.ι).continuous A.fatRealization_injective
  intro B closed
  apply (X.fatRealization_isClosed_iff _).mpr
  intro d x
  rw [A.fat_characteristic_preimage_image B d x]
  letI : Finite (FatFaceIndex d) := by
    unfold FatFaceIndex
    classical
    letI (j : Fin (d+1)) : Fintype {f : mk j.val ⟶ mk d // Mono f} := Fintype.ofFinite _
    exact Finite.of_fintype _
  exact isClosed_iUnion_of_finite (fun i => fatSubcomplexPiece_closed A B closed x i)

end SSet
