module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.RealizationCompactSubcomplex

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet
open SimplexCategory

private def Subcomplex.liftInteriorPoint {X : SSet.{u}} (A : X.Subcomplex)
    (r : InteriorCellPoint A.toSSet) : InteriorCellPoint X :=
  ⟨r.1,⟨r.2.1.val.val,(A.mem_nonDegenerate_iff r.2.1.val).mp r.2.1.property⟩,r.2.2⟩

private theorem Subcomplex.liftInteriorPoint_injective {X : SSet.{u}} (A : X.Subcomplex) :
    Function.Injective A.liftInteriorPoint := by
  rintro ⟨n,x,p⟩ ⟨m,y,q⟩ h
  have e := congrArg Sigma.fst h
  change n=m at e
  subst m
  have h := eq_of_heq (Sigma.ext_iff.mp h).2
  have hx : x=y := Subtype.ext (Subtype.ext (congrArg (fun v => v.1.val) h))
  subst y
  have hp : p=q := congrArg Prod.snd h
  subst q
  rfl

private theorem Subcomplex.realization_liftInteriorPoint {X : SSet.{u}} (A : X.Subcomplex)
    (r : InteriorCellPoint A.toSSet) :
    (SSet.nnToTop.map A.ι) (A.toSSet.interiorCellEquiv r) =
      X.interiorCellEquiv (A.liftInteriorPoint r) := by
  obtain ⟨n,x,p⟩ := r
  exact characteristicMapAt_map A.ι (mk n) x.val p.val

/-- Realizing a genuine simplicial subcomplex is injective, proven by
comparing the unique exact interior representatives on both sides. -/
theorem Subcomplex.realization_injective {X : SSet.{u}} (A : X.Subcomplex) :
    Function.Injective (SSet.nnToTop.map A.ι) := by
  intro p q h
  obtain ⟨r,rfl⟩ := A.toSSet.interiorCellEquiv.surjective p
  obtain ⟨s,rfl⟩ := A.toSSet.interiorCellEquiv.surjective q
  rw [A.realization_liftInteriorPoint,A.realization_liftInteriorPoint] at h
  exact congrArg A.toSSet.interiorCellEquiv
    (A.liftInteriorPoint_injective (X.interiorCellEquiv.injective h))

private instance finite_ord_hom (a b : SimplexCategory) : Finite (a⟶b) :=
  Finite.of_injective (fun f : a⟶b => f.toOrderHom.toFun)
    (fun _ _ h => Hom.ext _ _ (OrderHom.ext _ _ h))

private def FaceIndex (a : SimplexCategory) := Σ k : Fin (a.len+1), (mk k.val ⟶ a)

private noncomputable def preimagePiece {X : SSet.{u}} (A : X.Subcomplex)
    (B : Set (SSet.nnToTop.obj A.toSSet)) {a : SimplexCategory} (x : X.obj (op a))
    (i : FaceIndex a) : Set a.toTopObj := by
  classical
  exact if h : X.map i.2.op x ∈ A.obj _ then
    toTopMap i.2 '' (A.toSSet.characteristicMapAt _ ⟨X.map i.2.op x,h⟩ ⁻¹' B)
    else ∅

private theorem preimagePiece_closed {X : SSet.{u}} (A : X.Subcomplex)
    (B : Set (SSet.nnToTop.obj A.toSSet)) (closed : IsClosed B)
    {a : SimplexCategory} (x : X.obj (op a)) (i : FaceIndex a) :
    IsClosed (preimagePiece A B x i) := by
  letI : CompactSpace (mk i.1.val).toTopObj := toTopObj_compact _
  unfold preimagePiece
  split_ifs with h
  · exact (continuous_toTopMap i.2).isClosedMap _
      (closed.preimage (A.toSSet.characteristicMapAt _ ⟨X.map i.2.op x,h⟩).continuous)
  · exact isClosed_empty

private theorem Subcomplex.characteristic_preimage_image {X : SSet.{u}} (A : X.Subcomplex)
    (B : Set (SSet.nnToTop.obj A.toSSet)) (a : SimplexCategory) (x : X.obj (op a)) :
    X.characteristicMapAt a x ⁻¹' ((SSet.nnToTop.map A.ι) '' B) =
      ⋃ i : FaceIndex a, preimagePiece A B x i := by
  classical
  ext t
  simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_image]
  constructor
  · rintro ⟨q,qB,hqt⟩
    obtain ⟨k,f,fm,p,hp,pp,_⟩ := barycentricPositiveFace t
    letI : Mono f := fm
    obtain ⟨m,g,eg,w,hw⟩ := X.exists_nonDegenerate (X.map f.op x)
    letI : Epi g := eg
    let r := A.toSSet.interiorRepresentative q
    have qr : A.toSSet.interiorCellEquiv r = q := A.toSSet.interiorCellEquiv.right_inv q
    have ev : X.interiorCellEquiv (A.liftInteriorPoint r) =
        X.interiorCellEquiv ⟨m,w,⟨toTopMap g p,fun i => toTopMap_positive_of_epi g p pp i⟩⟩ := by
      rw [←A.realization_liftInteriorPoint,qr,hqt]
      change _ = X.characteristicMapAt _ w.val (toTopMap g p)
      rw [←X.characteristicMapAt_naturality g, ←hw, X.characteristicMapAt_naturality f,hp]
    have eP := X.interiorCellEquiv.injective ev
    have wA : w.val ∈ A.obj (op (mk m)) := by
      obtain ⟨n,v,z⟩ := r
      have ed : n=m := congrArg Sigma.fst eP
      subst m
      have pEq := eq_of_heq (Sigma.ext_iff.mp eP).2
      have e := congrArg (fun k => k.1.val) pEq
      change v.val.val = w.val at e
      exact e ▸ v.val.property
    have inA : X.map f.op x ∈ A.obj (op (mk k)) := hw ▸ A.map g.op wA
    let i : FaceIndex a := ⟨⟨k,by have e := len_le_of_mono f; simp at e; omega⟩,f⟩
    refine ⟨i,?_⟩
    unfold preimagePiece
    change t ∈ (if hh : X.map f.op x ∈ A.obj (op (mk k)) then
      toTopMap f '' (A.toSSet.characteristicMapAt _ ⟨X.map f.op x,hh⟩ ⁻¹' B) else ∅)
    rw [dif_pos inA]
    refine ⟨p,?_,hp⟩
    change A.toSSet.characteristicMapAt _ ⟨X.map f.op x,inA⟩ p ∈ B
    have eq : A.toSSet.characteristicMapAt _ ⟨X.map f.op x,inA⟩ p = q := by
      apply A.realization_injective
      rw [characteristicMapAt_map,hqt]
      change X.characteristicMapAt _ (X.map f.op x) p = _
      rw [X.characteristicMapAt_naturality f,hp]
    exact eq ▸ qB
  · rintro ⟨i,hi⟩
    unfold preimagePiece at hi
    split_ifs at hi with h
    · obtain ⟨p,hp,rfl⟩ := hi
      refine ⟨A.toSSet.characteristicMapAt _ ⟨X.map i.2.op x,h⟩ p,hp,?_⟩
      rw [characteristicMapAt_map]
      exact X.characteristicMapAt_naturality i.2 x p
    · exact False.elim hi

/-- The realization of a simplicial subcomplex is a genuine closed
embedding into the original Mathlib realization. -/
theorem Subcomplex.realization_closedEmbedding {X : SSet.{u}} (A : X.Subcomplex) :
    Topology.IsClosedEmbedding (SSet.nnToTop.map A.ι) := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (SSet.nnToTop.map A.ι).hom.continuous A.realization_injective
  intro B closed
  apply (X.realization_isClosed_iff _).mpr
  intro a x
  rw [A.characteristic_preimage_image B a x]
  letI : Finite (FaceIndex a) := by
    unfold FaceIndex
    classical
    letI (k : Fin (a.len+1)) : Fintype (mk k.val ⟶ a) := Fintype.ofFinite _
    exact Finite.of_fintype _
  exact isClosed_iUnion_of_finite (fun i => preimagePiece_closed A B closed x i)


/-- A strictly positive point of a simplex belongs to a realized
subcomplex if and only if that exact simplex belongs to the subcomplex.
In the reverse implication, positivity forces the chosen preimage
ordinal map to be surjective; its section recovers the original simplex. -/
theorem Subcomplex.mem_of_characteristic_positive_in_range {X : SSet.{u}}
    (A : X.Subcomplex) (a : SimplexCategory) (x : X.obj (op a)) (t : a.toTopObj)
    (pos : ∀ j : Fin (a.len+1), 0<t.val j)
    (h : X.characteristicMapAt a x t ∈ Set.range (SSet.nnToTop.map A.ι)) :
    x ∈ A.obj (op a) := by
  have he : X.characteristicMapAt a x ⁻¹' Set.range (SSet.nnToTop.map A.ι) =
      ⋃ i : FaceIndex a, preimagePiece A Set.univ x i := by
    rw [←Set.image_univ,A.characteristic_preimage_image Set.univ a x]
  have ht : t ∈ X.characteristicMapAt a x ⁻¹' Set.range (SSet.nnToTop.map A.ι) := h
  rw [he,Set.mem_iUnion] at ht
  obtain ⟨i,hi⟩ := ht
  unfold preimagePiece at hi
  split_ifs at hi with hx
  · obtain ⟨p,_,hp⟩ := hi
    have hf : Epi i.2 := epi_iff_surjective.mpr (by
      intro j
      have hj := (mem_barycentricSupport t j).mpr (pos j)
      rw [←hp,barycentricSupport_toTopMap,Finset.mem_image] at hj
      obtain ⟨k,_,hk⟩ := hj
      exact ⟨k,hk⟩)
    letI : Epi i.2 := hf
    obtain ⟨⟨g,hg⟩⟩ := isSplitEpi_of_epi i.2
    have mem : X.map g.op (X.map i.2.op x) ∈ A.obj (op a) := A.map g.op hx
    rw [←FunctorToTypes.map_comp_apply,←op_comp,hg,op_id,FunctorToTypes.map_id_apply] at mem
    exact mem
  · exact False.elim hi

/-- A continuous map from a compact space into the actual realization
factors continuously through a genuine finite simplicial subcomplex.
The finite subcomplex can also be chosen to contain any prescribed
compact subset of the realization, for later relative constructions. -/
theorem compact_continuous_factors_finite_subcomplex (X : SSet.{u})
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y,SSet.nnToTop.obj X))
    (marked : Set (SSet.nnToTop.obj X)) (markedCompact : IsCompact marked) :
    ∃ A : X.Subcomplex, Finite (InteriorCellLabel A.toSSet) ∧
      marked ⊆ Set.range (SSet.nnToTop.map A.ι) ∧
      ∃! g : C(Y,SSet.nnToTop.obj A.toSSet),
        ∀ y, (SSet.nnToTop.map A.ι) (g y) = f y := by
  obtain ⟨A,finite,sub⟩ := X.compact_subset_realization_of_finite_subcomplex
    (Set.range f ∪ marked) ((isCompact_range f.continuous).union markedCompact)
  have eval (y : Y) := sub (Or.inl (show f y ∈ Set.range f from ⟨y,rfl⟩))
  let g : Y → SSet.nnToTop.obj A.toSSet := fun y => (eval y).choose
  have spec (y : Y) : (SSet.nnToTop.map A.ι) (g y) = f y := (eval y).choose_spec
  have gh : ((SSet.nnToTop.map A.ι : SSet.nnToTop.obj A.toSSet ⟶ SSet.nnToTop.obj X) : _ → _) ∘ g = f :=
    funext spec
  have cont : Continuous g := by
    apply A.realization_closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr
    rw [gh]
    exact f.continuous
  refine ⟨A,finite,fun _ h => sub (Or.inr h),⟨g,cont⟩,spec,?_⟩
  intro k hk
  ext y
  exact A.realization_injective ((hk y).trans (spec y).symm)


/-- Relative finite reduction with finitely many actual prescribed
simplices (possibly degenerate, and in different degrees). The resulting
subcomplex contains the exact marked simplices, not only points of them. -/
theorem compact_continuous_factors_finite_subcomplex_marked (X : SSet.{u})
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y,SSet.nnToTop.obj X))
    {ι : Type w} [Finite ι] (a : ι → SimplexCategory)
    (x : (i : ι) → X.obj (op (a i)))
    (t : (i : ι) → (a i).toTopObj)
    (pos : ∀ i (j : Fin ((a i).len+1)), 0<(t i).val j) :
    ∃ A : X.Subcomplex, Finite (InteriorCellLabel A.toSSet) ∧
      (∀ i, x i ∈ A.obj (op (a i))) ∧
      ∃! g : C(Y,SSet.nnToTop.obj A.toSSet),
        ∀ y, (SSet.nnToTop.map A.ι) (g y) = f y := by
  classical
  letI : Fintype ι := Fintype.ofFinite _
  let marked : Set (SSet.nnToTop.obj X) := Set.range (fun i => X.characteristicMapAt (a i) (x i) (t i))
  have hm : IsCompact marked := (Set.finite_range _).isCompact
  obtain ⟨A,hf,hA,hg⟩ := X.compact_continuous_factors_finite_subcomplex f marked hm
  refine ⟨A,hf,?_,hg⟩
  intro i
  exact A.mem_of_characteristic_positive_in_range (a i) (x i) (t i) (pos i) (hA ⟨i,rfl⟩)


private noncomputable def barycenter (a : SimplexCategory) : a.toTopObj :=
  ⟨fun _ => (a.len+1 : NNReal)⁻¹, by
    change (∑ _j : Fin (a.len+1), (a.len+1 : NNReal)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)⟩

private theorem barycenter_pos (a : SimplexCategory) (j : Fin (a.len+1)) :
    0<(barycenter a).val j := by
  change 0 < (a.len+1 : NNReal)⁻¹
  positivity

/-- Relative finite reduction retaining any finite list of exactly
prescribed simplices, without any assumptions on degree or degeneracy. -/
theorem compact_continuous_factors_finite_subcomplex_relative (X : SSet.{u})
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y,SSet.nnToTop.obj X))
    {ι : Type w} [Finite ι] (a : ι → SimplexCategory)
    (x : (i : ι) → X.obj (op (a i))) :
    ∃ A : X.Subcomplex, Finite (InteriorCellLabel A.toSSet) ∧
      (∀ i, x i ∈ A.obj (op (a i))) ∧
      ∃! g : C(Y,SSet.nnToTop.obj A.toSSet),
        ∀ y, (SSet.nnToTop.map A.ι) (g y) = f y :=
  X.compact_continuous_factors_finite_subcomplex_marked f a x
    (fun i => barycenter (a i)) (fun i j => barycenter_pos (a i) j)

end SSet
