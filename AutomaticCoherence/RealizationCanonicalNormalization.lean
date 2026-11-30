module

public import AutomaticCoherence.RealizationPositiveNormalization
public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SimplexCategory

theorem toTopMap_injective_of_mono {a b : SimplexCategory} (f : a ⟶ b) [Mono f] :
    Function.Injective (toTopMap f) := by
  intro x y h
  have inj := mono_iff_injective.mp (inferInstance : Mono f)
  apply toTopObj.ext
  funext i
  have e := congrArg (fun p : b.toTopObj => p.val (f.toOrderHom i)) h
  change (∑ j ∈ Finset.univ.filter (fun j => f.toOrderHom j = f.toOrderHom i), x.val j) =
    (∑ j ∈ Finset.univ.filter (fun j => f.toOrderHom j = f.toOrderHom i), y.val j) at e
  have eq : Finset.univ.filter (fun j => f.toOrderHom j = f.toOrderHom i) = {i} := by
    ext j; simp [inj.eq_iff]
  rw [eq,Finset.sum_singleton,Finset.sum_singleton] at e
  exact e

theorem barycentricSupport_range_of_positive {a b : SimplexCategory} (f : a ⟶ b)
    (x : a.toTopObj) (pos : ∀ i : Fin (a.len+1), 0<x.val i) :
    (barycentricSupport (toTopMap f x) : Set (Fin (b.len+1))) = Set.range f.toOrderHom := by
  have e : barycentricSupport x = Finset.univ := by
    ext i
    simp only [mem_barycentricSupport,Finset.mem_univ,iff_true]
    exact pos i
  rw [barycentricSupport_toTopMap,e,Finset.coe_image,Finset.coe_univ,Set.image_univ]

theorem positive_mono_rep_dim_eq {a b c : SimplexCategory} (f : a ⟶ c) (g : b ⟶ c)
    [Mono f] [Mono g] (x : a.toTopObj) (y : b.toTopObj)
    (px : ∀ i : Fin (a.len+1), 0 < x.val i) (py : ∀ i : Fin (b.len+1), 0 < y.val i)
    (eq : toTopMap f x = toTopMap g y) : a.len=b.len := by
  have e := (barycentricSupport_range_of_positive f x px).symm.trans
    (eq ▸ barycentricSupport_range_of_positive g y py)
  have h := congrArg (fun s : Set (Fin (c.len+1)) => Nat.card s) e
  dsimp only at h
  rw [Nat.card_range_of_injective (mono_iff_injective.mp (inferInstance : Mono f)),
    Nat.card_range_of_injective (mono_iff_injective.mp (inferInstance : Mono g)),
    Nat.card_fin,Nat.card_fin] at h
  omega

theorem positive_mono_rep_map_eq {a b : SimplexCategory} (f g : a ⟶ b) [Mono f] [Mono g]
    (x y : a.toTopObj) (px : ∀ i : Fin (a.len+1), 0 < x.val i)
    (py : ∀ i : Fin (a.len+1), 0 < y.val i)
    (eq : toTopMap f x = toTopMap g y) : f=g := by
  have e := (barycentricSupport_range_of_positive f x px).symm.trans
    (eq ▸ barycentricSupport_range_of_positive g y py)
  have hf := f.toOrderHom.monotone.strictMono_of_injective (mono_iff_injective.mp (inferInstance : Mono f))
  have hg := g.toOrderHom.monotone.strictMono_of_injective (mono_iff_injective.mp (inferInstance : Mono g))
  exact Hom.ext f g (OrderHom.ext _ _ ((hf.range_inj hg).mp e))

end SimplexCategory

namespace SSet
open SimplexCategory

/-- Normalize any simplicial realization pair by first restricting to
its positive face and then taking Eilenberg–Zilber reduction. -/
noncomputable def normalizeRealizationPair (X : SSet.{u}) {a : SimplexCategory}
    (x : X.obj (op a)) (t : a.toTopObj) : InteriorCellPoint X := by
  let m := (barycentricPositiveFace t).choose
  let f := (barycentricPositiveFace t).choose_spec.choose
  let p := (barycentricPositiveFace t).choose_spec.choose_spec.choose_spec.choose
  have pos : ∀ i : Fin (m+1), 0<p.val i :=
    (barycentricPositiveFace t).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  exact X.reducePositive (X.map f.op x) p pos

private theorem reducePositive_of_equivalent_positive_faces (X : SSet.{u}) {a : SimplexCategory}
    {k m : Nat} (x : X.obj (op a)) (g : mk k ⟶ a) (f : mk m ⟶ a) [Mono g] [Mono f]
    (q : (mk k).toTopObj) (p : (mk m).toTopObj)
    (pq : ∀ i : Fin (k+1), 0<q.val i) (pos : ∀ i : Fin (m+1), 0<p.val i)
    (e : toTopMap g q = toTopMap f p) :
    X.reducePositive (X.map g.op x) q pq = X.reducePositive (X.map f.op x) p pos := by
  have d : k=m := positive_mono_rep_dim_eq g f q p pq pos e
  subst m
  have eF := positive_mono_rep_map_eq g f q p pq pos e
  subst f
  have eP : q=p := toTopMap_injective_of_mono g e
  subst p
  rfl

theorem normalizeRealizationPair_of_positive_face (X : SSet.{u}) {a : SimplexCategory} {m : Nat}
    (x : X.obj (op a)) (t : a.toTopObj) (f : mk m ⟶ a) [Mono f]
    (p : (mk m).toTopObj) (pos : ∀ i : Fin (m+1), 0<p.val i)
    (eq : toTopMap f p=t) :
    X.normalizeRealizationPair x t = X.reducePositive (X.map f.op x) p pos := by
  unfold normalizeRealizationPair
  let k := (barycentricPositiveFace t).choose
  let g := (barycentricPositiveFace t).choose_spec.choose
  letI : Mono g := (barycentricPositiveFace t).choose_spec.choose_spec.choose
  let q := (barycentricPositiveFace t).choose_spec.choose_spec.choose_spec.choose
  have pq : ∀ i : Fin (k+1), 0<q.val i :=
    (barycentricPositiveFace t).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hq : toTopMap g q=t :=
    (barycentricPositiveFace t).choose_spec.choose_spec.choose_spec.choose_spec.1
  change X.reducePositive (X.map g.op x) q pq = _
  exact reducePositive_of_equivalent_positive_faces X x g f q p pq pos (hq.trans eq.symm)

/-- The underlying set of normalized realizations is unchanged by each
of the generating realization relations, not just degeneracies. -/
theorem normalizeRealizationPair_naturality (X : SSet.{u}) {a b : SimplexCategory}
    (g : a ⟶ b) (x : X.obj (op b)) (t : a.toTopObj) :
    X.normalizeRealizationPair (X.map g.op x) t = X.normalizeRealizationPair x (toTopMap g t) := by
  obtain ⟨n,f,hf,p,hft,pp,_⟩ := barycentricPositiveFace t
  letI : Mono f := hf
  let q := f≫g
  let m := (image q).len
  let u : mk n ⟶ mk m := factorThruImage q
  let i : mk m ⟶ b := image.ι q
  haveI : Epi u := inferInstanceAs (Epi (factorThruImage q))
  haveI : Mono i := inferInstanceAs (Mono (image.ι q))
  have hq : u≫i = f≫g := image.fac q
  rw [X.normalizeRealizationPair_of_positive_face (X.map g.op x) t f p pp hft]
  rw [X.normalizeRealizationPair_of_positive_face x (toTopMap g t) i (toTopMap u p)
    (fun j => toTopMap_positive_of_epi u p pp j) (by
      rw [←toTopMap_comp_point,hq,toTopMap_comp_point,hft])]
  rw [←FunctorToTypes.map_comp_apply,←op_comp,←hq,op_comp,FunctorToTypes.map_comp_apply]
  exact X.reducePositive_epi_naturality u (X.map i.op x) p pp

end SSet
