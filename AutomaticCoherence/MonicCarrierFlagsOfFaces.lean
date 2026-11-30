module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.MonicFlagFatInjective

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

private theorem ordinal_mono_factor_of_range {a b c : SimplexCategory}
    (f : a ⟶ c) (g : b ⟶ c) [Mono f] [Mono g]
    (e : Set.range f.toOrderHom ⊆ Set.range g.toOrderHom) :
    ∃ k : a ⟶ b, Mono k ∧ k≫g=f := by
  classical
  have ff := mono_iff_injective.mp (inferInstance : Mono f)
  have gg := mono_iff_injective.mp (inferInstance : Mono g)
  have gs := g.toOrderHom.monotone.strictMono_of_injective gg
  let r (i : Fin (a.len+1)) := (e (Set.mem_range_self i)).choose
  have er (i : Fin (a.len+1)) : g.toOrderHom (r i)=f.toOrderHom i :=
    (e (Set.mem_range_self i)).choose_spec
  let op : Fin (a.len+1) →o Fin (b.len+1) := ⟨r,fun i j h => gs.le_iff_le.mp
    (by rw [er,er]; exact f.toOrderHom.monotone h)⟩
  let k : a ⟶ b := Hom.mk op
  refine ⟨k,mono_iff_injective.mpr ?_,?_⟩
  · intro i j h
    apply ff
    change r i=r j at h
    rw [←er,←er,h]
  · exact Hom.ext _ _ (OrderHom.ext _ _ (funext er))

private theorem face_range_mono {a : SimplexCategory} (s : Finset (Fin (a.len+1)))
    (non : s.Nonempty) : ∃ b : SimplexCategory, ∃ f : b ⟶ a,
      Mono f ∧ Set.range f.toOrderHom = ↑s := by
  let n := s.card-1
  have h : n+1=s.card := Nat.sub_add_cancel (Finset.card_pos.mpr non)
  let P := s.orderEmbOfFin h.symm
  refine ⟨mk n,Hom.mk P.toOrderHom,mono_iff_injective.mpr P.injective,?_⟩
  exact Finset.range_orderEmbOfFin s h.symm

private def carrierOfLabel (X : SSet.{u}) (a : SimplexCategory) (x : X.obj (op a)) :
    MonicCarrier X := ⟨op (X.elementsMk (op a) x)⟩

private def carrierRestriction {X : SSet.{u}} {a b : SimplexCategory} (x : X.obj (op b))
    (f : a ⟶ b) [Mono f] :
    carrierOfLabel X a (X.map f.op x) ⟶ carrierOfLabel X b x :=
  ⟨Quiver.Hom.op ⟨f.op,rfl⟩,by change Mono f; infer_instance⟩

/-- Every literal nonempty face of a fixed terminal labelled simplex has
a monic occurrence with exactly that coordinate range. -/
theorem MonicCarrier.exists_occurrence_of_range {X : SSet.{u}} (z : MonicCarrier X)
    (s : Finset (Fin ((MonicCarrier.ordinalFunctor X).obj z).len.succ)) (non : s.Nonempty) :
    ∃ (a : MonicCarrier X) (f : a ⟶ z),
      Set.range ((MonicCarrier.ordinalFunctor X).map f).toOrderHom = ↑s := by
  rcases z with ⟨⟨@⟨b,x⟩⟩⟩
  obtain ⟨a,f,mono,range⟩ := face_range_mono s non
  letI : Mono f := mono
  exact ⟨carrierOfLabel X a (X.map f.op x),@carrierRestriction X a _ x f mono,range⟩

/-- Nested actual occurrences over a fixed labelled terminal carrier
factor by a uniquely determined monic occurrence. -/
theorem MonicCarrier.factor_of_range_subset {X : SSet.{u}} {a b z : MonicCarrier X}
    (f : a ⟶ z) (g : b ⟶ z)
    (e : Set.range ((MonicCarrier.ordinalFunctor X).map f).toOrderHom ⊆
         Set.range ((MonicCarrier.ordinalFunctor X).map g).toOrderHom) :
    ∃ k : a ⟶ b, k≫g=f := by
  let P := MonicCarrier.ordinalFunctor X
  letI : Mono (P.map f) := f.property
  letI : Mono (P.map g) := g.property
  obtain ⟨k,km,h⟩ := ordinal_mono_factor_of_range (P.map f) (P.map g) e
  have lab : X.map k.op b.occurrence.unop.2 = a.occurrence.unop.2 := by
    have eq := carrierOrdinalMap_label f.val
    change X.map (P.map f).op z.occurrence.unop.2 = _ at eq
    erw [←h,op_comp,FunctorToTypes.map_comp_apply] at eq
    rwa [show X.map (P.map g).op z.occurrence.unop.2 = b.occurrence.unop.2 from carrierOrdinalMap_label g.val] at eq
  let u : a ⟶ b := ⟨Quiver.Hom.op ⟨k.op,lab⟩,km⟩
  exact ⟨u,P.map_injective h⟩


/-- Lift any (not necessarily saturated) ordered chain of actual face
subsets into the monic occurrence category over one terminal cell. -/
theorem MonicCarrier.exists_flag_of_nested_ranges {X : SSet.{u}} (z : MonicCarrier X)
    {n : Nat} (s : Fin (n+1) → Finset (Fin ((MonicCarrier.ordinalFunctor X).obj z).len.succ))
    (hne : ∀ i, (s i).Nonempty) (hmono : Monotone s) :
    ∃ (F : ComposableArrows (MonicCarrier X) n) (u : F.obj (Fin.last n) ⟶ z),
      ∀ i : Fin (n+1), Set.range ((MonicCarrier.ordinalFunctor X).map
        (F.map (homOfLE (Fin.le_last i)) ≫ u)).toOrderHom = ↑(s i) := by
  classical
  let P := MonicCarrier.ordinalFunctor X
  let h (i : Fin (n+1)) := MonicCarrier.exists_occurrence_of_range z (s i) (hne i)
  let obj (i : Fin (n+1)) := (h i).choose
  let u (i : Fin (n+1)) : obj i ⟶ z := (h i).choose_spec.choose
  have rg (i : Fin (n+1)) : Set.range (P.map (u i)).toOrderHom = ↑(s i) :=
    (h i).choose_spec.choose_spec
  let pair {i j : Fin (n+1)} (f : i ⟶ j) := MonicCarrier.factor_of_range_subset (u i) (u j) (by
    rw [rg,rg]
    exact fun _ hz => hmono (leOfHom f) hz)
  let map {i j : Fin (n+1)} (f : i ⟶ j) : obj i ⟶ obj j := (pair f).choose
  have hm {i j : Fin (n+1)} (f : i ⟶ j) : map f ≫ u j=u i := (pair f).choose_spec
  let F : ComposableArrows (MonicCarrier X) n :=
    { obj := obj
      map := map
      map_id := fun i => (cancel_mono (u i)).mp (by rw [hm (𝟙 i),Category.id_comp])
      map_comp := fun {i j k} f g => (cancel_mono (u k)).mp (by rw [Category.assoc,hm g,hm f,hm (f≫g)]) }
  refine ⟨F,u (Fin.last n),?_⟩
  intro i
  change Set.range (P.map (map (homOfLE (Fin.le_last i)) ≫ u (Fin.last n))).toOrderHom=_
  rw [hm (homOfLE (Fin.le_last i)),rg]

end SSet
